module

public import Lean_Code.Update.Family
public import Lean_Code.ShowcaseProofs.D.Complexification

@[expose] public section

/-! Complexification in L² preserves every projection norm. -/
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter StructuredBases ShowcaseProofs.D
open scoped ENNReal Topology RealInnerProductSpace
namespace SCSUpdate.Hilbert

abbrev X := L ℝ 2
abbrev Z := L ℂ 2

local notation "ι" => complexifyLp 2 (volume : Measure ℝ)

theorem split_complex (f : Z) : ∃ u v : X, f = ι u + Complex.I • ι v := by
  let u := realPartLp 2 volume f
  let v := Complex.imCLM.compLpL 2 volume f
  refine ⟨u, v, Lp.ext ?_⟩
  filter_upwards [Lp.coeFn_add (ι u) (Complex.I • ι v), Lp.coeFn_smul Complex.I (ι v),
    complexifyLp_ae u, complexifyLp_ae v, realPartLp_ae f, Complex.imCLM.coeFn_compLpL f]
    with x h₁ h₂ h₃ h₄ h₅ h₆
  change u x = (f x).re at h₅
  change v x = (f x).im at h₆
  rw [h₁, Pi.add_apply, h₂, Pi.smul_apply, h₃, h₄, h₅, h₆, smul_eq_mul, mul_comm Complex.I]
  exact (Complex.re_add_im (f x)).symm

theorem norm_complex_sq (u v : X) : ‖ι u + Complex.I • ι v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    L2.inner_def, L2.inner_def, L2.inner_def,
    ← integral_add (L2.integrable_inner (𝕜 := ℝ) u u) (L2.integrable_inner (𝕜 := ℝ) v v)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add (ι u) (Complex.I • ι v), Lp.coeFn_smul Complex.I (ι v),
    complexifyLp_ae u, complexifyLp_ae v] with x h₁ h₂ h₃ h₄
  rw [h₁, Pi.add_apply, h₂, Pi.smul_apply, h₃, h₄, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, Complex.sq_norm, Complex.normSq_apply]
  simp [smul_eq_mul, Real.norm_eq_abs, pow_two]

theorem proj_complex_real (b : B ℝ 2) (n : ℕ) (u : X) :
    (complexBasis b).proj n (ι u) = ι (b.proj n u) := by
  have h : Tendsto (fun N => ∑ i ∈ Finset.range N,
      (b.coord i u : ℂ) • complexBasis b i) atTop (𝓝 (ι u)) := by
    simpa only [Function.comp_def, complexBasis_apply, map_sum, map_smul, ofReal_smul_Lp]
      using ((ι).continuous.tendsto u).comp (tendsto_expansion b u)
  have hc : ∀ i, (complexBasis b).coord i (ι u) = (b.coord i u : ℂ) :=
    coord_eq_of_tendsto _ h
  simp only [SchauderBasis.proj_apply, hc, ofReal_smul_Lp, complexBasis_apply, map_sum, map_smul]

theorem norm_proj_complex (b : B ℝ 2) (n : ℕ) :
    ‖(complexBasis b).proj n‖ = ‖b.proj n‖ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro f
    obtain ⟨u,v,rfl⟩ := split_complex f
    rw [map_add, map_smul, proj_complex_real, proj_complex_real,
      ← sq_le_sq₀ (norm_nonneg _) (by positivity), norm_complex_sq, mul_pow, norm_complex_sq, mul_add,
      ← mul_pow, ← mul_pow]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) ((b.proj n).le_opNorm _) _)
      (pow_le_pow_left₀ (norm_nonneg _) ((b.proj n).le_opNorm _) _)
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    have h := ((complexBasis b).proj n).le_opNorm (ι x)
    rwa [proj_complex_real, norm_complexifyLp, norm_complexifyLp] at h

end SCSUpdate.Hilbert
