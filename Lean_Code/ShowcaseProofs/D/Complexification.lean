module

public import Lean_Code.ShowcaseProofs.Basic
public import Lean_Code.Basis.RealScalars

@[expose] public section

/-! Complexification of a real basis in the same order (Showcase-D, d:complex). -/

noncomputable section

open Filter MeasureTheory StructuredBases
open scoped ENNReal Topology

namespace ShowcaseProofs.D

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)]

abbrev imPart : Lp ℂ p μ →L[ℝ] Lp ℝ p μ := Complex.imCLM.compLpL p μ

private theorem imPart_ae (f : Lp ℂ p μ) :
    (imPart f : α → ℝ) =ᵐ[μ] fun x => (f x).im :=
  Complex.imCLM.coeFn_compLpL f

theorem re_smul (z : ℂ) (f : Lp ℂ p μ) :
    realPartLp p μ (z • f) = z.re • realPartLp p μ f - z.im • imPart f := by
  apply Lp.ext
  filter_upwards [realPartLp_ae (z • f), Lp.coeFn_smul z f,
    Lp.coeFn_sub (z.re • realPartLp p μ f) (z.im • imPart f),
    Lp.coeFn_smul z.re (realPartLp p μ f), Lp.coeFn_smul z.im (imPart f),
    realPartLp_ae f, imPart_ae f] with x ha hb hc hd he hf hg
  rw [ha, hb, hc]
  simp only [Pi.sub_apply, Pi.smul_apply] at *
  rw [hd, he, hf, hg]
  simp only [smul_eq_mul, Complex.mul_re, Complex.mul_im]

theorem im_smul (z : ℂ) (f : Lp ℂ p μ) :
    imPart (z • f) = z.re • imPart f + z.im • realPartLp p μ f := by
  apply Lp.ext
  filter_upwards [imPart_ae (z • f), Lp.coeFn_smul z f,
    Lp.coeFn_add (z.re • imPart f) (z.im • realPartLp p μ f),
    Lp.coeFn_smul z.re (imPart f), Lp.coeFn_smul z.im (realPartLp p μ f),
    realPartLp_ae f, imPart_ae f] with x ha hb hc hd he hf hg
  rw [ha, hb, hc]
  simp only [Pi.add_apply, Pi.smul_apply] at *
  rw [hd, he, hf, hg]
  simp only [smul_eq_mul, Complex.mul_re, Complex.mul_im]

theorem imPart_complexify (f : Lp ℝ p μ) :
    imPart (complexifyLp p μ f) = 0 := by
  apply Lp.ext
  filter_upwards [imPart_ae (complexifyLp p μ f), complexifyLp_ae f,
    Lp.coeFn_zero (E := ℝ) (p := p) (μ := μ)] with x hi hc hz
  rw [hi, hc, hz]
  rfl

def complexCoordinate (c : Lp ℝ p μ →L[ℝ] ℝ) : Lp ℂ p μ →L[ℂ] ℂ where
  toFun f := Complex.mk (c (realPartLp p μ f)) (c (imPart f))
  map_add' f g := by
    apply Complex.ext <;> simp
  map_smul' z f := by
    apply Complex.ext
    · simp [re_smul, Complex.mul_re]
    · simp [im_smul, Complex.mul_im]
  cont := by
    have hr := Complex.continuous_ofReal.comp (c.continuous.comp (realPartLp p μ).continuous)
    have hi := Complex.continuous_ofReal.comp (c.continuous.comp imPart.continuous)
    convert hr.add (hi.mul (continuous_const (y := Complex.I))) using 1
    funext f
    exact Complex.mk_eq_add_mul_I _ _

theorem reconstruct (f : Lp ℂ p μ) :
    complexifyLp p μ (realPartLp p μ f) + Complex.I • complexifyLp p μ (imPart f) = f := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (complexifyLp p μ (realPartLp p μ f))
      (Complex.I • complexifyLp p μ (imPart f)),
    Lp.coeFn_smul Complex.I (complexifyLp p μ (imPart f)),
    complexifyLp_ae (realPartLp p μ f), complexifyLp_ae (imPart f),
    realPartLp_ae f, imPart_ae f] with x ha hb hc hd he hf
  rw [ha]
  simp only [Pi.add_apply, Pi.smul_apply] at *
  rw [hb, hc, hd, he, hf]
  change _ + Complex.I * _ = _
  rw [mul_comm Complex.I]
  exact Complex.re_add_im (f x)

theorem complexCoordinate_smul (c : Lp ℝ p μ →L[ℝ] ℝ) (f : Lp ℂ p μ)
    (e : Lp ℝ p μ) :
    complexCoordinate c f • complexifyLp p μ e =
      complexifyLp p μ (c (realPartLp p μ f) • e) +
      Complex.I • complexifyLp p μ (c (imPart f) • e) := by
  let a := c (realPartLp p μ f)
  let b := c (imPart f)
  have h : complexCoordinate c f = (a : ℂ) + Complex.I * (b : ℂ) := by
    apply Complex.ext <;> simp [complexCoordinate, a, b, Complex.mul_re, Complex.mul_im]
  rw [h, add_smul, mul_smul, ofReal_smul_Lp, ofReal_smul_Lp, map_smul, map_smul]

/-- The complex basis has the same atoms, included pointwise in the complex space. -/
def complexBasis (b : SchauderBasis ℝ (Lp ℝ p μ)) : SchauderBasis ℂ (Lp ℂ p μ) :=
  StructuredBases.ofCoord (fun n => complexifyLp p μ (b n))
    (fun n => complexCoordinate (b.coord n))
    (fun n m => by
      change Complex.mk (b.coord n (realPartLp p μ (complexifyLp p μ (b m))))
        (b.coord n (imPart (complexifyLp p μ (b m)))) = _
      rw [realPartLp_complexifyLp, imPart_complexify, map_zero, coord_apply_basis]
      split <;> apply Complex.ext <;> rfl)
    (fun f => by
      have hr := ((complexifyLp p μ).continuous.tendsto (realPartLp p μ f)).comp
        (tendsto_expansion b (realPartLp p μ f))
      have hi := ((complexifyLp p μ).continuous.tendsto (imPart f)).comp
        (tendsto_expansion b (imPart f))
      have h := hr.add (tendsto_const_nhds (x := Complex.I) |>.smul hi)
      rw [reconstruct] at h
      simpa only [Function.comp_apply, map_sum, Finset.smul_sum, ← Finset.sum_add_distrib,
        ← complexCoordinate_smul] using h)

@[simp] theorem complexBasis_apply (b : SchauderBasis ℝ (Lp ℝ p μ)) (n : ℕ) :
    complexBasis b n = complexifyLp p μ (b n) := rfl


/-- The triangle inequality for the two real prefixes gives the complex prefix bound. -/
theorem norm_complexBasis_proj_le (b : SchauderBasis ℝ (Lp ℝ p μ)) (N : ℕ) :
    ‖(complexBasis b).proj N‖ ≤ 2 * ‖b.proj N‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => ?_
  have hr : ‖realPartLp p μ f‖ ≤ ‖f‖ := by
    unfold realPartLp
    have h := Complex.reCLM.norm_compLpL_le (p := p) (μ := μ)
    rw [Complex.reCLM_norm] at h
    exact ((Complex.reCLM.compLpL p μ).le_opNorm f).trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right h (norm_nonneg f))
  have hi : ‖imPart f‖ ≤ ‖f‖ := by
    have h := Complex.imCLM.norm_compLpL_le (p := p) (μ := μ)
    rw [Complex.imCLM_norm] at h
    exact (imPart.le_opNorm f).trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right h (norm_nonneg f))
  have hproj : (complexBasis b).proj N f =
      complexifyLp p μ (b.proj N (realPartLp p μ f)) +
        Complex.I • complexifyLp p μ (b.proj N (imPart f)) := by
    simp only [SchauderBasis.proj_apply, complexBasis, ofCoord_coord, ofCoord_coe,
      complexCoordinate_smul, Finset.sum_add_distrib, map_sum, Finset.smul_sum]
  rw [hproj]
  calc
    _ ≤ ‖complexifyLp p μ (b.proj N (realPartLp p μ f))‖ +
          ‖Complex.I • complexifyLp p μ (b.proj N (imPart f))‖ := norm_add_le _ _
    _ = ‖b.proj N (realPartLp p μ f)‖ + ‖b.proj N (imPart f)‖ := by
      rw [norm_smul, Complex.norm_I, one_mul, norm_complexifyLp, norm_complexifyLp]
    _ ≤ ‖b.proj N‖ * ‖f‖ + ‖b.proj N‖ * ‖f‖ :=
      add_le_add (((b.proj N).le_opNorm _).trans (mul_le_mul_of_nonneg_left hr (norm_nonneg _)))
        (((b.proj N).le_opNorm _).trans (mul_le_mul_of_nonneg_left hi (norm_nonneg _)))
    _ = _ := by ring

/-- Finish the public contract using a single real representative and sequence of shifts. -/
theorem commonTranslateBasis {p : ℝ≥0∞} [Fact (1 ≤ p)] (g : LebesgueLp ℝ p)
    (lam : ℕ → ℝ) (b : SchauderBasis ℝ (LebesgueLp ℝ p))
    (hb : ∀ n, b n = translate (lam n) g) :
    MemLp (g : ℝ → ℝ) p ∧ IsTranslateBasis b g lam ∧
      IsTranslateBasis (complexBasis b) (fun x => (g x : ℂ)) lam := by
  refine ⟨Lp.memLp g, isTranslateBasis_iff.mpr hb, fun n => ?_⟩
  rw [complexBasis_apply]
  filter_upwards [complexifyLp_ae (b n), isTranslateBasis_iff.mpr hb n] with x h₁ h₂
  rw [h₁, h₂]

end ShowcaseProofs.D
