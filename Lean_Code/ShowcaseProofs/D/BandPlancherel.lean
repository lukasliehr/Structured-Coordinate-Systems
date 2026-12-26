module

public import Lean_Code.ShowcaseProofs.D.BandBadSum
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.Fourier.LpSpace

@[expose] public section

/-! The Plancherel estimate for bounded integrable convolution kernels. -/

noncomputable section
open MeasureTheory
open scoped ENNReal FourierTransform SchwartzMap Convolution

namespace ShowcaseProofs.D

section FourierCompatibility

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem integrable_fourier_pairing {f g : E → ℂ} (hf : Integrable f) (hg : Integrable g) :
    (∫ x, g x * 𝓕 f x) = ∫ x, 𝓕 g x * f x := by
  symm
  change (∫ x, VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ E) g x * f x) =
    ∫ x, g x * VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ E) f x
  simpa only [smul_eq_mul, flip_innerₗ] using
    (VectorFourier.integral_fourierIntegral_smul_eq_flip
      (e := Real.fourierChar) (L := innerₗ E) Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hg hf)

/-- The integral transform and the Plancherel transform agree on integrable
square-integrable inputs. Test against compact smooth functions. -/
theorem fourier_toLp_ae_eq_integral {f : E → ℂ} (hf : Integrable f)
    (hf₂ : MemLp f 2) :
    (𝓕 (hf₂.toLp f) : Lp ℂ 2 (volume : Measure E)) =ᵐ[volume] (𝓕 f) := by
  let F : Lp ℂ 2 (volume : Measure E) := 𝓕 (hf₂.toLp f)
  change (F : E → ℂ) =ᵐ[volume] 𝓕 f
  have hleft : LocallyIntegrable (F : E → ℂ) volume :=
    (Lp.memLp F).locallyIntegrable (by norm_num)
  have hright : LocallyIntegrable (𝓕 f) volume := (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hf).locallyIntegrable
  refine ae_eq_of_integral_contDiff_smul_eq hleft hright fun g hg hc => ?_
  let ψ : E → ℂ := fun x => (g x : ℂ)
  have hψs : HasCompactSupport ψ := hc.mono' (by
    intro x hx
    apply subset_closure
    exact fun he => hx (by simp [ψ, he]))
  have hψd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ := Complex.ofRealCLM.contDiff.comp hg
  let G : 𝓢(E, ℂ) := hψs.toSchwartzMap hψd
  have hF : Lp.toTemperedDistribution F G =
      (𝓕 (Lp.toTemperedDistribution (hf₂.toLp f))) G := by
    rw [Lp.fourier_toTemperedDistribution_eq]
  rw [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply,
    Lp.toTemperedDistribution_apply] at hF
  calc
    _ = ∫ x, G x * F x := by rfl
    _ = ∫ x, (𝓕 G) x * hf₂.toLp f x := by simpa only [smul_eq_mul] using hF
    _ = ∫ x, (𝓕 G) x * f x := by
      apply integral_congr_ae
      filter_upwards [hf₂.coeFn_toLp] with x hx
      rw [hx]
    _ = ∫ x, G x * 𝓕 f x := by
      simpa only [SchwartzMap.fourier_coe] using (integrable_fourier_pairing hf G.integrable).symm
    _ = _ := by rfl

open scoped ComplexConjugate ComplexInnerProductSpace in
theorem integral_fourier_mul_conj_eq {f g : E → ℂ} (hf : Integrable f) (hg : Integrable g)
    (hf₂ : MemLp f 2) (hg₂ : MemLp g 2) :
    (∫ x, 𝓕 f x * conj (𝓕 g x)) = ∫ x, f x * conj (g x) := by
  let F := hf₂.toLp f
  let G := hg₂.toLp g
  have h : ⟪𝓕 G, 𝓕 F⟫ = ⟪G, F⟫ := Lp.inner_fourier_eq G F
  rw [L2.inner_def, L2.inner_def] at h
  calc
    _ = ∫ x, ⟪(𝓕 G) x, (𝓕 F) x⟫ := by
      apply integral_congr_ae
      filter_upwards [fourier_toLp_ae_eq_integral hf hf₂, fourier_toLp_ae_eq_integral hg hg₂]
        with x hfx hgx
      rw [hfx, hgx, RCLike.inner_apply]
    _ = _ := h
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hf₂.coeFn_toLp, hg₂.coeFn_toLp] with x hfx hgx
      change ⟪hg₂.toLp g x, hf₂.toLp f x⟫ = _
      rw [hfx, hgx, RCLike.inner_apply]

end FourierCompatibility

private theorem bandConvolve_eq_convolution (K f : ℝ → ℂ) :
    bandConvolve K f = (f ⋆[ContinuousLinearMap.mul ℂ ℂ] K) := by
  funext x
  simp [bandConvolve, convolution_def, mul_comm]

theorem integrable_bandConvolve {K f : ℝ → ℂ} (hK : Integrable K) (hf : Integrable f) :
    Integrable (bandConvolve K f) := by
  simpa only [bandConvolve_eq_convolution] using
    hf.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hK

theorem norm_bandConvolve_le {K f : ℝ → ℂ} (hK : Continuous K)
    {M : ℝ} (hM : ∀ x, ‖K x‖ ≤ M) (hf : Integrable f) (x : ℝ) :
    ‖bandConvolve K f x‖ ≤ M * ∫ y, ‖f y‖ := by
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_const_mul]
  exact integral_mono ((integrable_bandConvolve_integrand hK hM hf x).norm)
    (hf.norm.const_mul M) fun y => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)

/-- Pointwise control of the symbol gives the squared uniform operator bound. -/
theorem bandConvolve_sq_moment_le {K : ℝ → ℂ} (hK : Integrable K) (hKc : Continuous K)
    {M B : ℝ} (hM : ∀ x, ‖K x‖ ≤ M) (hB : ∀ x, ‖𝓕 K x‖ ≤ B)
    {f : ℝ → ℂ} (hf : Integrable f) (hf₂ : Integrable (fun x => ‖f x‖ ^ 2)) :
    (∫⁻ x, ENNReal.ofReal (‖bandConvolve K f x‖ ^ 2)) ≤
      ENNReal.ofReal (B ^ 2) * ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) := by
  let g := bandConvolve K f
  have hg : Integrable g := integrable_bandConvolve hK hf
  have hMg (x : ℝ) : ‖g x‖ ≤ M * ∫ y, ‖f y‖ := norm_bandConvolve_le hKc hM hf x
  have hg₂ : Integrable (fun x => ‖g x‖ ^ 2) := by
    refine (hg.norm.const_mul (M * ∫ y, ‖f y‖)).mono'
      ((continuous_bandConvolve hKc hM hf).norm.pow 2).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _), sq]
      exact mul_le_mul_of_nonneg_right (hMg x) (norm_nonneg _)
  have hLg : MemLp g 2 := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mpr hg₂
  have hLf : MemLp f 2 := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr hf₂
  have hmom {q : ℝ → ℂ} (hq : MemLp q 2) :
      (∫⁻ x, ENNReal.ofReal (‖q x‖ ^ 2)) =
        (eLpNorm (fun x => (𝓕 (hq.toLp q) : Lp ℂ 2 volume) x) 2 volume) ^ 2 := by
    rw [← Lp.enorm_def, ← ofReal_norm, Lp.norm_fourier_eq, ofReal_norm, Lp.enorm_toLp,
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) ENNReal.ofNat_ne_top hq.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      ENNReal.rpow_two,
      ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    norm_num
  rw [hmom hLg, hmom hLf, eLpNorm_congr_ae (fourier_toLp_ae_eq_integral hg hLg),
    eLpNorm_congr_ae (fourier_toLp_ae_eq_integral hf hLf)]
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hle : eLpNorm (𝓕 g) 2 volume ≤ ENNReal.ofReal B * eLpNorm (𝓕 f) 2 volume := by
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      ((Lp.aestronglyMeasurable _).congr (fourier_toLp_ae_eq_integral hg hLg))
    exact Filter.Eventually.of_forall fun x => by
      rw [show 𝓕 g x = (𝓕 K x) * (𝓕 f x) by
        simp only [g, bandConvolve_eq_convolution]
        exact (Real.fourier_mul_convolution_eq hf hK x).trans (mul_comm _ _), norm_mul]
      exact mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _)
  rw [ENNReal.ofReal_pow hB₀, ← mul_pow]
  exact pow_le_pow_left' hle _

end ShowcaseProofs.D
