module

public import Lean_Code.ShowcaseProofs.D.BandMultiplier
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
public import Mathlib.Analysis.Normed.Operator.Extend

@[expose] public section

/-! Strong norm bound and extension from Schwartz functions in ft:bands. -/

noncomputable section
open MeasureTheory
open scoped ENNReal FourierTransform SchwartzMap Convolution

namespace ShowcaseProofs.D

/-- The raw moment formula is independent of measurability. -/
theorem eLpNorm'_ofReal_exponent {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    (μ : Measure X) {t : ℝ} (ht : 0 < t) (f : X → E) :
    eLpNorm' f t μ =
      (∫⁻ x, ENNReal.ofReal (‖f x‖ ^ t) ∂μ) ^ t⁻¹ := by
  rw [eLpNorm'_eq_lintegral_enorm, one_div]
  simp only [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) ht.le]

/-- For the measurable functions in the band argument this computes the full norm. -/
theorem measurable_eLpNorm_ofReal_exponent {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    (μ : Measure X) {t : ℝ} (ht : 0 < t) (f : X → E) (hf : AEStronglyMeasurable f μ) :
    eLpNorm f (ENNReal.ofReal t) μ =
      (∫⁻ x, ENNReal.ofReal (‖f x‖ ^ t) ∂μ) ^ t⁻¹ := by
  rw [eLpNorm_eq_eLpNorm' (by positivity) ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal ht.le, eLpNorm'_ofReal_exponent μ ht]

theorem bandMultiplier_eLpNorm_le {a b P t : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (ht₁ : 1 < t) (ht₂ : t < 2)
    {φ : ℝ → ℂ} (hc : HasCompactSupport φ) (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hv : ∀ u, ¬ (a ≤ |u| ∧ |u| ≤ b) → φ u = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℤ) (J : Finset ℤ) (ε : ℤ → ℝ),
      (∀ j ∈ J, |ε j| ≤ 1) → ∀ {f : ℝ → ℂ}, Integrable f → Measurable f →
        eLpNorm (bandConvolve (bandMultiplierKernel P n J ε φ) f) (ENNReal.ofReal t) volume
          ≤ ENNReal.ofReal (C * (1 + |(n : ℝ)|) ^ (3 : ℕ)) * eLpNorm f (ENNReal.ofReal t) volume := by
  obtain ⟨D, hD, h⟩ := bandMultiplier_strong_moment (P := P) ha hab ht₁ ht₂ hc hφ hv
  have ht : 0 < t := by linarith
  let B := D ^ t⁻¹
  have hB : B ≠ ⊤ := (ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.mpr ht.le) hD.ne).ne
  refine ⟨2 * B.toReal, by positivity, ?_⟩
  intro n J ε hε f hf hfmeas
  let A := (1 + |(n : ℝ)|) ^ (3 : ℕ)
  have hA : 0 < A := by dsimp [A]; positivity
  let g := bandConvolve (bandMultiplierKernel P n J ε φ) f
  have hnorm (x : ℝ) : ‖((2 * A)⁻¹ : ℝ) • g x‖ = ‖g x‖ / (2 * A) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), div_eq_inv_mul]
  have hsmall : eLpNorm (((2 * A)⁻¹ : ℝ) • g) (ENNReal.ofReal t) volume ≤
      B * eLpNorm f (ENNReal.ofReal t) volume := by
    have hg : Integrable g := by
      apply integrable_bandConvolve _ hf
      rw [← bandMultiplierSchwartzSymbol_inverse P n J ε hc hφ]
      exact SchwartzMap.integrable _
    rw [measurable_eLpNorm_ofReal_exponent volume ht _ (hg.aestronglyMeasurable.const_smul _),
      measurable_eLpNorm_ofReal_exponent volume ht _ hf.aestronglyMeasurable,
      ← ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr ht.le)]
    simpa only [Pi.smul_apply, hnorm] using ENNReal.rpow_le_rpow (h n J ε hε hf hfmeas) (inv_nonneg.mpr ht.le)
  have hg : g = ((2 * A : ℝ) • (((2 * A)⁻¹ : ℝ) • g)) := by
    rw [smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
  conv_lhs => change eLpNorm g _ _; rw [hg]
  rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_eq_abs, abs_of_pos (by positivity)]
  refine (mul_le_mul' le_rfl hsmall).trans_eq ?_
  rw [← mul_assoc, show ENNReal.ofReal (2 * A) * B = ENNReal.ofReal ((2 * A) * B.toReal) by
    rw [ENNReal.ofReal_mul (p := 2 * A) (q := B.toReal) (by positivity), ENNReal.ofReal_toReal hB]]
  rw [show (2 * A) * B.toReal = 2 * B.toReal * A by ring]

/-- The Schwartz convolution is the operator on the original test functions. -/
def bandMultiplierOnSchwartz (m : 𝓢(ℝ, ℂ)) (f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) f (𝓕⁻ m)

theorem bandMultiplierOnSchwartz_apply (m : 𝓢(ℝ, ℂ)) (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    bandMultiplierOnSchwartz m f x = bandConvolve ((𝓕⁻ m : 𝓢(ℝ, ℂ)) : ℝ → ℂ) f x := by
  rw [bandMultiplierOnSchwartz, SchwartzMap.convolution_apply]
  simp [convolution_def, bandConvolve, mul_comm]

/-- Extension to the full (L_p) space from a Schwartz estimate. -/
theorem exists_bandMultiplierLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (m : 𝓢(ℝ, ℂ)) {B : ℝ} (hB : 0 ≤ B)
    (hBound : ∀ f : 𝓢(ℝ, ℂ), ‖(bandMultiplierOnSchwartz m f).toLp p‖ ≤ B * ‖f.toLp p‖) :
    ∃ T : Lp ℂ p (volume : Measure ℝ) →L[ℂ] Lp ℂ p volume,
      ‖T‖ ≤ B ∧ ∀ f : 𝓢(ℝ, ℂ), T (f.toLp p) = (bandMultiplierOnSchwartz m f).toLp p := by
  let e := (SchwartzMap.toLpCLM ℂ ℂ p (volume : Measure ℝ)).toLinearMap
  let F := e.comp (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ).flip (𝓕⁻ m)).toLinearMap
  have hF (f : 𝓢(ℝ, ℂ)) : F f = (bandMultiplierOnSchwartz m f).toLp p := by
    change (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ).flip (𝓕⁻ m) f).toLp p =
      (bandMultiplierOnSchwartz m f).toLp p
    rw [SchwartzMap.convolution_flip]
    rfl
  have hN (f : 𝓢(ℝ, ℂ)) : ‖F f‖ ≤ B * ‖e f‖ := by rw [hF]; exact hBound f
  have hd : DenseRange e := SchwartzMap.denseRange_toLpCLM hp
  exact ⟨F.extendOfNorm e, LinearMap.opNorm_extendOfNorm_le hd hB hN,
    fun f => (LinearMap.extendOfNorm_eq hd ⟨B, hN⟩ f).trans (hF f)⟩

end ShowcaseProofs.D
