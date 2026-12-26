module

public import Lean_Code.ShowcaseProofs.D.TranslateSpanSpectralInverse
public import Lean_Code.ShowcaseProofs.D.TranslateFrequencyCutoff
public import Lean_Code.Basis.RealScalars

@[expose] public section

/-! Approximate a Schwartz function by smooth functions with bounded Fourier support. -/

noncomputable section
open MeasureTheory Filter Set StructuredBases
open scoped ENNReal SchwartzMap FourierTransform Topology Convolution

namespace ShowcaseProofs.D

theorem productMultiplierSchwartz_toLp_eq_integral {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (m f : 𝓢(ℝ, ℂ))
    (P : 𝓢(ℝ, ℂ)) (hP : ∀ x, P x = m x * (𝓕 f) x) :
    let G := 𝓕⁻ P
    G.toLp p volume = ∫ a, (𝓕⁻ m) a • translate a (f.toLp p volume) := by
  let H := 𝓕⁻ m
  let G : 𝓢(ℝ, ℂ) := 𝓕⁻ P
  have hG : G = SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) H f := by
    have hfreq : (𝓕 G : 𝓢(ℝ, ℂ)) = 𝓕 (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) H f) := by
      change 𝓕 (𝓕⁻ P : 𝓢(ℝ, ℂ)) = _
      rw [FourierTransform.fourier_fourierInv_eq, SchwartzMap.fourier_convolution,
        show 𝓕 H = m from FourierTransform.fourier_fourierInv_eq m]
      ext x
      rw [SchwartzMap.pairing_apply_apply, ContinuousLinearMap.mul_apply']
      exact hP x
    simpa only [FourierTransform.fourierInv_fourier_eq] using congrArg (fun g : 𝓢(ℝ, ℂ) => 𝓕⁻ g) hfreq
  have hf : Integrable (f.toLp p volume : ℝ → ℂ) := f.integrable.congr (f.coeFn_toLp p volume).symm
  have hc : (H : ℝ → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ] (f.toLp p volume : ℝ → ℂ) =ᵐ[volume] G := by
    apply Eventually.of_forall
    intro x
    rw [hG, SchwartzMap.convolution_apply, convolution_def, convolution_def]
    apply integral_congr_ae
    filter_upwards [((volume : Measure ℝ).measurePreserving_sub_left x).quasiMeasurePreserving.ae_eq_comp
      (f.coeFn_toLp p volume)] with y hy
    simp only [Function.comp_def] at hy
    rw [hy]
  exact (integral_smul_translate_eq_of_convolution hp (f.toLp p volume) hf H G hc).symm

def translateBandlimitedApprox (f : 𝓢(ℝ, ℂ)) (n : ℕ) : 𝓢(ℝ, ℂ) :=
  𝓕⁻ (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ)
    (translatedFrequencyCutoff 0 ((n : ℝ) + 1) (by positivity)) (𝓕 f))

theorem translateBandlimitedApprox_hasCompactSupport (f : 𝓢(ℝ, ℂ)) (n : ℕ) :
    HasCompactSupport ((𝓕 (translateBandlimitedApprox f n) : 𝓢(ℝ, ℂ)) : ℝ → ℂ) := by
  let d : ℝ := n + 1
  have hd : 0 < d := by dsimp [d]; positivity
  apply HasCompactSupport.of_support_subset_isCompact (K := Icc (-d) d) isCompact_Icc
  intro x hx
  apply abs_le.mp
  by_contra! h
  have he : 1 ≤ |d⁻¹ * (x-0)| := by
    rw [sub_zero, abs_mul, abs_inv, abs_of_pos hd, inv_mul_eq_div, le_div_iff₀ hd, one_mul]
    exact h.le
  apply hx
  change (𝓕 (translateBandlimitedApprox f n)) x = 0
  rw [translateBandlimitedApprox, FourierTransform.fourier_fourierInv_eq,
    SchwartzMap.pairing_apply_apply, ContinuousLinearMap.mul_apply', translatedFrequencyCutoff_apply,
    translateFrequencyCutoff_eq_zero he, zero_mul]

theorem tendsto_translateBandlimitedApprox {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (f : 𝓢(ℝ, ℂ)) :
    Tendsto (fun n : ℕ => (translateBandlimitedApprox f n).toLp p volume)
      atTop (𝓝 (f.toLp p volume)) := by
  let H := 𝓕⁻ translateFrequencyCutoff
  let u := f.toLp p volume
  let h (n : ℕ) (a : ℝ) := H a • translate (a / ((n : ℝ) + 1)) u
  have he (n : ℕ) : (translateBandlimitedApprox f n).toLp p volume = ∫ a, h n a := by
    let d : ℝ := n + 1
    have hd : 0 < d := by dsimp [d]; positivity
    let m := translatedFrequencyCutoff 0 d hd
    let P := SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) m (𝓕 f)
    have hP (x : ℝ) : P x = m x * (𝓕 f) x := SchwartzMap.pairing_apply_apply _ _ _ x
    change (𝓕⁻ P : 𝓢(ℝ, ℂ)).toLp p volume = _
    rw [productMultiplierSchwartz_toLp_eq_integral hp m f P hP]
    change (∫ a, (𝓕⁻ (translatedFrequencyCutoff 0 d hd)) a • translate a u) = _
    simp_rw [fourierInv_translatedFrequencyCutoff]
    change (∫ a, (Complex.exp (((2 * Real.pi * 0 * a : ℝ) : ℂ) * Complex.I) *
      (d : ℂ) * H (d*a)) • translate a u) = _
    simp only [mul_zero, zero_mul, Complex.ofReal_zero, Complex.exp_zero, one_mul, mul_smul]
    let J (a : ℝ) := H a • translate (a / d) u
    have hJ (a : ℝ) : J (d*a) = H (d*a) • translate a u := by
      change H (d*a) • translate (d*a/d) u = _
      rw [show d*a/d = a by field_simp]
    have hs := Measure.integral_comp_mul_left J d
    simp_rw [hJ] at hs
    rw [integral_smul, hs, abs_inv, abs_of_pos hd, ofReal_smul_Lp, smul_smul,
      mul_inv_cancel₀ hd.ne', one_smul]
  have ht : Tendsto (fun n => ∫ a, h n a) atTop (𝓝 (∫ a, H a • u)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun a => ‖H a‖ * ‖u‖)
    · exact Eventually.of_forall fun n =>
        (H.continuous.smul ((continuous_translate hp u).comp (continuous_id.div_const _))).aestronglyMeasurable
    · exact Eventually.of_forall fun n => Eventually.of_forall fun a => by
        change ‖H a • translate (a / ((n : ℝ) + 1)) u‖ ≤ _
        rw [norm_smul, norm_translate]
    · exact H.integrable.norm.mul_const _
    · exact Eventually.of_forall fun a => by
        have hs := (tendsto_const_div_atTop_nhds_zero_nat a).comp (tendsto_add_atTop_nat 1)
        have hs' : Tendsto (fun n : ℕ => a / ((n : ℝ) + 1)) atTop (𝓝 0) := by
          simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using hs
        simpa only [h, Function.comp_def, translate_zero] using
          ((continuous_translate hp u).continuousAt.tendsto.comp hs').const_smul (H a)
  rw [integral_smul_const, integral_fourierInv_translateFrequencyCutoff, one_smul] at ht
  simpa only [he] using ht

end ShowcaseProofs.D
