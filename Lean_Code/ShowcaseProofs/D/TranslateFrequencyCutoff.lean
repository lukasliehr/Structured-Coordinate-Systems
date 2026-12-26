module

public import Lean_Code.ShowcaseProofs.D.BandFourierScaling
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

@[expose] public section

/-! The fixed smooth frequency cutoff and the scaling of its inverse transform. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal FourierTransform SchwartzMap Topology

namespace ShowcaseProofs.D

def translateFrequencyBump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

def translateFrequencyCutoff : 𝓢(ℝ, ℂ) :=
  (translateFrequencyBump.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp translateFrequencyBump.contDiff)

theorem translateFrequencyCutoff_eq_one {x : ℝ} (hx : |x| ≤ 1 / 2) :
    translateFrequencyCutoff x = 1 := by
  change (translateFrequencyBump x : ℂ) = 1
  rw [translateFrequencyBump.one_of_mem_closedBall (by simpa [translateFrequencyBump, Metric.mem_closedBall, Real.dist_eq] using hx),
    Complex.ofReal_one]

theorem translateFrequencyCutoff_eq_zero {x : ℝ} (hx : 1 ≤ |x|) :
    translateFrequencyCutoff x = 0 := by
  change (translateFrequencyBump x : ℂ) = 0
  rw [translateFrequencyBump.zero_of_le_dist (by simpa [translateFrequencyBump, Real.dist_eq] using hx),
    Complex.ofReal_zero]

def cutoffDilation (d : ℝ) (hd : 0 < d) : ℝ ≃L[ℝ] ℝ where
  toLinearEquiv := LinearEquiv.smulOfNeZero ℝ ℝ d⁻¹ (inv_ne_zero hd.ne')
  continuous_toFun := continuous_const.mul continuous_id
  continuous_invFun := continuous_const.mul continuous_id

def translatedFrequencyCutoff (a d : ℝ) (hd : 0 < d) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.compCLMOfAntilipschitz ℂ
    (g := fun x => cutoffDilation d hd (x + -a)) (by fun_prop)
    ((cutoffDilation d hd).antilipschitzWith.comp (isometry_add_right (-a)).antilipschitzWith)
    translateFrequencyCutoff

theorem translatedFrequencyCutoff_apply (a d : ℝ) (hd : 0 < d) (x : ℝ) :
    translatedFrequencyCutoff a d hd x = translateFrequencyCutoff (d⁻¹ * (x-a)) := rfl

theorem integral_fourierInv_translateFrequencyCutoff :
    (∫ x, (𝓕⁻ translateFrequencyCutoff) x) = 1 := by
  have h : (𝓕 (𝓕⁻ translateFrequencyCutoff) : 𝓢(ℝ, ℂ)) = translateFrequencyCutoff :=
    FourierTransform.fourier_fourierInv_eq translateFrequencyCutoff
  have h' := congrArg (fun f : 𝓢(ℝ, ℂ) => f 0) h
  change (𝓕 (𝓕⁻ translateFrequencyCutoff)) 0 = translateFrequencyCutoff 0 at h'
  rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul,
    translateFrequencyCutoff_eq_one (by norm_num : |(0 : ℝ)| ≤ 1 / 2)] at h'
  simpa using h'

private theorem fourierInv_comp_sub_right (g : ℝ → ℂ) (a x : ℝ) :
    𝓕⁻ (fun v => g (v-a)) x =
      Complex.exp (((2 * Real.pi * a * x : ℝ) : ℂ) * Complex.I) * 𝓕⁻ g x := by
  rw [Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq_fourier_neg,
    Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
    ← integral_const_mul]
  let f (v : ℝ) := Complex.exp (((2 * Real.pi * a * x : ℝ) : ℂ) * Complex.I) *
    (Complex.exp ((↑(-2 * Real.pi * v * -x) : ℂ) * Complex.I) • g v)
  have he (v : ℝ) : Complex.exp ((↑(-2 * Real.pi * v * -x) : ℂ) * Complex.I) • g (v-a) =
      f (v-a) := by
    unfold f
    rw [smul_eq_mul, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  simp_rw [he]
  exact (measurePreserving_sub_right (volume : Measure ℝ) a).integral_comp
    (Homeomorph.addRight (-a)).measurableEmbedding f

theorem fourierInv_translatedFrequencyCutoff (a d : ℝ) (hd : 0 < d) (x : ℝ) :
    (𝓕⁻ (translatedFrequencyCutoff a d hd)) x =
      Complex.exp (((2 * Real.pi * a * x : ℝ) : ℂ) * Complex.I) *
        (d : ℂ) * (𝓕⁻ translateFrequencyCutoff) (d*x) := by
  let h (z : ℝ) := translateFrequencyCutoff (d⁻¹ * z)
  rw [SchwartzMap.fourierInv_coe, show (translatedFrequencyCutoff a d hd : ℝ → ℂ) =
    (fun y => h (y-a)) from funext (translatedFrequencyCutoff_apply a d hd),
    fourierInv_comp_sub_right h a x]
  rw [show 𝓕⁻ h x = _ from fourierInv_comp_inv_mul translateFrequencyCutoff hd x,
    SchwartzMap.fourierInv_coe]
  ring

theorem norm_fourierInv_translatedFrequencyCutoff_toLp {p : ℝ≥0∞}
    (hp : 0 < p.toReal) (hp' : p ≠ ⊤) (a d : ℝ) (hd : 0 < d) :
    ‖(𝓕⁻ (translatedFrequencyCutoff a d hd)).toLp p volume‖ =
      d ^ (1 - p.toReal⁻¹) * ‖(𝓕⁻ translateFrequencyCutoff).toLp p volume‖ := by
  let H := 𝓕⁻ translateFrequencyCutoff
  have hp₀ : p ≠ 0 := by
    intro h
    simpa [h] using hp
  rw [SchwartzMap.norm_toLp' hp₀ hp', SchwartzMap.norm_toLp' hp₀ hp']
  have he (x : ℝ) : ‖(𝓕⁻ (translatedFrequencyCutoff a d hd)) x‖ =
      d * ‖H (d*x)‖ := by
    rw [fourierInv_translatedFrequencyCutoff, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I,
      one_mul, Complex.norm_real, Real.norm_of_nonneg hd.le]
  simp_rw [he, Real.mul_rpow hd.le (norm_nonneg _)]
  have hscale : (∫ x : ℝ, ‖H (d*x)‖ ^ p.toReal) =
      |d|⁻¹ * ∫ x, ‖H x‖ ^ p.toReal :=
    by simpa only [abs_inv, smul_eq_mul] using
      Measure.integral_comp_mul_left (fun x => ‖H x‖ ^ p.toReal) d
  have hr : d ^ p.toReal * d⁻¹ = d ^ (p.toReal - 1) := by
    rw [Real.rpow_sub hd, Real.rpow_one, div_eq_mul_inv]
  rw [integral_const_mul, hscale, abs_of_pos hd, ← mul_assoc, hr,
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hd.le]
  congr 1
  field_simp [hp.ne']

end ShowcaseProofs.D
