module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

@[expose] public section

/-! Analytic extension and isolated zeros of the Fourier transform of a supported integrable input. -/

noncomputable section
open MeasureTheory Filter Set
open scoped FourierTransform Topology SchwartzMap RealInnerProductSpace

namespace ShowcaseProofs.D

def translateFourierSlope (x : ℝ) : ℂ :=
  ((-(2 * Real.pi * x) : ℝ) : ℂ) * Complex.I

def translateFourierEntire (v : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ x, Complex.exp (translateFourierSlope x * z) * v x

theorem translateFourierEntire_ofReal (v : ℝ → ℂ) (ξ : ℝ) :
    translateFourierEntire v ξ = 𝓕 v ξ := by
  rw [translateFourierEntire, Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    simp only [smul_eq_mul, translateFourierSlope]
    congr 2
    push_cast
    ring

theorem differentiable_translateFourierEntire {v : ℝ → ℂ} (hv : Integrable v)
    {R : ℝ} (hR : 0 ≤ R) (hvs : ∀ᵐ x ∂volume, R < |x| → v x = 0) :
    Differentiable ℂ (translateFourierEntire v) := by
  intro z
  let κ := translateFourierSlope
  let F (w : ℂ) (x : ℝ) := Complex.exp (κ x * w) * v x
  let F' (w : ℂ) (x : ℝ) := Complex.exp (κ x * w) * κ x * v x
  let A := 2 * Real.pi * R
  let B := Real.exp (A * (‖z‖ + 1))
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := (Real.exp_pos _).le
  have hκm : Continuous κ := by
    change Continuous (fun x : ℝ => ((-(2 * Real.pi * x) : ℝ) : ℂ) * Complex.I)
    fun_prop
  have hκ (x : ℝ) (hx : |x| ≤ R) : ‖κ x‖ ≤ A := by
    simp only [κ, translateFourierSlope, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
      mul_one, abs_neg, abs_mul]
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg Real.pi_pos.le]
    exact mul_le_mul_of_nonneg_left hx (by positivity)
  have hnorm (w : ℂ) (hw : w ∈ Metric.ball z 1) (x : ℝ) (hx : |x| ≤ R) :
      ‖Complex.exp (κ x * w)‖ ≤ B := by
    have hw' : ‖w‖ ≤ ‖z‖ + 1 := by
      have h := (norm_sub_norm_le w z).trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hw : ‖w - z‖ < 1)
      linarith
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    exact (Complex.re_le_norm _).trans (by
      rw [norm_mul]
      exact mul_le_mul (hκ x hx) hw' (norm_nonneg _) hA)
  have hFm (w : ℂ) : AEStronglyMeasurable (F w) volume :=
    ((Complex.continuous_exp.comp (hκm.mul continuous_const)).aestronglyMeasurable).mul hv.1
  have hF'm (w : ℂ) : AEStronglyMeasurable (F' w) volume :=
    (((Complex.continuous_exp.comp (hκm.mul continuous_const)).mul hκm).aestronglyMeasurable).mul hv.1
  have hi : Integrable (F z) := by
    refine (hv.norm.const_mul B).mono' (hFm z) ?_
    filter_upwards [hvs] with x h
    by_cases hx : |x| ≤ R
    · rw [show ‖F z x‖ = ‖Complex.exp (κ x * z)‖ * ‖v x‖ from norm_mul _ _]
      exact mul_le_mul_of_nonneg_right (hnorm z (Metric.mem_ball_self zero_lt_one) x hx) (norm_nonneg _)
    · simp [F, h (lt_of_not_ge hx)]
  have hb : ∀ᵐ x ∂volume, ∀ w ∈ Metric.ball z 1, ‖F' w x‖ ≤ (B * A) * ‖v x‖ := by
    filter_upwards [hvs] with x h
    intro w hw
    by_cases hx : |x| ≤ R
    · simp only [F', norm_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (hnorm w hw x hx) (hκ x hx) (norm_nonneg _) hB) (norm_nonneg _)
    · simp [F', h (lt_of_not_ge hx)]
  have hd (x : ℝ) (w : ℂ) : HasDerivAt (fun w => F w x) (F' w x) w :=
    by simpa only [F, F', id_eq, mul_one] using (((hasDerivAt_id w).const_mul (κ x)).cexp.mul_const (v x))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z zero_lt_one)
    (Eventually.of_forall hFm) hi (hF'm z) hb (hv.norm.const_mul (B * A))
    (Eventually.of_forall fun x w _ => hd x w)).2.differentiableAt

theorem ae_eq_zero_of_translateFourier_eq_zero {v : ℝ → ℂ} (hv : Integrable v)
    (hF : 𝓕 v = 0) : ∀ᵐ x ∂volume, v x = 0 := by
  apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hv.locallyIntegrable
  intro g hg hc
  let ψ (x : ℝ) := (g x : ℂ)
  have hψc : HasCompactSupport ψ := hc.comp_left Complex.ofReal_zero
  let G : 𝓢(ℝ, ℂ) := hψc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg)
  let H := 𝓕⁻ G
  have hH : Integrable (H : ℝ → ℂ) volume := H.integrable
  have hpair := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (e := Real.fourierChar) (L := innerₗ ℝ) Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ hH hv
  have he : (∫ x, (𝓕 H : 𝓢(ℝ, ℂ)) x * v x) = ∫ x, H x * 𝓕 v x := by
    simp_rw [SchwartzMap.fourier_coe, Real.fourier_eq]
    simpa only [smul_eq_mul, flip_innerₗ, VectorFourier.fourierIntegral, innerₗ_apply_apply] using hpair
  rw [show 𝓕 H = G from FourierTransform.fourier_fourierInv_eq G, hF] at he
  change (∫ x, G x * v x) = 0
  simpa only [Pi.zero_apply, mul_zero, integral_zero] using he

theorem finite_translateFourier_zeros_in_compact {v : ℝ → ℂ} (hv : Integrable v)
    (hv₀ : ¬∀ᵐ x ∂volume, v x = 0) {R : ℝ} (hR : 0 ≤ R)
    (hvs : ∀ᵐ x ∂volume, R < |x| → v x = 0) {K : Set ℝ} (hK : IsCompact K) :
    (K ∩ {x | 𝓕 v x = 0}).Finite := by
  have ha : AnalyticOnNhd ℂ (translateFourierEntire v) univ :=
    fun z _ => (differentiable_translateFourierEntire hv hR hvs).analyticAt z
  have hn : ¬EqOn (translateFourierEntire v) 0 univ := by
    intro he
    apply hv₀
    apply ae_eq_zero_of_translateFourier_eq_zero hv
    funext x
    rw [← translateFourierEntire_ofReal]
    exact he (mem_univ (x : ℂ))
  have hcz := (ha.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ).resolve_left hn
  let S := ((↑) : ℝ → ℂ) '' K
  have hS : IsCompact S := hK.image Complex.continuous_ofReal
  have hs := hS.finite_sdiff_of_mem_codiscreteWithin
    ((Filter.codiscreteWithin_mono (subset_univ S)) hcz)
  refine (hs.preimage Complex.ofReal_injective.injOn).subset ?_
  rintro x ⟨hx, hF⟩
  exact ⟨⟨x, hx, rfl⟩, fun hn => hn ((translateFourierEntire_ofReal v x).trans hF)⟩

end ShowcaseProofs.D
