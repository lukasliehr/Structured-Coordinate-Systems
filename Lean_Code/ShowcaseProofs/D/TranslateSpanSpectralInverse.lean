module

public import Lean_Code.ShowcaseProofs.D.TranslateFourierAnalytic
public import Lean_Code.ShowcaseProofs.D.TranslateSpan
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.Distribution.TemperedDistribution

@[expose] public section

/-! Schwartz functions with Fourier support away from the zeros belong to the translate span. -/

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal FourierTransform SchwartzMap TemperedDistribution Convolution Topology

namespace ShowcaseProofs.D

private theorem translateFourier_smooth {v : ℝ → ℂ} (hv : Integrable v)
    {R : ℝ} (hR : 0 ≤ R) (hvs : ∀ᵐ x ∂volume, R < |x| → v x = 0) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (𝓕 v) := by
  have ha : AnalyticOnNhd ℂ (translateFourierEntire v) univ :=
    fun z _ => (differentiable_translateFourierEntire hv hR hvs).analyticAt z
  have hs : ContDiff ℂ ((⊤ : ℕ∞) : WithTop ℕ∞) (translateFourierEntire v) := ha.contDiff
  rw [show 𝓕 v = translateFourierEntire v ∘ Complex.ofRealCLM from
    funext fun x => (translateFourierEntire_ofReal v x).symm]
  exact (hs.restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff

private theorem smooth_fourierQuotient (F : 𝓢(ℝ, ℂ)) {v : ℝ → ℂ}
    (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (𝓕 v))
    (hF : ∀ x ∈ tsupport (F : ℝ → ℂ), 𝓕 v x ≠ 0) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => F x / 𝓕 v x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport (F : ℝ → ℂ)
  · have hn := hF x hx
    change ContDiffAt ℝ _ (fun y => F y * (𝓕 v y)⁻¹) x
    have hinv : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => (𝓕 v y)⁻¹) x :=
      ((contDiffAt_inv ℂ hn).restrict_scalars ℝ).comp x hs.contDiffAt
    exact F.smooth'.contDiffAt.mul hinv
  · apply contDiffAt_const (c := (0 : ℂ)) |>.congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport (f := (F : ℝ → ℂ))).isOpen_compl.mem_nhds hx] with y hy
    simp [image_eq_zero_of_notMem_tsupport hy]

private theorem fourierQuotient_mul (F : 𝓢(ℝ, ℂ)) {v : ℝ → ℂ}
    (hF : ∀ x ∈ tsupport (F : ℝ → ℂ), 𝓕 v x ≠ 0) (x : ℝ) :
    F x / 𝓕 v x * 𝓕 v x = F x := by
  by_cases hx : x ∈ tsupport (F : ℝ → ℂ)
  · exact div_mul_cancel₀ _ (hF x hx)
  · simp [image_eq_zero_of_notMem_tsupport hx]

private def translateConjugatePairCLM {p : ℝ≥0∞} [Fact (1 ≤ p)] (g : 𝓢(ℝ, ℂ)) :
    LebesgueLp ℂ p →L[ℂ] ℂ :=
  (PointwiseConvergenceCLM.evalCLM _ _ g).comp
    (Lp.toTemperedDistributionCLM ℂ (volume : Measure ℝ) p)

private theorem translateConjugatePairCLM_apply {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (g : 𝓢(ℝ, ℂ)) (u : LebesgueLp ℂ p) :
    translateConjugatePairCLM g u = ∫ x, g x * u x := Lp.toTemperedDistribution_apply u g

theorem integral_smul_translate_eq_of_convolution {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (v : LebesgueLp ℂ p) (hv : Integrable (v : ℝ → ℂ))
    (H G : 𝓢(ℝ, ℂ))
    (hconv : (H : ℝ → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ] (v : ℝ → ℂ) =ᵐ[volume] G) :
    (∫ a, H a • translate a v) = G.toLp p volume := by
  let U := Lp.toTemperedDistributionCLM ℂ (volume : Measure ℝ) p
  apply sub_eq_zero.mp
  apply (LinearMap.ker_eq_bot'.mp (Lp.ker_toTemperedDistributionCLM_eq_bot
    (F := ℂ) (μ := (volume : Measure ℝ)) (p := p))) _
  change U ((∫ a, H a • translate a v) - G.toLp p volume) = 0
  rw [map_sub, sub_eq_zero]
  ext g
  let T := translateConjugatePairCLM (p := p) g
  change T (∫ a, H a • translate a v) = T (G.toLp p volume)
  have hI : Integrable (fun a => H a • translate a v) := by
    apply Integrable.mono' (H.integrable.norm.mul_const ‖v‖)
      (H.continuous.smul (continuous_translate hp v)).aestronglyMeasurable
    exact Eventually.of_forall fun a => by
      change ‖H a • translate a v‖ ≤ ‖H a‖ * ‖v‖
      rw [norm_smul, norm_translate]
  have hg' : (∫ x, g x * G.toLp p volume x) = ∫ x, g x * G x := by
    apply integral_congr_ae
    filter_upwards [G.coeFn_toLp p volume] with x hx
    rw [hx]
  rw [← T.integral_comp_comm hI,
    show T (G.toLp p volume) = ∫ x, g x * G x from (translateConjugatePairCLM_apply g _).trans hg']
  have hT (a : ℝ) : T (H a • translate a v) = ∫ x, g x * (H a * v (x-a)) := by
    rw [translateConjugatePairCLM_apply]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul (H a) (translate a v), translate_ae a v] with x hx hy
    simp [hx, hy, smul_eq_mul]
  simp_rw [hT]
  have hHi : Integrable (H : ℝ → ℂ) := H.integrable
  have hI₀ : Integrable (fun z : ℝ × ℝ => H z.2 * v (z.1 - z.2)) (volume.prod volume) :=
    hHi.convolution_integrand (ContinuousLinearMap.mul ℂ ℂ) hv
  have hI₁ := hI₀.bdd_mul (g.continuous.comp continuous_fst).aestronglyMeasurable
    (Eventually.of_forall fun z : ℝ × ℝ => g.toBoundedContinuousFunction.norm_coe_le_norm z.1)
  rw [← integral_integral_swap hI₁]
  apply integral_congr_ae
  filter_upwards [hconv] with x hx
  rw [integral_const_mul]
  change g x * ((H : ℝ → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ] (v : ℝ → ℂ)) x = _
  rw [hx]

theorem fourierSupported_mem_translateSpan {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (v : LebesgueLp ℂ p) (hv : Integrable (v : ℝ → ℂ))
    {R : ℝ} (hR : 0 ≤ R) (hvs : ∀ᵐ x ∂volume, R < |x| → v x = 0)
    (G : 𝓢(ℝ, ℂ)) (hc : HasCompactSupport ((𝓕 G : 𝓢(ℝ, ℂ)) : ℝ → ℂ))
    (hne : ∀ x ∈ tsupport ((𝓕 G : 𝓢(ℝ, ℂ)) : ℝ → ℂ), 𝓕 (v : ℝ → ℂ) x ≠ 0) :
    G.toLp p volume ∈ translateSpan v := by
  let F := 𝓕 G
  let W (x : ℝ) := F x / 𝓕 (v : ℝ → ℂ) x
  have hW : HasCompactSupport W := HasCompactSupport.of_support_subset_isCompact hc
    (fun x hx => subset_closure (show F x ≠ 0 from fun he => hx (show W x = 0 by simp [W, he])))
  let S := hW.toSchwartzMap (smooth_fourierQuotient F (translateFourier_smooth hv hR hvs) hne)
  let H := 𝓕⁻ S
  let f := (H : ℝ → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ] (v : ℝ → ℂ)
  have hHi : Integrable (H : ℝ → ℂ) := H.integrable
  have hf : Integrable f := hHi.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hv
  have hFourier (x : ℝ) : 𝓕 f x = (𝓕 G) x := by
    rw [show 𝓕 f x = _ from Real.fourier_mul_convolution_eq hHi hv x, ← SchwartzMap.fourier_coe,
      FourierTransform.fourier_fourierInv_eq]
    exact fourierQuotient_mul F hne x
  have hz : 𝓕 (f - (G : ℝ → ℂ)) = 0 := by
    funext x
    simp_rw [Real.fourier_real_eq_integral_exp_smul]
    simp only [Pi.sub_apply, smul_sub, Pi.zero_apply]
    rw [integral_sub]
    · rw [← Real.fourier_real_eq_integral_exp_smul, ← Real.fourier_real_eq_integral_exp_smul,
        ← SchwartzMap.fourier_coe, hFourier, sub_self]
    · exact hf.bdd_mul (c := 1) (by fun_prop)
        (Eventually.of_forall fun _ => (Complex.norm_exp_ofReal_mul_I _).le)
    · have hGi : Integrable (G : ℝ → ℂ) := G.integrable
      exact hGi.bdd_mul (c := 1) (by fun_prop)
        (Eventually.of_forall fun _ => (Complex.norm_exp_ofReal_mul_I _).le)
  have hconv : f =ᵐ[volume] G := (ae_eq_zero_of_translateFourier_eq_zero (hf.sub G.integrable) hz).mono
    fun x hx => sub_eq_zero.mp hx
  rw [← integral_smul_translate_eq_of_convolution hp v hv H G hconv]
  exact integral_smul_translate_mem hp v H H.continuous H.integrable

end ShowcaseProofs.D
