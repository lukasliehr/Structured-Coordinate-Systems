module

public import Lean_Code.ShowcaseProofs.D.BandBadOutput

@[expose] public section

/-! Sum the bad outputs off the union of the triple intervals. -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal

namespace ShowcaseProofs.D

def bandConvolve (K f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ y, K (x - y) * f y

theorem integrable_bandConvolve_integrand {K f : ℝ → ℂ} (hK : Continuous K)
    {M : ℝ} (hM : ∀ x, ‖K x‖ ≤ M) (hf : Integrable f) (x : ℝ) :
    Integrable (fun y => K (x - y) * f y) :=
  hf.bdd_mul (hK.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    (Eventually.of_forall fun _ => hM _)

theorem continuous_bandConvolve {K f : ℝ → ℂ} (hK : Continuous K)
    {M : ℝ} (hM : ∀ x, ‖K x‖ ≤ M) (hf : Integrable f) :
    Continuous (bandConvolve K f) := by
  refine continuous_of_dominated
    (fun x => (integrable_bandConvolve_integrand hK hM hf x).aestronglyMeasurable)
    (fun x => Eventually.of_forall fun y => ?_) (hf.norm.const_mul M) ?_
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hM (x - y)) (norm_nonneg _)
  · exact Eventually.of_forall fun y => (hK.comp (continuous_id.sub continuous_const)).mul continuous_const

theorem bandConvolve_sub {K f g : ℝ → ℂ} (hK : Continuous K)
    {M : ℝ} (hM : ∀ x, ‖K x‖ ≤ M) (hf : Integrable f) (hg : Integrable g) (x : ℝ) :
    bandConvolve K (f - g) x = bandConvolve K f x - bandConvolve K g x := by
  simp only [bandConvolve, Pi.sub_apply, mul_sub]
  exact integral_sub (integrable_bandConvolve_integrand hK hM hf x)
    (integrable_bandConvolve_integrand hK hM hg x)

private theorem bandBadOutput_eq_convolve (K f : ℝ → ℂ) (j k : ℤ) (x : ℝ) :
    bandBadOutput K f j k x = bandConvolve K (dyadicBadPiece f j k) x := by
  rw [bandBadOutput, bandConvolve, ← integral_indicator (measurableSet_dyadicInterval j k)]
  congr 1
  funext y
  by_cases hy : y ∈ dyadicInterval j k
  · rw [dyadicBadPiece, indicator_of_mem hy, indicator_of_mem hy]
  · rw [dyadicBadPiece, indicator_of_notMem hy, indicator_of_notMem hy, mul_zero]

theorem lintegral_bandBadSum_le (K : ℝ → ℂ) (hK : Differentiable ℝ K)
    {M C : ℝ} (hM : ∀ x, ‖K x‖ ≤ M) (hC : 0 ≤ C) (hD : ∀ z ≠ 0, ‖deriv K z‖ ≤ C / |z| ^ 2)
    {f : ℝ → ℂ} (hf : Integrable f) (t : ℝ) :
    (∫⁻ x in (⋃ i : DyadicBadIndex f t, dyadicTriple i.val.1 i.val.2)ᶜ,
      ‖bandConvolve K (f - dyadicGoodPart f t) x‖ₑ) ≤ ENNReal.ofReal ((16 / 3) * C * ∫ y, ‖f y‖) := by
  let U := dyadicBadUnion f t
  let V := (⋃ i : DyadicBadIndex f t, dyadicTriple i.val.1 i.val.2)ᶜ
  let W (i : DyadicBadIndex f t) := dyadicInterval i.val.1 i.val.2
  let T (i : DyadicBadIndex f t) (x : ℝ) := bandBadOutput K f i.val.1 i.val.2 x
  let u := f - dyadicGoodPart f t
  have hu : Integrable u := hf.sub (dyadicGoodPart_L1 hf t).1
  have hW (i : DyadicBadIndex f t) : MeasurableSet (W i) := measurableSet_dyadicInterval _ _
  have hdis := pairwise_disjoint_maximalDyadicBad f t
  have hmeas (i : DyadicBadIndex f t) : Continuous (T i) := by
    have he : T i = bandConvolve K (dyadicBadPiece f i.val.1 i.val.2) :=
      funext (bandBadOutput_eq_convolve K f _ _)
    rw [he]
    exact continuous_bandConvolve hK.continuous hM (integrable_dyadicBadPiece hf _ _)
  have hpoint (x : ℝ) : ‖bandConvolve K u x‖ₑ ≤ ∑' i, ‖T i x‖ₑ := by
    let F (y : ℝ) := K (x - y) * u y
    have hi := integrable_bandConvolve_integrand hK.continuous hM hu x
    have hsum := hasSum_integral_iUnion (f := F) (μ := volume) hW hdis hi.integrableOn
    have hsumNorm := hasSum_integral_iUnion (f := fun y => ‖F y‖) (μ := volume) hW hdis
      hi.norm.integrableOn
    have he (i : DyadicBadIndex f t) : (∫ y in W i, F y) = T i x := by
      apply setIntegral_congr_fun (hW i)
      intro y hy
      change K (x - y) * (f y - dyadicGoodPart f t y) = _
      rw [dyadicGoodPart_on i hy]
    have hnorm : Summable (fun i => ‖T i x‖) := hsumNorm.summable.of_nonneg_of_le
      (fun _ => norm_nonneg _) (fun i => he i ▸ norm_integral_le_integral_norm _)
    have hs : (∑' i, T i x) = bandConvolve K u x := by
      simp only [he] at hsum
      rw [hsum.tsum_eq]
      change (∫ y in U, F y) = _
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      change K (x - y) * (f y - dyadicGoodPart f t y) = 0
      rw [dyadicGoodPart_off hy, sub_self, mul_zero]
    rw [← hs, ← ofReal_norm]
    refine (ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm hnorm)).trans_eq ?_
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hnorm]
    simp only [ofReal_norm]
  refine (lintegral_mono hpoint).trans ?_
  rw [lintegral_tsum (fun i => (hmeas i).measurable.enorm.aemeasurable)]
  have hsumF := hasSum_integral_iUnion (f := fun y => ‖f y‖) (μ := volume)
    hW hdis hf.norm.integrableOn
  have hsumB : Summable (fun i : DyadicBadIndex f t => ∫ y, ‖dyadicBadPiece f i.val.1 i.val.2 y‖) :=
    (hsumF.summable.mul_left 2).of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (fun i => integral_norm_dyadicBadPiece_le hf i.val.1 i.val.2)
  calc
    _ ≤ ∑' i : DyadicBadIndex f t, ENNReal.ofReal ((8 / 3) * C *
      ∫ y, ‖dyadicBadPiece f i.val.1 i.val.2 y‖) := by
      apply ENNReal.tsum_le_tsum
      intro i
      refine (lintegral_mono_set (s := V) (t := (dyadicTriple i.val.1 i.val.2)ᶜ)
        (compl_subset_compl.mpr (subset_iUnion
          (fun j : DyadicBadIndex f t => dyadicTriple j.val.1 j.val.2) i))).trans ?_
      exact lintegral_norm_bandBadOutput_le K hK hC hD hf i.val.1 i.val.2
    _ = ENNReal.ofReal ((8 / 3) * C * ∑' i : DyadicBadIndex f t,
      ∫ y, ‖dyadicBadPiece f i.val.1 i.val.2 y‖) := by
      rw [← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg _ (hsumB.mul_left _)]
      exact fun _ => mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _)
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have hmajor (i : DyadicBadIndex f t) :
          (∫ y, ‖dyadicBadPiece f i.val.1 i.val.2 y‖) ≤
            2 * ∫ y in dyadicInterval i.val.1 i.val.2, ‖f y‖ :=
        integral_norm_dyadicBadPiece_le hf i.val.1 i.val.2
      have hle := hsumB.tsum_le_tsum hmajor (hsumF.summable.mul_left 2)
      rw [tsum_mul_left, hsumF.tsum_eq] at hle
      have hbound := setIntegral_le_integral (s := U) hf.norm (Eventually.of_forall fun _ => norm_nonneg _)
      have hle' := hle.trans (mul_le_mul_of_nonneg_left hbound (by norm_num : (0 : ℝ) ≤ 2))
      calc
        _ ≤ ((8 / 3 : ℝ) * C) * (2 * ∫ y, ‖f y‖) :=
          mul_le_mul_of_nonneg_left hle' (by positivity)
        _ = _ := by ring

end ShowcaseProofs.D
