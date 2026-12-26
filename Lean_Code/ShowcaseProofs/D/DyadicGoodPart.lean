module

public import Lean_Code.ShowcaseProofs.D.DyadicBadPiece

@[expose] public section

/-! The good part of the dyadic decomposition and its L1 and L2 bounds. -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal

namespace ShowcaseProofs.D

/-- Keep f off the bad cells and replace f by its mean on each bad cell. -/
def dyadicGoodPart (f : ℝ → ℂ) (t : ℝ) (x : ℝ) : ℂ :=
  (dyadicBadUnion f t)ᶜ.indicator f x +
    ∑' i : DyadicBadIndex f t, (dyadicInterval i.val.1 i.val.2).indicator
      (fun _ => dyadicMean f i.val.1 i.val.2) x

theorem dyadicGoodPart_on {f : ℝ → ℂ} {t x : ℝ} (i : DyadicBadIndex f t)
    (hx : x ∈ dyadicInterval i.val.1 i.val.2) :
    dyadicGoodPart f t x = dyadicMean f i.val.1 i.val.2 := by
  have hm : x ∈ dyadicBadUnion f t := mem_iUnion.mpr ⟨i, hx⟩
  rw [dyadicGoodPart, indicator_of_notMem (show x ∉ (dyadicBadUnion f t)ᶜ by simpa only
    [mem_compl_iff, not_not] using hm), zero_add, tsum_eq_single i, indicator_of_mem hx]
  intro j hj
  exact indicator_of_notMem (fun h => Set.disjoint_left.mp
    (pairwise_disjoint_maximalDyadicBad f t hj) h hx) _

theorem dyadicGoodPart_off {f : ℝ → ℂ} {t x : ℝ} (hx : x ∉ dyadicBadUnion f t) :
    dyadicGoodPart f t x = f x := by
  rw [dyadicGoodPart, indicator_of_mem (show x ∈ (dyadicBadUnion f t)ᶜ from hx)]
  have he (i : DyadicBadIndex f t) :
      (dyadicInterval i.val.1 i.val.2).indicator (fun _ => dyadicMean f i.val.1 i.val.2) x = 0 :=
    indicator_of_notMem (fun h => hx (mem_iUnion.mpr ⟨i, h⟩)) _
  simp [he]

theorem ae_norm_dyadicGoodPart_le {f : ℝ → ℂ} (hf : Integrable f) {t : ℝ} (ht : 0 < t) :
    ∀ᵐ x ∂volume, ‖dyadicGoodPart f t x‖ ≤ 2 * t := by
  filter_upwards [ae_norm_le_of_not_mem_dyadicBadUnion hf ht] with x hx
  by_cases hb : x ∈ dyadicBadUnion f t
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hb
    rw [dyadicGoodPart_on i hi]
    exact norm_dyadicMean_le_twice_level hf i
  · rw [dyadicGoodPart_off hb]
    exact (hx hb).trans (by linarith)

theorem dyadicGoodPart_L1 {f : ℝ → ℂ} (hf : Integrable f) (t : ℝ) :
    Integrable (dyadicGoodPart f t) ∧ (∫ x, ‖dyadicGoodPart f t x‖) ≤ ∫ x, ‖f x‖ := by
  let U := dyadicBadUnion f t
  let W (i : DyadicBadIndex f t) := dyadicInterval i.val.1 i.val.2
  let g := dyadicGoodPart f t
  have hW (i : DyadicBadIndex f t) : MeasurableSet (W i) := measurableSet_dyadicInterval _ _
  have hU : MeasurableSet U := MeasurableSet.iUnion hW
  have hdis := pairwise_disjoint_maximalDyadicBad f t
  have hi (i : DyadicBadIndex f t) : IntegrableOn g (W i) := by
    refine (integrableOn_const (C := dyadicMean f i.val.1 i.val.2)
      (by rw [show volume (W i) = _ from volume_dyadicInterval _ _]; exact ENNReal.ofReal_ne_top)).congr_fun
      (fun x hx => (dyadicGoodPart_on i hx).symm) (hW i)
  have he (i : DyadicBadIndex f t) :
      (∫ x in W i, ‖g x‖) ≤ ∫ x in W i, ‖f x‖ := by
    rw [setIntegral_congr_fun (hW i) (fun x hx => congrArg norm (dyadicGoodPart_on i hx)),
      setIntegral_const, measureReal_def, show volume (W i) = _ from volume_dyadicInterval _ _,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
    have h := mul_le_mul_of_nonneg_left (norm_dyadicMean_le f i.val.1 i.val.2)
      (show 0 ≤ (2 : ℝ) ^ i.val.1 by positivity)
    rwa [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at h
  have hF := hasSum_integral_iUnion (f := fun x => ‖f x‖) (μ := volume) hW hdis hf.norm.integrableOn
  have hgs : Summable (fun i => ∫ x in W i, ‖g x‖) :=
    hF.summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) he
  have hgU : IntegrableOn g U := integrableOn_iUnion_of_summable_integral_norm hi hgs
  have hgUc : IntegrableOn g Uᶜ := hf.integrableOn.congr_fun
    (fun x hx => (dyadicGoodPart_off hx).symm) hU.compl
  have hg : Integrable g := by
    rw [← integrableOn_univ, ← union_compl_self U]
    exact hgU.union hgUc
  have hGun : (∫ x in U, ‖g x‖) ≤ ∫ x in U, ‖f x‖ := by
    change (∫ x in ⋃ i, W i, ‖g x‖) ≤ ∫ x in ⋃ i, W i, ‖f x‖
    rw [integral_iUnion hW hdis hgU.norm, integral_iUnion hW hdis hf.norm.integrableOn]
    exact hgs.tsum_le_tsum he hF.summable
  have hgc : (∫ x in Uᶜ, ‖g x‖) = ∫ x in Uᶜ, ‖f x‖ :=
    setIntegral_congr_fun hU.compl (fun _ hx => congrArg norm (dyadicGoodPart_off hx))
  refine ⟨hg, ?_⟩
  change (∫ x, ‖g x‖) ≤ ∫ x, ‖f x‖
  have hsplitG : (∫ x, ‖g x‖) = (∫ x in U, ‖g x‖) + ∫ x in Uᶜ, ‖g x‖ := by
    rw [← setIntegral_univ]
    calc
      _ = ∫ x in U ∪ Uᶜ, ‖g x‖ := by rw [union_compl_self]
      _ = _ := setIntegral_union disjoint_compl_right hU.compl hgU.norm hgUc.norm
  have hsplitF : (∫ x, ‖f x‖) = (∫ x in U, ‖f x‖) + ∫ x in Uᶜ, ‖f x‖ := by
    rw [← setIntegral_univ]
    calc
      _ = ∫ x in U ∪ Uᶜ, ‖f x‖ := by rw [union_compl_self]
      _ = _ := setIntegral_union disjoint_compl_right hU.compl hf.norm.integrableOn hf.norm.integrableOn
  rw [hsplitG, hsplitF, hgc]
  exact add_le_add hGun le_rfl

theorem dyadicGoodPart_L2 {f : ℝ → ℂ} (hf : Integrable f) {t : ℝ} (ht : 0 < t) :
    Integrable (fun x => ‖dyadicGoodPart f t x‖ ^ 2) ∧
      (∫ x, ‖dyadicGoodPart f t x‖ ^ 2) ≤ (2 * t) * ∫ x, ‖f x‖ := by
  obtain ⟨hG, hI⟩ := dyadicGoodPart_L1 hf t
  have h := ae_norm_dyadicGoodPart_le hf ht
  have he : ∀ᵐ x ∂volume, ‖dyadicGoodPart f t x‖ ^ 2 ≤ (2 * t) * ‖dyadicGoodPart f t x‖ := by
    filter_upwards [h] with x hx
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  have hF : Integrable (fun x => (2 * t) * ‖dyadicGoodPart f t x‖) := hG.norm.const_mul _
  have hG₂ : Integrable (fun x => ‖dyadicGoodPart f t x‖ ^ 2) :=
    hF.mono' ((hG.aestronglyMeasurable.norm.pow 2)) (by
      filter_upwards [he] with x hx
      simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hx)
  refine ⟨hG₂, (integral_mono_ae hG₂ hF he).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hI (by positivity)

end ShowcaseProofs.D
