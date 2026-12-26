module

public import Lean_Code.ShowcaseProofs.D.BandInterpolationWeights
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

/-! The integrable inverse-square tail used for off-interval cancellation. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace ShowcaseProofs.D

theorem lintegral_invSq_outside (c : ℝ) {r : ℝ} (hr : 0 < r) :
    (∫⁻ x in {x | r ≤ |x - c|}, ENNReal.ofReal (1 / |x - c| ^ (2 : ℕ))) =
      ENNReal.ofReal (2 / r) := by
  let h (u : ℝ) := (Ici r).indicator (fun u => ENNReal.ofReal (u ^ (-2 : ℝ))) u
  have hh : Measurable h :=
    (by fun_prop : Measurable (fun u : ℝ => ENNReal.ofReal (u ^ (-2 : ℝ)))).indicator measurableSet_Ici
  have hM : MeasurableSet {x : ℝ | r ≤ |x - c|} :=
    measurableSet_le measurable_const ((continuous_id.sub continuous_const).abs.measurable)
  have he (x : ℝ) :
      {x | r ≤ |x - c|}.indicator (fun x => ENNReal.ofReal (1 / |x - c| ^ (2 : ℕ))) x =
        h (x - c) + h (c - x) := by
    let v := x - c
    have hv : c - x = -v := by dsimp [v]; ring
    dsimp only [h]
    rw [hv]
    have hpow (u : ℝ) (hu : 0 ≤ u) : 1 / u ^ (2 : ℕ) = u ^ (-2 : ℝ) := by
      rw [Real.rpow_neg hu, Real.rpow_two, one_div]
    by_cases hw : 0 ≤ v
    · have hn : -v ∉ Ici r := fun h => by have hn' : r ≤ -v := h; linarith
      rw [show x - c = v from rfl, indicator_of_notMem hn, add_zero]
      by_cases ha : r ≤ v
      · rw [indicator_of_mem (show x ∈ {x | r ≤ |x - c|} by
          change r ≤ |v|; simpa only [abs_of_nonneg hw] using ha),
          indicator_of_mem (show v ∈ Ici r from ha), abs_of_nonneg hw, hpow v hw]
      · rw [indicator_of_notMem (show x ∉ {x | r ≤ |x - c|} by
          change ¬r ≤ |v|; simpa only [abs_of_nonneg hw] using ha),
          indicator_of_notMem (show v ∉ Ici r from ha)]
    · have hn : v ∉ Ici r := fun h => by have hn' : r ≤ v := h; linarith
      have hw' : 0 ≤ -v := by linarith
      rw [show x - c = v from rfl, indicator_of_notMem hn, zero_add]
      by_cases ha : r ≤ -v
      · rw [indicator_of_mem (show x ∈ {x | r ≤ |x - c|} by
          change r ≤ |v|; simpa only [abs_of_nonpos (by linarith : v ≤ 0)] using ha),
          indicator_of_mem (show -v ∈ Ici r from ha), abs_of_nonpos (by linarith : v ≤ 0), hpow (-v) hw']
      · rw [indicator_of_notMem (show x ∉ {x | r ≤ |x - c|} by
          change ¬r ≤ |v|; simpa only [abs_of_nonpos (by linarith : v ≤ 0)] using ha),
          indicator_of_notMem (show -v ∉ Ici r from ha)]
  have h₁ : MeasurePreserving (fun x : ℝ => x - c) volume volume :=
    measurePreserving_sub_right volume c
  have h₂ : MeasurePreserving (fun x : ℝ => c - x) volume volume := by
    convert (Measure.measurePreserving_neg (volume : Measure ℝ)).comp h₁ using 1
    funext x
    simp only [Function.comp_apply, neg_sub]
  have h₁m : Measurable (fun x : ℝ => h (x - c)) := hh.comp h₁.measurable
  have h₁e : (∫⁻ x, h (x - c)) = (∫⁻ x, h x) := h₁.lintegral_comp hh
  have h₂e : (∫⁻ x, h (c - x)) = (∫⁻ x, h x) := h₂.lintegral_comp hh
  rw [← lintegral_indicator hM, lintegral_congr he, lintegral_add_left h₁m, h₁e, h₂e]
  have hi : (∫⁻ u, h u) = ENNReal.ofReal r⁻¹ := by
    dsimp only [h]
    rw [lintegral_indicator measurableSet_Ici, lintegral_rpow_above (by norm_num : (-2 : ℝ) < -1) hr]
    congr 1
    rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
    norm_num
  rw [hi, ← ENNReal.ofReal_add (inv_nonneg.mpr hr.le) (inv_nonneg.mpr hr.le)]
  congr 1
  ring

end ShowcaseProofs.D
