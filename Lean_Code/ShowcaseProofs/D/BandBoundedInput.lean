module

public import Lean_Code.ShowcaseProofs.D.BandLp

@[expose] public section

/-! Basic integrability of bounded functions used in the product estimates. -/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal

namespace ShowcaseProofs.D

theorem memLp_of_integrable_of_bounded {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u : X → ℂ} (hu : Integrable u μ) (hum : Measurable u)
    {M : ℝ} (hM : ∀ x, ‖u x‖ ≤ M) {p : ℝ} (hp : 1 < p) :
    MemLp u (ENNReal.ofReal p) μ := by
  have hp' : 0 < p - 1 := sub_pos.mpr hp
  have hp₀ : 0 < p := zero_lt_one.trans hp
  refine (integrable_norm_rpow_iff hu.aestronglyMeasurable
    (ENNReal.ofReal_ne_zero_iff.mpr hp₀) ENNReal.ofReal_ne_top).mp ?_
  rw [ENNReal.toReal_ofReal hp₀.le]
  refine (hu.norm.const_mul (M ^ (p - 1))).mono'
    (hum.norm.pow_const p).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
    show ‖u x‖ ^ p = ‖u x‖ ^ (p - 1) * ‖u x‖ by
      rw [← Real.rpow_add_one' (norm_nonneg _) (by linarith)]
      congr 1
      ring]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _) (hM x) hp'.le)
    (norm_nonneg _)

end ShowcaseProofs.D
