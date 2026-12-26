module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Layercake

@[expose] public section

/-! The two real power integrals in the strong estimate of ft:bands. -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal

namespace ShowcaseProofs.D

theorem lintegral_rpow_below {r a : ℝ} (hr : -1 < r) (ha : 0 ≤ a) :
    (∫⁻ l in Ioo (0 : ℝ) a, ENNReal.ofReal (l ^ r)) =
      ENNReal.ofReal (a ^ (r + 1) / (r + 1)) := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hi := (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := a) hr).1
  have hn : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) a)] fun l : ℝ => l ^ r := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) a))]
      with l hl
    exact Real.rpow_nonneg hl.1.le _
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn, ← intervalIntegral.integral_of_le ha,
    integral_rpow (Or.inl hr), Real.zero_rpow (by linarith : r + 1 ≠ 0), sub_zero]

theorem lintegral_rpow_above {r a : ℝ} (hr : r < -1) (ha : 0 < a) :
    (∫⁻ l in Ici a, ENNReal.ofReal (l ^ r)) =
      ENNReal.ofReal (a ^ (r + 1) / (-(r + 1))) := by
  rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici]
  have hi := integrableOn_Ioi_rpow_of_lt hr ha
  have hn : 0 ≤ᵐ[volume.restrict (Ioi a)] fun l : ℝ => l ^ r := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi : MeasurableSet (Ioi a))]
      with l hl
    exact Real.rpow_nonneg (ha.trans hl).le _
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn, integral_Ioi_rpow_of_lt hr ha, div_neg, neg_div]

/-- The contribution from the input above the cutoff, after exchanging the
order of integration in the manuscript's strong estimate. -/
theorem lintegral_weight_above_cutoff {t a : ℝ} (ht : 1 < t) (ha : 0 ≤ a) :
    (∫⁻ l in Ioo (0 : ℝ) a, ENNReal.ofReal (l ^ (t - 2)) * ENNReal.ofReal a) =
      ENNReal.ofReal (a ^ t / (t - 1)) := by
  have hmeas : Measurable (fun l : ℝ => ENNReal.ofReal (l ^ (t - 2))) := by fun_prop
  rw [lintegral_mul_const _ hmeas,
    lintegral_rpow_below (by linarith : -1 < t - 2) ha,
    ← ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg ha _) (by linarith : 0 ≤ t - 2 + 1))]
  congr 1
  rw [div_mul_eq_mul_div]
  have he := Real.rpow_add_of_nonneg ha (show 0 ≤ t - 2 + 1 by linarith) zero_le_one
  rw [Real.rpow_one, show t - 2 + 1 + 1 = t by ring] at he
  rw [← he, show t - 2 + 1 = t - 1 by ring]

/-- The contribution from the input below the cutoff. The value at a zero
input vanishes before integration even though the scalar tail diverges there. -/
theorem lintegral_weight_below_cutoff {t a : ℝ} (ht₁ : 1 < t) (ht₂ : t < 2) (ha : 0 ≤ a) :
    (∫⁻ l in (Ioi (0 : ℝ) ∩ Ici a), ENNReal.ofReal (l ^ (t - 3)) * ENNReal.ofReal (a ^ 2)) =
      ENNReal.ofReal (a ^ t / (2 - t)) := by
  rcases ha.eq_or_lt with rfl | ha
  · simp [Real.zero_rpow (by linarith : t ≠ 0)]
  have hset : Ioi (0 : ℝ) ∩ Ici a = Ici a :=
    inter_eq_right.mpr (fun _ hx => ha.trans_le hx)
  have hmeas : Measurable (fun l : ℝ => ENNReal.ofReal (l ^ (t - 3))) := by fun_prop
  rw [hset, lintegral_mul_const _ hmeas,
    lintegral_rpow_above (by linarith : t - 3 < -1) ha,
    ← ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg ha.le _) (by linarith : 0 ≤ -(t - 3 + 1)))]
  congr 1
  rw [div_mul_eq_mul_div, ← Real.rpow_natCast, ← Real.rpow_add ha]
  congr 2 <;> ring

end ShowcaseProofs.D
