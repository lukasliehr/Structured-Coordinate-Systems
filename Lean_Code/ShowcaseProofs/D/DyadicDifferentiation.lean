module

public import Lean_Code.ShowcaseProofs.D.DyadicSelection
public import Mathlib.MeasureTheory.Covering.DensityTheorem
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

/-! The input is bounded by the chosen level off the selected dyadic cells. -/

noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ENNReal

namespace ShowcaseProofs.D

def dyadicBadUnion (f : ℝ → ℂ) (t : ℝ) : Set ℝ :=
  ⋃ i : DyadicBadIndex f t, dyadicInterval i.val.1 i.val.2

theorem ae_norm_le_of_not_mem_dyadicBadUnion {f : ℝ → ℂ} (hf : Integrable f)
    {t : ℝ} (ht : 0 < t) : ∀ᵐ x ∂volume, x ∉ dyadicBadUnion f t → ‖f x‖ ≤ t := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average (μ := (volume : Measure ℝ))
    hf.norm.locallyIntegrable 1] with x hx hout
  let j (n : ℕ) : ℤ := -(n : ℤ)
  choose k hk using fun n : ℕ => exists_dyadicInterval_mem x (j n)
  let r (n : ℕ) : ℝ := (2 : ℝ) ^ j n / 2
  let c (n : ℕ) : ℝ := ((k n : ℝ) + 1 / 2) * (2 : ℝ) ^ j n
  have hI (n : ℕ) : closedBall (c n) (r n) =
      Icc ((k n : ℝ) * (2 : ℝ) ^ j n) (((k n : ℝ) + 1) * (2 : ℝ) ^ j n) := by
    rw [Real.closedBall_eq_Icc]
    congr 1 <;> dsimp [r, c] <;> ring
  have hlim : Tendsto r atTop (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, Eventually.of_forall fun n => by change 0 < (2 : ℝ) ^ j n / 2; positivity⟩
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      (by norm_num : (2 : ℝ)⁻¹ < 1)).div_const (2 : ℝ)
    simpa only [zero_div, r, j, zpow_neg, zpow_natCast, inv_pow] using h
  have hmem : ∀ᶠ n in atTop, x ∈ closedBall (c n) (1 * r n) := by
    apply Eventually.of_forall
    intro n
    rw [one_mul, hI]
    exact Ioc_subset_Icc_self (hk n)
  have hc := hx c r hlim hmem
  apply le_of_tendsto hc
  apply Eventually.of_forall
  intro n
  have hgood : ¬ dyadicBad f t (j n) (k n) := by
    intro hb
    obtain ⟨i, hi⟩ := exists_maximal_dyadicBad_of_mem hf ht hb (hk n)
    exact hout (mem_iUnion.mpr ⟨i, hi⟩)
  have he : closedBall (c n) (r n) =ᵐ[volume] dyadicInterval (j n) (k n) := by
    rw [hI]
    exact Ioc_ae_eq_Icc.symm
  rw [setAverage_congr he, setAverage_eq, measureReal_def, volume_dyadicInterval,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul, ← div_eq_inv_mul]
  apply (div_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ j n)).mpr
  exact le_of_not_gt hgood

end ShowcaseProofs.D
