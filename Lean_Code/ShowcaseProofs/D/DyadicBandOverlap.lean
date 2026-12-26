module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section

/-! Uniform overlap of the dyadic bands in `Showcase-D.tex`, `ft:bands`. -/

namespace ShowcaseProofs.D

open scoped Int

/-- In logarithmic coordinates all active band indices lie in an interval of
length `(log b - log a) / log 2`, independently of the frequency. -/
theorem card_dyadic_band_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (ξ : ℝ) (J : Finset ℤ)
    (hJ : ∀ j ∈ J, a ≤ |(2 : ℝ) ^ (-j) * ξ| ∧ |(2 : ℝ) ^ (-j) * ξ| ≤ b) :
    J.card ≤ ⌊(Real.log b - Real.log a) / Real.log 2⌋₊ + 1 := by
  by_cases hne : J.Nonempty
  · let j₀ := J.min' hne
    let width := (Real.log b - Real.log a) / Real.log 2
    have hj₀ : j₀ ∈ J := J.min'_mem hne
    have hξ : ξ ≠ 0 := by
      intro hzero
      have h := (hJ _ hj₀).1
      simp [hzero] at h
      exact (not_le_of_gt ha) h
    have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hwidth : 0 ≤ width := div_nonneg (sub_nonneg.mpr (Real.log_le_log ha hab)) htwo.le
    have hlog (j : ℤ) :
        Real.log |(2 : ℝ) ^ (-j) * ξ| = -(j : ℝ) * Real.log 2 + Real.log |ξ| := by
      have hp : 0 < (2 : ℝ) ^ (-j) := zpow_pos (by norm_num) _
      rw [abs_mul, abs_of_pos hp, Real.log_mul hp.ne' (abs_ne_zero.mpr hξ),
        Real.log_zpow, Int.cast_neg]
    have hwithin : J ⊆ Finset.Icc j₀ (j₀ + (⌊width⌋₊ : ℤ)) := by
      intro j hj
      have hlo : j₀ ≤ j := J.min'_le j hj
      have hjle := Real.log_le_log ha (hJ j hj).1
      have hj₀le := Real.log_le_log (ha.trans_le (hJ j₀ hj₀).1) (hJ j₀ hj₀).2
      rw [hlog] at hjle hj₀le
      have hgap : ((j - j₀ : ℤ) : ℝ) ≤ width := by
        rw [Int.cast_sub]
        apply (le_div_iff₀ htwo).mpr
        linarith only [hjle, hj₀le]
      have hfloor := Int.le_floor.mpr hgap
      rw [← Int.natCast_floor_eq_floor hwidth] at hfloor
      exact Finset.mem_Icc.mpr ⟨hlo, by omega⟩
    calc
      J.card ≤ (Finset.Icc j₀ (j₀ + (⌊width⌋₊ : ℤ))).card := Finset.card_le_card hwithin
      _ = ⌊width⌋₊ + 1 := by
        rw [Int.card_Icc]
        omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp hne]

/-- The overlap bound applies to the active indices in an arbitrary finite set. -/
theorem card_filter_dyadic_band_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (ξ : ℝ) (J : Finset ℤ) :
    (J.filter (fun j => a ≤ |(2 : ℝ) ^ (-j) * ξ| ∧ |(2 : ℝ) ^ (-j) * ξ| ≤ b)).card ≤
      ⌊(Real.log b - Real.log a) / Real.log 2⌋₊ + 1 :=
  card_dyadic_band_le ha hab ξ _ (fun _ hj => (Finset.mem_filter.mp hj).2)

end ShowcaseProofs.D
