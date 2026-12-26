module

public import Lean_Code.ShowcaseProofs.D.CyclicBoundaryIndex

@[expose] public section

/-! Separating the diagonal from the periodized cyclic commutator. -/

noncomputable section

open Finset

namespace ShowcaseProofs.D

variable {N : ℕ} [NeZero N]

private theorem sum_nonpositive_periods (n : ℕ) (F : ℤ → ℝ) :
    ∑ t ∈ Icc (-(n : ℤ)) 0, F t = ∑ t ∈ range (n + 1), F (-(t : ℤ)) := by
  refine sum_bij (fun t _ => (-t).toNat) ?_ ?_ ?_ ?_
  · intro t ht
    have := mem_Icc.mp ht
    apply mem_range.mpr
    omega
  · intro t ht u hu he
    have := (mem_Icc.mp ht).2
    have := (mem_Icc.mp hu).2
    omega
  · intro t ht
    have := mem_range.mp ht
    exact ⟨-(t : ℤ), mem_Icc.mpr ⟨by omega, by omega⟩, by simp⟩
  · intro t ht
    have := (mem_Icc.mp ht).2
    rw [Int.toNat_of_nonneg (show 0 ≤ -t by omega), neg_neg]

private theorem halfline_eq_diagonal_add_boundary (θ : ℝ) (b : ℤ) (t : ℕ) (x : ZMod N)
    (ym : {ym : ZMod N × ℕ // cycleCopy ym.1 ym.2 ≤ cycleRep x}) :
    let n := cycleShiftIndex x ym
    let B := b - (t : ℤ) * (N : ℤ)
    halflineCoefficient θ (cycleDamping N) (cycleRep x) B n =
      (if cycleRep x ≤ B ∧ n = 0 then 1 else 0) +
        cyclicBoundaryEntry θ b ym.val.2 t x ym.val.1 := by
  dsimp only
  let B := b - (t : ℤ) * (N : ℤ)
  let n := cycleShiftIndex x ym
  let Y := cycleCopy ym.val.1 ym.val.2
  have hY : cycleRep x - (n : ℤ) = Y := by
    rw [cycleShiftIndex_cast]
    dsimp [Y]
    omega
  have hn : (cycleRep x - Y).toNat = n := rfl
  change halflineCoefficient θ (cycleDamping N) (cycleRep x) B n =
    (if cycleRep x ≤ B ∧ n = 0 then 1 else 0) +
      (if Y ≤ B ∧ B < cycleRep x then
        halflineCoefficient θ (cycleDamping N) (cycleRep x) B (cycleRep x - Y).toNat else 0)
  rw [hn]
  by_cases hx : cycleRep x ≤ B
  · simp [halflineCoefficient_left θ _ hx, hx, not_lt_of_ge hx]
  · rw [ite_eq_right (fun h => hx h.1), zero_add]
    by_cases hy : Y ≤ B
    · rw [ite_eq_left ⟨hy, lt_of_not_ge hx⟩]
    · rw [ite_eq_right (fun h => hy h.1)]
      exact halflineCoefficient_right θ _ (by rw [hY]; exact lt_of_not_ge hy)

/-- The coefficient of total shift n consists of the unshifted cutoff and
the sum of the two boundary kernels over the permitted copies. -/
theorem cyclic_coefficient_eq_boundary {a b : ℤ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ (N : ℤ)) (θ : ℝ) (x : ZMod N)
    (ym : {ym : ZMod N × ℕ // cycleCopy ym.1 ym.2 ≤ cycleRep x}) :
    let n := cycleShiftIndex x ym
    cycleDamping N ^ n * (∑ j ∈ range (n + 1),
      if x - (j : ZMod N) ∈ cycleWindow N a b then
        diffCoeff θ j * inverseDiffCoeff θ (n - j) else 0) =
      (if n = 0 then if x ∈ cycleWindow N a b then 1 else 0 else 0) +
        ∑ t ∈ range (ym.val.2 + 1),
          (cyclicBoundaryEntry θ b ym.val.2 t x ym.val.1 -
            cyclicBoundaryEntry θ a ym.val.2 t x ym.val.1) := by
  let n := cycleShiftIndex x ym
  have hx : (↑(cycleRep x - 1) : ZMod N) = x := by simp [cycleRep]
  have houter := cyclic_coefficient_periods ha hab hb
    (cycleRep_one_le x) (cycleRep_le x) θ (cycleDamping N) n
  rw [hx, sum_nonpositive_periods] at houter
  simp only [neg_mul, ← sub_eq_add_neg] at houter
  change _ = (if n = 0 then if x ∈ cycleWindow N a b then 1 else 0 else 0) + _
  rw [houter]
  have hsplit (t : ℕ) :
      halflineCoefficient θ (cycleDamping N) (cycleRep x) (b - (t : ℤ) * (N : ℤ)) n -
        halflineCoefficient θ (cycleDamping N) (cycleRep x) (a - (t : ℤ) * (N : ℤ)) n =
      ((if cycleRep x ≤ b - (t : ℤ) * (N : ℤ) ∧ n = 0 then 1 else 0) -
        (if cycleRep x ≤ a - (t : ℤ) * (N : ℤ) ∧ n = 0 then 1 else 0)) +
      (cyclicBoundaryEntry θ b ym.val.2 t x ym.val.1 -
        cyclicBoundaryEntry θ a ym.val.2 t x ym.val.1) := by
    rw [halfline_eq_diagonal_add_boundary θ b t x ym, halfline_eq_diagonal_add_boundary θ a t x ym]
    ring
  simp_rw [hsplit, sum_add_distrib]
  congr 1
  · by_cases hn : n = 0
    · have he : n + 1 = 1 := by omega
      rw [ite_eq_left hn, he, sum_range_one]
      simp only [hn, and_true, Nat.cast_zero, zero_mul, sub_zero]
      have hh := cycleWindow_indicator_periods ha hab hb (cycleRep_one_le x) (cycleRep_le x) 0 0 le_rfl
      simpa only [Nat.cast_zero, neg_zero, Icc_self, sum_singleton, zero_mul, add_zero,
        sub_zero, hx] using hh.symm
    · rw [ite_eq_right hn]
      simp [hn]
  · symm
    apply sum_subset (range_mono (Nat.succ_le_succ (cycleShiftIndex_copy_le ym)))
    intro t _ ht
    have ht' : ym.val.2 < t := by
      simp only [mem_range, not_lt] at ht
      omega
    rw [cyclicBoundaryEntry_eq_zero (ha.trans hab) hb ht',
      cyclicBoundaryEntry_eq_zero ha (hab.trans hb) ht', sub_zero]

end ShowcaseProofs.D
