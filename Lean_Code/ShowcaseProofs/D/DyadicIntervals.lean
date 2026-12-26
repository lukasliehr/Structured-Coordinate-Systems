module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Basic

@[expose] public section

/-! Geometry of the half-open dyadic intervals used in `Showcase-D.tex`, `ft:bands`. -/

namespace ShowcaseProofs.D

/-- The integer-indexed, left-open dyadic interval at scale `2^j`. -/
def dyadicInterval (j k : ℤ) : Set ℝ :=
  Set.Ioc ((k : ℝ) * (2 : ℝ) ^ j) (((k : ℝ) + 1) * (2 : ℝ) ^ j)

/-- The index at level `J` of the ancestor of cell `k` at level `j ≤ J`. -/
def dyadicAncestorIndex (j J k : ℤ) : ℤ := k / ((2 : ℤ) ^ (J - j).toNat)

private theorem dyadicInterval_disjoint_of_lt (j : ℤ) {k l : ℤ} (hkl : k < l) :
    Disjoint (dyadicInterval j k) (dyadicInterval j l) := by
  refine Set.disjoint_left.mpr fun x hx hy => ?_
  have hcast : (k : ℝ) + 1 ≤ (l : ℝ) := by exact_mod_cast (show k + 1 ≤ l by omega)
  have hend := mul_le_mul_of_nonneg_right hcast (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) j)
  exact (not_lt_of_ge (hx.2.trans hend)) hy.1

theorem dyadicInterval_disjoint_same_level (j : ℤ) {k l : ℤ} (hkl : k ≠ l) :
    Disjoint (dyadicInterval j k) (dyadicInterval j l) := by
  rcases lt_or_gt_of_ne hkl with h | h
  · exact dyadicInterval_disjoint_of_lt j h
  · exact (dyadicInterval_disjoint_of_lt j h).symm

theorem dyadicInterval_subset_ancestor {j J : ℤ} (hlevel : j ≤ J) (k : ℤ) :
    dyadicInterval j k ⊆ dyadicInterval J (dyadicAncestorIndex j J k) := by
  let n := (J - j).toNat
  let d : ℤ := 2 ^ n
  let q := k / d
  have hn : (n : ℤ) = J - j := Int.toNat_of_nonneg (by omega)
  have hscale : (2 : ℝ) ^ J = (d : ℝ) * (2 : ℝ) ^ j := by
    have hJ : J = (n : ℤ) + j := by omega
    rw [hJ, zpow_add₀ two_ne_zero, zpow_natCast]
    simp [d]
  have hd : 0 < d := pow_pos (by decide : (0 : ℤ) < 2) n
  have hleftZ : q * d ≤ k := Int.ediv_mul_le k hd.ne'
  have hrightZ : k + 1 ≤ (q + 1) * d := by
    have he : k % d + q * d = k := Int.emod_add_ediv_mul k d
    have hrem := Int.emod_lt_of_pos k hd
    rw [add_mul, one_mul]
    omega
  have hleft : (q : ℝ) * (d : ℝ) ≤ k := by exact_mod_cast hleftZ
  have hright : (k : ℝ) + 1 ≤ ((q : ℝ) + 1) * (d : ℝ) := by exact_mod_cast hrightZ
  have hpos : 0 ≤ (2 : ℝ) ^ j := zpow_nonneg (by norm_num) _
  intro x hx
  change x ∈ dyadicInterval J q
  change (q : ℝ) * (2 : ℝ) ^ J < x ∧ x ≤ ((q : ℝ) + 1) * (2 : ℝ) ^ J
  rw [hscale, ← mul_assoc, ← mul_assoc]
  exact ⟨(mul_le_mul_of_nonneg_right hleft hpos).trans_lt hx.1,
    hx.2.trans (mul_le_mul_of_nonneg_right hright hpos)⟩

/-- The parent at the next level is the cell of Euclidean index `k / 2`. -/
theorem dyadicInterval_subset_parent (j k : ℤ) :
    dyadicInterval j k ⊆ dyadicInterval (j + 1) (k / 2) := by
  have hj : j ≤ j + 1 := by omega
  have hdiff : j + 1 - j = 1 := by omega
  simpa [dyadicAncestorIndex, hdiff] using dyadicInterval_subset_ancestor hj k

theorem dyadicInterval_disjoint_coarser {j J k l : ℤ} (hlevel : j ≤ J)
    (hl : dyadicAncestorIndex j J k ≠ l) :
    Disjoint (dyadicInterval j k) (dyadicInterval J l) :=
  (dyadicInterval_disjoint_same_level J hl).mono_left (dyadicInterval_subset_ancestor hlevel k)

/-- A finer cell is contained in its ancestor and is disjoint from all other coarser cells. -/
theorem dyadicInterval_subset_or_disjoint_of_level_le {j J : ℤ} (hlevel : j ≤ J) (k l : ℤ) :
    dyadicInterval j k ⊆ dyadicInterval J l ∨ Disjoint (dyadicInterval j k) (dyadicInterval J l) := by
  by_cases h : dyadicAncestorIndex j J k = l
  · exact Or.inl (h ▸ dyadicInterval_subset_ancestor hlevel k)
  · exact Or.inr (dyadicInterval_disjoint_coarser hlevel h)

end ShowcaseProofs.D
