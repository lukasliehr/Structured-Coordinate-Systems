module

public import Mathlib

@[expose] public section

/-! The two geometric sums in the signed-band kernel estimates of ft:bands. -/

noncomputable section
open Finset Set

namespace ShowcaseProofs.D

private theorem sum_half_pow_image_le (J : Finset ℤ) (i : ℤ → ℕ)
    (hi : Set.InjOn i (↑J : Set ℤ)) :
    ∑ j ∈ J, (2 : ℝ)⁻¹ ^ (i j) ≤ 2 := by
  classical
  rw [← sum_image (f := fun j : ℕ => (2 : ℝ)⁻¹ ^ j) hi]
  have hs := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)
  refine (hs.summable.sum_le_tsum (J.image i) (fun _ _ => by positivity)).trans_eq ?_
  rw [hs.tsum_eq]
  norm_num

/-- A finite sum of the dimensionless dyadic weights is bounded uniformly,
for both the kernel and its first derivative. -/
theorem dyadic_decay_sum_le (J : Finset ℤ) {y : ℝ} (hy : 0 < y) {r : ℕ}
    (hr₁ : 1 ≤ r) (hr₂ : r ≤ 2) :
    ∑ j ∈ J, (((2 : ℝ) ^ j * y) ^ r / (1 + (2 : ℝ) ^ j * y) ^ (3 : ℕ)) ≤ 4 := by
  classical
  let S : Set ℤ := {j | (2 : ℝ) ^ j * y ≤ 1}
  obtain ⟨N₁, h₁⟩ := pow_unbounded_of_one_lt y (by norm_num : (1 : ℝ) < 2)
  have hS : S.Nonempty := by
    refine ⟨-(N₁ : ℤ), ?_⟩
    change (2 : ℝ) ^ (-(N₁ : ℤ)) * y ≤ 1
    rw [zpow_neg, zpow_natCast]
    exact (inv_mul_le_iff₀ (by positivity)).mpr (by simpa using h₁.le)
  obtain ⟨N₂, h₂⟩ := pow_unbounded_of_one_lt y⁻¹ (by norm_num : (1 : ℝ) < 2)
  have hSbd : BddAbove S := by
    refine ⟨N₂, fun j hj => ?_⟩
    by_contra! h
    have hl := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h.le
    rw [zpow_natCast] at hl
    have hh := (inv_lt_iff_one_lt_mul₀ hy).mp (h₂.trans_le hl)
    exact (not_lt_of_ge (show (2 : ℝ)^j * y ≤ 1 from hj)) (by simpa [mul_comm] using hh)
  let d := sSup S
  have hd : (2 : ℝ) ^ d * y ≤ 1 := Int.csSup_mem hS hSbd
  have hd' : 1 < (2 : ℝ) ^ (d + 1) * y := by
    by_contra! h
    have hh := le_csSup hSbd (show d + 1 ∈ S from h)
    omega
  let lo := J.filter (· ≤ d)
  let hi := J.filter (d < ·)
  let w (j : ℤ) := (2 : ℝ) ^ j * y
  let Q (j : ℤ) := w j ^ r / (1 + w j) ^ (3 : ℕ)
  have hw (j : ℤ) : 0 < w j := by dsimp [w]; positivity
  have hlo : ∑ j ∈ lo, Q j ≤ 2 := by
    refine (sum_le_sum fun j hj => ?_).trans (sum_half_pow_image_le lo (fun j => (d - j).toNat) ?_)
    · have hj' := (mem_filter.mp hj).2
      have hwj : w j ≤ (2 : ℝ) ^ (j - d) := by
        have h := mul_le_mul_of_nonneg_left hd (show 0 ≤ (2 : ℝ) ^ (j - d) by positivity)
        rw [← mul_assoc, ← zpow_add₀ (by norm_num), sub_add_cancel, mul_one] at h
        exact h
      have hw₁ : w j ≤ 1 :=
        (mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hj') hy.le).trans hd
      have hpow : w j ^ r ≤ w j := by
        simpa only [pow_one] using pow_le_pow_of_le_one (hw j).le hw₁ hr₁
      have he : (2 : ℝ) ^ (j - d) = (2 : ℝ)⁻¹ ^ ((d - j).toNat) := by
        rw [show j - d = -(((d - j).toNat : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, inv_pow]
      exact (div_le_self (by positivity : 0 ≤ w j ^ r)
        (one_le_pow₀ (by linarith [(hw j).le]))).trans (hpow.trans (hwj.trans_eq he))
    · intro j hj l hl he
      have hj' := (mem_filter.mp hj).2
      have hl' := (mem_filter.mp hl).2
      change (d - j).toNat = (d - l).toNat at he
      omega
  have hhi : ∑ j ∈ hi, Q j ≤ 2 := by
    refine (sum_le_sum fun j hj => ?_).trans (sum_half_pow_image_le hi (fun j => (j - (d + 1)).toNat) ?_)
    · have hj' := (mem_filter.mp hj).2
      have hdj : d + 1 ≤ j := by omega
      have hw₁ : 1 ≤ w j := hd'.le.trans
        (mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hdj) hy.le)
      have hwj : (2 : ℝ) ^ (j - (d + 1)) ≤ w j := by
        have h := mul_le_mul_of_nonneg_left hd'.le
          (show 0 ≤ (2 : ℝ) ^ (j - (d + 1)) by positivity)
        rw [← mul_assoc, ← zpow_add₀ (by norm_num), sub_add_cancel, mul_one] at h
        exact h
      calc
        _ ≤ w j ^ 2 / w j ^ 3 := div_le_div₀ (by positivity)
          (pow_le_pow_right₀ hw₁ hr₂) (by positivity)
          (pow_le_pow_left₀ (hw j).le (by linarith) 3)
        _ = (w j)⁻¹ := by field_simp [(hw j).ne']
        _ ≤ ((2 : ℝ) ^ (j - (d + 1)))⁻¹ :=
          inv_anti₀ (by positivity) hwj
        _ = _ := by
          rw [show j - (d + 1) = (((j - (d + 1)).toNat : ℕ) : ℤ) by omega,
            zpow_natCast, inv_pow, Int.toNat_natCast]
    · intro j hj l hl he
      have hj' := (mem_filter.mp hj).2
      have hl' := (mem_filter.mp hl).2
      change (j - (d + 1)).toNat = (l - (d + 1)).toNat at he
      omega
  have hsum := sum_filter_add_sum_filter_not (s := J) (p := fun j => j ≤ d) (f := Q)
  simp only [not_le] at hsum
  change ∑ j ∈ lo, Q j + ∑ j ∈ hi, Q j = _ at hsum
  rw [← hsum]
  linarith

end ShowcaseProofs.D
