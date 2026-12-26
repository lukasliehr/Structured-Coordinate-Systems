module

public import Lean_Code.ShowcaseProofs.D.ConvolutionMask
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

/-! The first- and maximum-norm mask bounds in `Showcase-D.tex`, `lem:acxi(a)`. -/

open AddMonoidAlgebra
open scoped BigOperators

namespace ShowcaseProofs.D

/-- The sum of the absolute values of the coefficients of a finite convolution kernel. -/
def convolutionL1 (b : AddMonoidAlgebra ℝ ℤ) : ℝ := b.coeff.sum fun _ c => |c|

theorem uniformMask_coeff_nonneg (M : ℕ) (j : ℤ) : 0 ≤ (uniformMask M).coeff j := by
  rw [uniformMask_coeff]
  split
  · positivity
  · exact le_rfl

theorem uniformMask_coeff_le (M : ℕ) (j : ℤ) : (uniformMask M).coeff j ≤ (M : ℝ)⁻¹ := by
  rw [uniformMask_coeff]
  split
  · exact le_rfl
  · positivity

@[simp] theorem uniformMask_pow_mass {M : ℕ} (hM : 0 < M) (s : ℕ) :
    convolutionMass (uniformMask M ^ s) = 1 := by
  rw [map_pow, uniformMask_mass hM, one_pow]

theorem uniformMask_pow_coeff_nonneg (M s : ℕ) (j : ℤ) :
    0 ≤ (uniformMask M ^ s).coeff j := by
  induction s generalizing j with
  | zero => by_cases h : (0 : ℤ) = j <;> simp [one_def, h]
  | succ s ih =>
    rw [pow_succ, coeff_mul_apply_left]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (ih i) (uniformMask_coeff_nonneg M _)

theorem uniformMask_pow_L1 {M : ℕ} (hM : 0 < M) (s : ℕ) :
    convolutionL1 (uniformMask M ^ s) = 1 := by
  rw [convolutionL1, ← uniformMask_pow_mass hM s, convolutionMass_eq_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact abs_of_nonneg (uniformMask_pow_coeff_nonneg M s j)

theorem uniformMask_pow_abs_coeff_le {M s : ℕ} (hM : 0 < M) (hs : 0 < s) (j : ℤ) :
    |(uniformMask M ^ s).coeff j| ≤ (M : ℝ)⁻¹ := by
  rw [abs_of_nonneg (uniformMask_pow_coeff_nonneg M s j)]
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  rw [pow_succ, coeff_mul_apply_left]
  calc
    _ ≤ ∑ i ∈ (uniformMask M ^ s).coeff.support, (uniformMask M ^ s).coeff i * (M : ℝ)⁻¹ :=
      Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (uniformMask_coeff_le M _) (uniformMask_pow_coeff_nonneg M s i)
    _ = _ := by
      rw [← Finset.sum_mul]
      change ((uniformMask M ^ s).coeff.sum fun _ c => c) * (M : ℝ)⁻¹ = _
      rw [← convolutionMass_eq_sum, uniformMask_pow_mass hM, one_mul]

private theorem convolutionL1_eq_sum_of_support_subset (b : AddMonoidAlgebra ℝ ℤ)
    {S : Finset ℤ} (h : b.coeff.support ⊆ S) :
    convolutionL1 b = ∑ j ∈ S, |b.coeff j| :=
  Finsupp.sum_of_support_subset _ h _ (fun _ _ => abs_zero)

private theorem convolutionL1_add_le (b c : AddMonoidAlgebra ℝ ℤ) :
    convolutionL1 (b + c) ≤ convolutionL1 b + convolutionL1 c := by
  rw [convolutionL1_eq_sum_of_support_subset (b + c)
      (show (b + c).coeff.support ⊆ b.coeff.support ∪ c.coeff.support from Finsupp.support_add),
    convolutionL1_eq_sum_of_support_subset b Finset.subset_union_left,
    convolutionL1_eq_sum_of_support_subset c Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun _ _ => abs_add_le _ _)

private theorem convolutionL1_sum_le {ι : Type*} (S : Finset ι) (f : ι → AddMonoidAlgebra ℝ ℤ) :
    convolutionL1 (∑ i ∈ S, f i) ≤ ∑ i ∈ S, convolutionL1 (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [convolutionL1]
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (convolutionL1_add_le _ _).trans (add_le_add le_rfl ih)

private theorem convolutionL1_smul (r : ℝ) (b : AddMonoidAlgebra ℝ ℤ) :
    convolutionL1 (r • b) = |r| * convolutionL1 b := by
  change (r • b.coeff).sum (fun _ c => |c|) = _
  rw [Finsupp.sum_smul_index (fun _ => abs_zero)]
  simp only [abs_mul, convolutionL1, Finsupp.sum, Finset.mul_sum]

private theorem convolutionMask_eq_sum_powers (M s : ℕ) :
    convolutionMask M s = ∑ j ∈ Finset.range (s + 1),
      ((s.choose j : ℝ) * (-1) ^ j) • (uniformMask M ^ j) := by
  rw [convolutionMask, sub_eq_neg_add, add_pow]
  simp only [one_pow, mul_one]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℝ,
    ← neg_one_smul ℝ (uniformMask M), smul_pow, smul_smul]

private theorem residualMask_eq_neg_sum_powers (M s : ℕ) :
    residualMask M s = -(∑ j ∈ (Finset.range (s + 1)).erase 0,
      ((s.choose j : ℝ) * (-1) ^ j) • (uniformMask M ^ j)) := by
  rw [residualMask, convolutionMask_eq_sum_powers,
    ← Finset.sum_erase_add _ _ (show 0 ∈ Finset.range (s + 1) by simp)]
  simp

private theorem abs_signed_choose (s j : ℕ) : |(s.choose j : ℝ) * (-1) ^ j| = s.choose j := by
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one, abs_of_nonneg (by positivity)]

private theorem sum_choose_real (s : ℕ) :
    (∑ j ∈ Finset.range (s + 1), (s.choose j : ℝ)) = (2 : ℝ) ^ s := by
  exact_mod_cast Nat.sum_range_choose s

/-- The convolution mask has first norm at most `2^s`. -/
theorem convolutionMask_L1_le {M : ℕ} (hM : 0 < M) (s : ℕ) :
    convolutionL1 (convolutionMask M s) ≤ 2 ^ s := by
  rw [convolutionMask_eq_sum_powers]
  refine (convolutionL1_sum_le _ _).trans_eq ?_
  simp only [convolutionL1_smul, abs_signed_choose, uniformMask_pow_L1 hM, mul_one,
    sum_choose_real]

/-- The residual mask also has first norm at most `2^s`. -/
theorem residualMask_L1_le {M : ℕ} (hM : 0 < M) (s : ℕ) :
    convolutionL1 (residualMask M s) ≤ 2 ^ s := by
  rw [residualMask_eq_neg_sum_powers, ← neg_one_smul ℝ, convolutionL1_smul, abs_neg, abs_one,
    one_mul, ← sum_choose_real s]
  refine (convolutionL1_sum_le _ _).trans ?_
  simp only [convolutionL1_smul, abs_signed_choose, uniformMask_pow_L1 hM, mul_one]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => by positivity)

/-- The maximum norm estimate in coefficient form, valid at every integer index. -/
theorem residualMask_abs_coeff_le {M : ℕ} (hM : 0 < M) (s : ℕ) (k : ℤ) :
    |(residualMask M s).coeff k| ≤ (2 : ℝ) ^ s / M := by
  rw [residualMask_eq_neg_sum_powers, coeff_neg, Finsupp.neg_apply, abs_neg, coeff_sum,
    Finsupp.finsetSum_apply, div_eq_mul_inv, ← sum_choose_real s, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (fun j hj => ?_)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => by positivity))
  have hj₀ : 0 < j := Nat.pos_of_ne_zero (Finset.mem_erase.mp hj).1
  rw [coeff_smul_apply, smul_eq_mul, abs_mul, abs_signed_choose]
  exact mul_le_mul_of_nonneg_left (uniformMask_pow_abs_coeff_le hM hj₀ k) (by positivity)

end ShowcaseProofs.D
