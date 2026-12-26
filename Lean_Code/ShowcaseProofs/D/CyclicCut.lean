module

public import Lean_Code.ShowcaseProofs.D.CyclicOperator
public import Lean_Code.ShowcaseProofs.D.Hardy

@[expose] public section

/-! The scalar boundary kernel for the cutoff commutator (Showcase-D, eq:Kbeta). -/

noncomputable section

open Finset

namespace ShowcaseProofs.D

/-- If x is j+1 steps to the right and x' is h steps to the left,
the truncated product equals the negative of its complementary sum. -/
theorem partialDiffKernel_complement (θ : ℝ) (j h : ℕ) :
    ∑ i ∈ range (h + 1), inverseDiffCoeff θ i * diffCoeff θ (j + 1 + h - i) =
      -(∑ i ∈ range (j + 1), diffCoeff θ i * inverseDiffCoeff θ (j + 1 + h - i)) := by
  let n := j + 1 + h
  have hn : 0 < n := by dsimp [n]; omega
  have hsum := diffCoeff_inverse_convolution θ n hn
  rw [show n + 1 = (j + 1) + (h + 1) by dsimp [n]; omega, sum_range_add] at hsum
  have href :
      ∑ i ∈ range (h + 1), diffCoeff θ (j + 1 + i) * inverseDiffCoeff θ (n - (j + 1 + i)) =
      ∑ i ∈ range (h + 1), inverseDiffCoeff θ i * diffCoeff θ (n - i) := by
    rw [← sum_range_reflect (fun i => inverseDiffCoeff θ i * diffCoeff θ (n - i))]
    apply sum_congr rfl
    intro i hi
    have hi' : i ≤ h := Nat.le_of_lt_succ (mem_range.mp hi)
    have h₁ : n - (j + 1 + i) = h + 1 - 1 - i := by dsimp [n]; omega
    have h₂ : n - (h + 1 - 1 - i) = j + 1 + i := by dsimp [n]; omega
    rw [h₁, h₂, mul_comm]
  rw [href] at hsum
  change (∑ i ∈ range (h + 1), inverseDiffCoeff θ i * diffCoeff θ (n - i)) = _
  linarith

/-- The absolute value of a damped boundary entry is bounded by the Hardy kernel. -/
theorem dampedBoundary_le {θ ρ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1) (hρ : 0 ≤ ρ) (j h : ℕ) :
    |ρ ^ (j + 1 + h) *
        ∑ i ∈ range (h + 1), inverseDiffCoeff θ i * diffCoeff θ (j + 1 + h - i)| ≤
      ρ ^ (j + 1 + h) * hardyKernel θ j h := by
  obtain ⟨h₁, h₂⟩ := partialDiffKernel_bounds hθ hθ' j h
  rw [partialDiffKernel_complement, abs_mul, abs_of_nonneg (pow_nonneg hρ _), abs_neg,
    abs_of_pos h₁]
  exact mul_le_mul_of_nonneg_left h₂ (pow_nonneg hρ _)

/-- Coefficient after inserting a left half-line between the difference
and its inverse, at row x and total shift n. -/
def halflineCoefficient (θ ρ : ℝ) (x b : ℤ) (n : ℕ) : ℝ :=
  ρ ^ n * ∑ i ∈ range (n + 1),
    if x - (i : ℤ) ≤ b then diffCoeff θ i * inverseDiffCoeff θ (n - i) else 0

theorem halflineCoefficient_left (θ ρ : ℝ) {x b : ℤ} (hx : x ≤ b) (n : ℕ) :
    halflineCoefficient θ ρ x b n = if n = 0 then 1 else 0 := by
  unfold halflineCoefficient
  have hf : ∀ i : ℕ, x - (i : ℤ) ≤ b := by intro i; omega
  simp_rw [ite_eq_left (hf _)]
  by_cases hn : n = 0
  · simp [hn]
  · rw [diffCoeff_inverse_convolution θ n (Nat.pos_of_ne_zero hn), mul_zero, ite_eq_right hn]

theorem halflineCoefficient_right (θ ρ : ℝ) {x b : ℤ} {n : ℕ}
    (hx : b < x - (n : ℤ)) : halflineCoefficient θ ρ x b n = 0 := by
  unfold halflineCoefficient
  have he : ∑ i ∈ range (n + 1),
      (if x - (i : ℤ) ≤ b then diffCoeff θ i * inverseDiffCoeff θ (n - i) else 0) = 0 := by
    apply sum_eq_zero
    intro i hi
    apply ite_eq_right
    have hi' : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
    omega
  rw [he, mul_zero]

/-- In the boundary case the cutoff is the negative partial product from
lem:binomial. Keeping total shift explicit facilitates periodization. -/
theorem halflineCoefficient_cross (θ ρ : ℝ) {x b : ℤ} {n : ℕ}
    (hx : b < x) (hy : x - (n : ℤ) ≤ b) :
    halflineCoefficient θ ρ x b n = -ρ ^ n *
      ∑ i ∈ range (x - b).toNat, diffCoeff θ i * inverseDiffCoeff θ (n - i) := by
  let j := (x - b).toNat
  have hcast : (j : ℤ) = x - b := Int.toNat_of_nonneg (by omega)
  have hj : 0 < j := by omega
  have hjn : j ≤ n := by omega
  have hn : 0 < n := hj.trans_le hjn
  unfold halflineCoefficient
  have he :
      ∑ i ∈ range (n + 1), (if x - (i : ℤ) ≤ b then
        diffCoeff θ i * inverseDiffCoeff θ (n - i) else 0) =
      -(∑ i ∈ range j, diffCoeff θ i * inverseDiffCoeff θ (n - i)) := by
    have htotal := diffCoeff_inverse_convolution θ n hn
    rw [show n + 1 = j + (n + 1 - j) by omega, sum_range_add] at htotal ⊢
    have hfirst : ∑ i ∈ range j, (if x - (i : ℤ) ≤ b then
        diffCoeff θ i * inverseDiffCoeff θ (n - i) else 0) = 0 := by
      apply sum_eq_zero
      intro i hi
      apply ite_eq_right
      have hi' := mem_range.mp hi
      omega
    simp_rw [show ∀ i : ℕ, x - ((j + i : ℕ) : ℤ) ≤ b by intro i; omega, ite_true]
    rw [hfirst, zero_add]
    linarith
  rw [he]
  ring

theorem halflineCoefficient_cross_bound {θ ρ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1)
    (hρ : 0 ≤ ρ) {x b : ℤ} {n : ℕ} (hx : b < x) (hy : x - (n : ℤ) ≤ b) :
    |halflineCoefficient θ ρ x b n| ≤
      ρ ^ n * hardyKernel θ ((x - b).toNat - 1) (n - (x - b).toNat) := by
  rw [halflineCoefficient_cross θ ρ hx hy, abs_mul, abs_neg, abs_of_nonneg (pow_nonneg hρ n)]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hρ n)
  let j := (x - b).toNat
  have hcast : (j : ℤ) = x - b := Int.toNat_of_nonneg (by omega)
  have hj : 0 < j := by omega
  have hjn : j ≤ n := by omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  change |∑ i ∈ range j, diffCoeff θ i * inverseDiffCoeff θ (n - i)| ≤
    hardyKernel θ (j - 1) (n - j)
  rw [hk, Nat.succ_sub_one]
  have hn : k + 1 + (n - (k + 1)) = n := by omega
  obtain ⟨h₁, h₂⟩ := partialDiffKernel_bounds hθ hθ' k (n - (k + 1))
  rw [hn] at h₁ h₂
  rw [abs_of_pos h₁]
  exact h₂

/-- Only copies indexed by i ≤ i' ≤ 0 contribute to the cyclic boundary sum. -/
theorem boundary_wrap_indices {N x y b i i' : ℤ}
    (hN : 0 < N) (hx : x ≤ N) (hy : 1 ≤ y) (hb0 : 0 ≤ b) (hbN : b ≤ N)
    (hleft : y + i * N ≤ b + i' * N) (hright : b + i' * N < x) :
    i ≤ i' ∧ i' ≤ 0 := by
  constructor
  · by_contra! h
    have hm := mul_le_mul_of_nonneg_right (show 1 ≤ i - i' by omega) hN.le
    simp only [one_mul, sub_mul] at hm
    omega
  · by_contra! h
    have hm := mul_le_mul_of_nonneg_right (show 1 ≤ i' by omega) hN.le
    simp only [one_mul] at hm
    omega

/-- Across i wraparound periods, the damping is bounded by exp(1+i). -/
theorem boundary_wrap_damping (N : ℕ) [NeZero N] {x y i : ℤ}
    (hx : 1 ≤ x) (hy : y ≤ (N : ℤ)) :
    cycleDamping N ^ (x - y - i * (N : ℤ)).toNat ≤ Real.exp (1 + (i : ℝ)) := by
  have hN : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hz : x - y - i * (N : ℤ) ≤ ((x - y - i * (N : ℤ)).toNat : ℤ) := Int.self_le_toNat _
  have hzr : ((x - y - i * (N : ℤ) : ℤ) : ℝ) ≤
      ((x - y - i * (N : ℤ)).toNat : ℝ) := by exact_mod_cast hz
  have hx' : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hy' : (y : ℝ) ≤ (N : ℝ) := by exact_mod_cast hy
  push_cast at hzr
  rw [cycleDamping, ← Real.exp_nat_mul, Real.exp_le_exp]
  have hh : -(1 + (i : ℝ)) * (N : ℝ) ≤ ((x - y - i * (N : ℤ)).toNat : ℝ) := by
    nlinarith
  have hm := (le_div_iff₀ hN).mpr hh
  calc
    _ = -(((x - y - i * (N : ℤ)).toNat : ℝ) / (N : ℝ)) := by ring
    _ ≤ _ := by linarith

end ShowcaseProofs.D
