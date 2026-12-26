module

public import Lean_Code.Update.SharpModelProfile

@[expose] public section

/-!
# Energy of the pair and triple readings

The Gram matrix of the averaged readings is permutation-invariant on the
plateau. Its exceptional columns are orthonormal. Their cross terms are
determined by the vanishing of the profile. This gives a bound in terms of
the proportion of exceptional coordinates.
-/

noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace
namespace SCSUpdate.SharpModel
variable {I J E : Type*} [Fintype I] [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def energy (a : I → ℝ) : ℝ := ∑ i, (a i)^2

theorem energy_nonneg (a : I → ℝ) : 0 ≤ energy a :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem sum_sq_bound (a : I → ℝ) : (∑ i, a i)^2 ≤ Fintype.card I * energy a := by
  simpa [energy] using Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.univ : Finset I) (fun _ => (1 : ℝ)) a

variable [DecidableEq I] [DecidableEq J]

structure Plateau (I J E : Type*) [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  col : I → E
  ex : J → E
  β : J → ℝ
  beta : ∀ j, β j ∈ Set.Icc (0 : ℝ) 1
  d : ℝ
  gram : ∀ i i', ⟪col i, col i'⟫_ℝ = if i = i' then 1 else d
  cross : ∀ i i' j, ⟪col i, ex j⟫_ℝ = ⟪col i', ex j⟫_ℝ
  orth : ∀ j j', ⟪ex j, ex j'⟫_ℝ = if j = j' then 1 else 0
  vanish : ∑ i, col i + ∑ j, β j • ex j = 0

namespace Plateau
variable (P : Plateau I J E)

def good (x : I → ℝ) := ∑ i, x i • P.col i

def bad (y : J → ℝ) := ∑ j, y j • P.ex j

def read (x : I → ℝ) (y : J → ℝ) := P.good x + P.bad y

theorem good_inner (x : I → ℝ) (i : I) :
    ⟪P.good x, P.col i⟫_ℝ = (1 - P.d) * x i + P.d * ∑ j, x j := by
  rw [good, sum_inner, Finset.mul_sum]
  have h (j : I) : ⟪x j • P.col j, P.col i⟫_ℝ =
      (if j = i then (1 - P.d) * x i else 0) + P.d * x j := by
    rw [real_inner_smul_left, P.gram]
    by_cases hj : j = i
    · simp [hj]; ring
    · simp [hj, mul_comm]
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem good_sq (x : I → ℝ) : ‖P.good x‖ ^ 2 =
    (1 - P.d) * energy x + P.d * (∑ i, x i)^2 := by
  rw [← real_inner_self_eq_norm_sq]
  conv_lhs => rhs; rw [good]
  simp only [inner_sum, real_inner_smul_right, P.good_inner, mul_add, Finset.sum_add_distrib]
  rw [← Finset.sum_mul]
  congr 1
  · rw [energy, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · ring

theorem bad_inner (y : J → ℝ) (j : J) : ⟪P.bad y, P.ex j⟫_ℝ = y j := by
  simp [bad, sum_inner, real_inner_smul_left, P.orth]

theorem bad_sq (y : J → ℝ) : ‖P.bad y‖ ^ 2 = energy y := by
  rw [← real_inner_self_eq_norm_sq]
  conv_lhs => rhs; rw [bad]
  simp only [inner_sum, real_inner_smul_right, P.bad_inner, energy, sq]

theorem beta_energy : energy P.β ≤ Fintype.card J := by
  have hh (i : J) (_ : i ∈ Finset.univ) : (P.β i)^2 ≤ 1 := by
    obtain ⟨hl, hh⟩ := P.beta i
    nlinarith
  simpa [energy] using Finset.sum_le_card_nsmul _ _ 1 hh

theorem cross_eq (i : I) (j : J) : (Fintype.card I : ℝ) * ⟪P.col i, P.ex j⟫_ℝ = -P.β j := by
  have h := congrArg (fun z => ⟪z, P.ex j⟫_ℝ) P.vanish
  change ⟪∑ i, P.col i + P.bad P.β, P.ex j⟫_ℝ = ⟪(0 : E), P.ex j⟫_ℝ at h
  rw [inner_add_left, sum_inner, P.bad_inner, inner_zero_left] at h
  have h' (l : I) : ⟪P.col l, P.ex j⟫_ℝ = ⟪P.col i, P.ex j⟫_ℝ := P.cross l i j
  simp only [h', Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  exact eq_neg_of_add_eq_zero_left h

theorem d_eq : let m : ℝ := Fintype.card I
    m * (m - 1) * P.d = energy P.β - m := by
  have he : P.good (fun _ => 1) = -P.bad P.β := by
    simpa [good, bad] using eq_neg_of_add_eq_zero_left P.vanish
  have hu := P.good_sq (fun _ => 1)
  rw [he, norm_neg, P.bad_sq] at hu
  simp only [energy, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hu ⊢
  linarith

theorem d_bound (hI : 2 ≤ Fintype.card I) (hJ : Fintype.card J ≤ Fintype.card I) :
    |P.d| ≤ 2 / (Fintype.card I : ℝ) := by
  let m : ℝ := Fintype.card I
  have hm : 2 ≤ m := by unfold m; exact_mod_cast hI
  have hk : (Fintype.card J : ℝ) ≤ m := by unfold m; exact_mod_cast hJ
  have hn := energy_nonneg P.β
  have hp := P.beta_energy
  have hpos : 0 < m * (m - 1) := by nlinarith
  have hprod := P.d_eq
  change m * (m - 1) * P.d = energy P.β - m at hprod
  have h : m * (m - 1) * |P.d| ≤ m := by
    rw [← abs_of_pos hpos, ← abs_mul, hprod]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  apply (le_div_iff₀ (by linarith : 0 < m)).mpr
  apply le_of_mul_le_mul_left _ (by linarith : 0 < m - 1)
  linarith

theorem read_inner (x : I → ℝ) (y : J → ℝ) :
    Fintype.card I * ⟪P.good x, P.bad y⟫_ℝ = -(∑ i, x i) * ∑ j, y j * P.β j := by
  rw [good, bad, sum_inner, Finset.mul_sum, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [real_inner_smul_left, real_inner_smul_right]
  linear_combination x i * y j * P.cross_eq i j

theorem mixed_bound (x : I → ℝ) (y : J → ℝ) (hxy : ∑ i, x i + ∑ j, y j = 0) :
    (Fintype.card I : ℝ) * |⟪P.good x, P.bad y⟫_ℝ| ≤ Fintype.card J * energy y := by
  have hx : ∑ i, x i = -∑ j, y j := eq_neg_of_add_eq_zero_left hxy
  have h₁ : (∑ i, x i) ^ 2 ≤ Fintype.card J * energy y := by
    rw [hx, neg_sq]
    exact sum_sq_bound y
  have h₂ : (∑ j, y j * P.β j)^2 ≤ Fintype.card J * energy y := by
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    rw [mul_comm (Fintype.card J : ℝ)]
    exact mul_le_mul_of_nonneg_left P.beta_energy (energy_nonneg _)
  rw [← Nat.abs_cast (R := ℝ) (Fintype.card I), ← abs_mul, P.read_inner,
    abs_mul, abs_neg]
  nlinarith [sq_nonneg (|∑ i, x i| - |∑ j, y j * P.β j|),
    sq_abs (∑ i, x i), sq_abs (∑ j, y j * P.β j)]

theorem approximation (hI : 2 ≤ Fintype.card I) (hJ : Fintype.card J ≤ Fintype.card I)
    (x : I → ℝ) (y : J → ℝ) (hxy : ∑ i, x i + ∑ j, y j = 0) :
    |‖P.read x y‖ ^ 2 - (energy x + energy y)| ≤
      ((4 * Fintype.card J + 2) / (Fintype.card I : ℝ)) * (energy x + energy y) := by
  have ex := energy_nonneg x
  have ey := energy_nonneg y
  have hpos : 0 < (Fintype.card I : ℝ) := by exact_mod_cast (show 0 < Fintype.card I by omega)
  have he : ‖P.read x y‖ ^ 2 - (energy x + energy y) =
      P.d * ((∑ i, x i)^2 - energy x) + 2 * ⟪P.good x, P.bad y⟫_ℝ := by
    rw [read, norm_add_sq_real, P.good_sq, P.bad_sq]
    ring
  have hu : |(∑ i, x i)^2 - energy x| ≤ Fintype.card J * energy y + energy x := by
    rw [eq_neg_of_add_eq_zero_left hxy, neg_sq]
    exact (abs_sub _ _).trans (by
      rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg ex]
      exact add_le_add (sum_sq_bound y) le_rfl)
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hgood := mul_le_mul (P.d_bound hI hJ) hu (abs_nonneg _) (by positivity)
  have hmix := (le_div_iff₀' hpos).mpr (P.mixed_bound x y hxy)
  refine (add_le_add hgood (mul_le_mul_of_nonneg_left hmix (by norm_num : (0 : ℝ) ≤ 2))).trans ?_
  field_simp
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card J)) ex]

end Plateau
end SCSUpdate.SharpModel
