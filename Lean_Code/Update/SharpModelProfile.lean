module

public import Lean_Code.Update.SharpModelScales

@[expose] public section

/-!
# Separating a mean-zero part along an approximate constant profile

The reference vector u is the normalized constant. The cutoff b need only
be close to u in the Hilbert norm. We keep the mean and the complementary
mean-zero part as separate coordinates.
-/

noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace
namespace SCSUpdate.SharpModel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Profile (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (τ : ℝ) where
  u : E
  b : E
  unit : ‖u‖ = 1
  bound : ‖b‖ ≤ 1
  close : ‖b - u‖ ≤ τ
  small : τ ≤ 1 / 2

namespace Profile
variable {τ : ℝ} (P : Profile E τ)

include P in
theorem nonneg : 0 ≤ τ := (norm_nonneg _).trans P.close

def μ (x : E) : ℝ := ⟪P.u, x⟫_ℝ / ⟪P.u, P.b⟫_ℝ

def R (x : E) : E := x - P.μ x • P.b

theorem denom : 1 / 2 ≤ ⟪P.u, P.b⟫_ℝ := by
  have hh := abs_real_inner_le_norm P.u (P.b - P.u)
  rw [inner_sub_right, real_inner_self_eq_norm_sq, P.unit, one_pow, one_mul] at hh
  linarith [(abs_le.mp hh).1, P.close, P.small]

theorem denom_pos : 0 < ⟪P.u, P.b⟫_ℝ := lt_of_lt_of_le (by norm_num) P.denom

@[simp] theorem μ_b : P.μ P.b = 1 := div_self P.denom_pos.ne'

@[simp] theorem R_b : P.R P.b = 0 := by simp [R]

theorem reconstruct (x : E) : P.R x + P.μ x • P.b = x := sub_add_cancel _ _

theorem mean_zero (x : E) : ⟪P.u, P.R x⟫_ℝ = 0 := by
  rw [R, inner_sub_right, real_inner_smul_right, μ, div_mul_cancel₀ _ P.denom_pos.ne', sub_self]

theorem μ_bound (x : E) : |P.μ x| ≤ 2 * ‖x‖ := by
  rw [μ, abs_div, abs_of_pos P.denom_pos, div_le_iff₀ P.denom_pos]
  have hi := abs_real_inner_le_norm P.u x
  rw [P.unit, one_mul] at hi
  nlinarith [P.denom, norm_nonneg x]

theorem R_bound (x : E) : ‖P.R x‖ ≤ 3 * ‖x‖ := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs]
  linarith [P.μ_bound x, mul_le_of_le_one_right (abs_nonneg (P.μ x)) P.bound]

theorem residual_inner (x : E) : |⟪P.R x, P.b⟫_ℝ| ≤ 3 * ‖x‖ * τ := by
  have hh := abs_real_inner_le_norm (P.R x) (P.b - P.u)
  rw [inner_sub_right, real_inner_comm P.u, P.mean_zero, sub_zero] at hh
  exact hh.trans (mul_le_mul (P.R_bound x) P.close (norm_nonneg _) (by positivity))

theorem defect_b : |1 - ‖P.b‖ ^ 2| ≤ 2 * τ := by
  have hh := norm_sub_norm_le P.u P.b
  rw [P.unit, norm_sub_rev] at hh
  have hi : 0 ≤ 1 - ‖P.b‖ := sub_nonneg.mpr P.bound
  rw [abs_of_nonneg (by nlinarith [P.bound, norm_nonneg P.b] : 0 ≤ 1 - ‖P.b‖ ^ 2)]
  nlinarith [P.close, sq_nonneg (1 - ‖P.b‖)]

theorem energy (x : E) :
    |‖P.R x‖ ^ 2 + |P.μ x| ^ 2 - ‖x‖ ^ 2| ≤ 20 * τ * ‖x‖ ^ 2 := by
  have hx : ‖x‖ ^ 2 = ‖P.R x‖ ^ 2 + 2 * (P.μ x * ⟪P.R x, P.b⟫_ℝ) +
      |P.μ x| ^ 2 * ‖P.b‖ ^ 2 := by
    conv_lhs => rw [← P.reconstruct x]
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs]
  have he : ‖P.R x‖ ^ 2 + |P.μ x| ^ 2 - ‖x‖ ^ 2 =
      |P.μ x| ^ 2 * (1 - ‖P.b‖ ^ 2) - 2 * (P.μ x * ⟪P.R x, P.b⟫_ℝ) := by
    rw [hx]
    ring
  rw [he]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have he' := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (P.μ_bound x) 2) P.defect_b
    (abs_nonneg _) (sq_nonneg _)
  have he'' := mul_le_mul (P.μ_bound x) (P.residual_inner x) (abs_nonneg _) (by positivity)
  linarith

end Profile
end SCSUpdate.SharpModel
