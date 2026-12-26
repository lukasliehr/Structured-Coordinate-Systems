module

public import Lean_Code.Update.SharpModelBasics

@[expose] public section

/-! The direction of the central functional and the positive semidefinite
order for the coefficient norm. -/
noncomputable section
open Finset Matrix
open scoped MatrixOrder Kronecker
namespace SCSUpdate.SharpModel.Config
open Form
variable {k n r Q : ℕ} [NeZero Q] (C : Config k n r Q)

def u : (Col k n r → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ l, C.center x l * C.direction l
  map_add' x y := by simp only [center, Pi.add_apply,add_mul,sum_add_distrib]
  map_smul' t x := by simp only [center,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,
    mul_assoc,← mul_sum]

lemma u_apply (x : Col k n r → ℝ) : C.u x = ∑ l, C.center x l * C.direction l := rfl

lemma direction_unit : ∑ l, C.direction l ^ 2 = 1 := by
  have hh (l) : C.direction l ^ 2 = (r:ℝ)⁻¹ := by
    have hu : C.sign l ^ 2 = 1 := by rcases C.signs l with h|h <;> norm_num [h]
    rw [direction,mul_pow,hu,mul_one,inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hr := C.hr
  simp only [hh,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_inv_cancel₀ (by positivity)

lemma eval_J (x : Fin r → ℝ) : eval C.J x =
    (∑ l, x l ^ 2) - (∑ l, x l * C.direction l)^2 := by
  rw [J,eval_sub,eval_one]
  congr 1
  simp only [eval,Read.form,vecMulVec_apply,sq,sum_mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma J_nonneg : 0 ≤ C.J := by
  apply nonneg_of_eval
  · rw [IsHermitian]
    ext i j
    simp [J, Matrix.one_apply,vecMulVec_apply,mul_comm,eq_comm]
  · intro x
    rw [eval_J,sub_nonneg]
    simpa only [C.direction_unit,mul_one] using sum_mul_sq_le_sq_mul_sq univ x C.direction

lemma eval_J_residual (x : Fin r → ℝ) :
    eval C.J x = ∑ l, (x l - (∑ j, x j * C.direction j) * C.direction l)^2 := by
  let c := ∑ j, x j * C.direction j
  have hh (i : Fin r) : (x i - c*C.direction i)^2 =
      x i^2 - 2*c*(x i*C.direction i) + c^2*C.direction i^2 := by ring
  change _ = ∑ i, (x i - c * C.direction i)^2
  simp only [eval_J, hh, sum_add_distrib,sum_sub_distrib,← mul_sum,C.direction_unit]
  change _ - c^2 = _ - 2*c*c + c^2*1
  ring

lemma core_nonneg : 0 ≤ C.core :=
  add_nonneg (tensor_nonneg nonneg_one C.P_nonneg) (tensor_nonneg C.D_nonneg C.U_nonneg)

lemma last_nonneg : 0 ≤ (1 : Form (Fin r)) + C.H^2 • C.J :=
  add_nonneg nonneg_one (scale_nonneg (sq_nonneg _) C.J_nonneg)

lemma W_nonneg : 0 ≤ C.W :=
  add_nonneg (add_nonneg (tensor_nonneg C.core_nonneg nonneg_one)
    (scale_nonneg (sq_nonneg _) (tensor_nonneg (tensor_nonneg C.P_nonneg C.M_nonneg) nonneg_one)))
    (tensor_nonneg (tensor_nonneg C.M_nonneg C.M_nonneg) C.last_nonneg)

lemma guard_nonneg : 0 ≤ C.guard :=
  tensor_nonneg (add_nonneg (tensor_nonneg C.Z_nonneg nonneg_one)
    (tensor_nonneg nonneg_one C.Z_nonneg)) nonneg_one

lemma total_nonneg : 0 ≤ C.total := add_nonneg C.W_nonneg C.guard_nonneg

lemma V_nonneg (x : Col k n r → ℝ) : 0 ≤ C.V x := Real.sqrt_nonneg _

lemma V_sq (x : Col k n r → ℝ) : C.V x ^ 2 = eval C.total x :=
  Real.sq_sqrt (eval_nonneg C.total_nonneg x)

end SCSUpdate.SharpModel.Config
