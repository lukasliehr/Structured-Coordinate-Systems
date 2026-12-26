module

public import Lean_Code.Update.SharpTestProduct

@[expose] public section

/-! A near-norming vector in the prescribed direction. The two remainders
are the energy of the first-site difference and the guard energies. -/
noncomputable section
open Finset Matrix
open scoped MatrixOrder Kronecker
namespace SCSUpdate.SharpModel.Config
open Form
variable {k n r Q : ℕ} [NeZero Q] (C : Config k n r Q)

lemma test_energy :
    C.V C.unitProbe ^ 2 = 1 +
      (2*(n:ℝ)/k)^2 * Dyadic.W C.m C.q C.b +
      (2*(n:ℝ)/(k:ℝ)^2)^2 * (2 * eval 1 C.row * eval C.Z C.row) := by
  rw [V_sq,unitProbe,scalar_eval,total,W,guard,core,probe]
  simp only [eval_add,eval_smul,pure_eval,eval_J,← sq,direction_unit]
  rw [C.row_P,C.row_M,C.row_D,C.row_U,eval_one C.direction,C.direction_unit]
  have hn := C.hn
  have hk := C.hk
  field_simp
  ring

lemma exists_test {ω : ℝ} (hw : 0 < ω)
    (hD : (2*(n:ℝ)/k)^2 * Dyadic.W C.m C.q C.b ≤ ω/4)
    (hZ : (2*(n:ℝ)/k)^2 * Dyadic.guards C.scales C.T (Scalar.mask Q n) C.b ≤ ω/4) :
    ∃ x, C.u x = 1 ∧ C.V x ≤ 1 + ω := by
  refine ⟨C.unitProbe,C.test_function,le_of_sq_le_sq ?_ (by positivity)⟩
  have hh : (2*(n:ℝ)/(k:ℝ)^2)^2 * (2 * eval 1 C.row * eval C.Z C.row) ≤ 2*(ω/4) := by
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left C.row_sq (by norm_num : (0:ℝ) ≤ 2))
      (eval_nonneg C.Z_nonneg C.row)) (sq_nonneg _)) ?_
    have hk := C.hk
    rw [C.row_Z]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hZ (by norm_num : (0:ℝ) ≤ 2))
    field_simp
  rw [C.test_energy]
  nlinarith

end SCSUpdate.SharpModel.Config
