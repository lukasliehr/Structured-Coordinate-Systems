module

public import Lean_Code.Update.SharpScalarAxisDefs

@[expose] public section

noncomputable section
namespace SCSUpdate.SharpModel
open SCSUpdate.Lattice
open SCSUpdate.SharpModel.Dyadic
open Scalar (Arr convolve)
open Finset Matrix
open scoped MatrixOrder Kronecker
variable {k n r Q : ℕ} [NeZero Q]

namespace Axis

theorem energy_sub_le {I : Type} [Fintype I] (x y z : I → ℝ) :
    energy (x-z) ≤ 2*(energy (x-y)+energy (y-z)) := by
  rw [energy,energy,energy,← sum_add_distrib,mul_sum]
  exact sum_le_sum fun i _ => by
    simp only [Pi.sub_apply]
    nlinarith [sq_nonneg (x i - 2 * y i + z i)]

theorem axes_comp (hQ : 2*n < Q) (x : Pair k n → ℝ) :
    energy (axes (inserted Q x)) = ∑ i, x i ^ 2 := by
  rw [axes_energy,← inserted_total hQ,total]
  exact sum_congr rfl fun i _ => by rw [split (inserted Q x i), inserted_zero hQ];simp

end Axis

namespace Config

theorem outside_nonneg (u : Arr Q) : 0 ≤ outside (k:=k) (n:=n) u := Form.gram_nonneg _

omit [NeZero Q] in
theorem atZero_nonneg (u : Arr Q) : 0 ≤ atZero (k:=k) (n:=n) u :=
  Matrix.nonneg_iff_posSemidef.mpr (by
    simpa [star_trivial,atZero] using Matrix.posSemidef_vecMulVec_self_star
      (zeroVec (k:=k) (n:=n) u))

theorem zeroError_nonneg (C : Config k n r Q) (u : Arr Q) : 0 ≤ C.zeroError u :=
  Matrix.nonneg_iff_posSemidef.mpr (by
    have h := Matrix.posSemidef_vecMulVec_self_star (zeroVec u - C.lambda)
    have he : star (zeroVec u - C.lambda) = zeroVec u - C.lambda := by ext; simp
    rw [he] at h
    exact h)

theorem outside_add (u : Arr Q) :
    outside (k:=k) (n:=n) u + atZero u = Form.gram (col u) := by
  ext i j
  simp only [outside,atZero,Form.gram,Matrix.add_apply,Matrix.of_apply,vecMulVec_apply]
  rw [← sum_erase_add _ _ (mem_univ 0), ← sum_erase_add _
    (fun z => col u i z * col u j z) (mem_univ 0),ite_eq_left rfl,zero_mul,add_zero]
  congr 1
  exact sum_congr rfl fun z hz => by rw [ite_eq_right (ne_of_mem_erase hz),ite_eq_right (ne_of_mem_erase hz)]

theorem gram_eval_synth (u : Arr Q) (x : Pair k n → ℝ) :
    Form.eval (Form.gram (col u)) x = Axis.energy (Axis.synth u (Axis.inserted Q x)) := by
  rw [Form.gram_eval,Axis.energy]
  exact sum_congr rfl fun z _ => by rw [Axis.synth_insert];rfl

theorem obs_full (u : Arr Q) (x : Col k n r → ℝ) :
    ∑ j, ∑ z, obs Q u x j z ^ 2 =
      Form.eval (((outside u + atZero u) ⊗ₖ (outside u + atZero u)) ⊗ₖ (1 : Form (Fin r))) x := by
  rw [outside_add, Form.tensor_one]
  refine sum_congr rfl fun l _ => ?_
  let f (i : Pair k n × Pair k n) (z : PairGrid k Q) := col u i.1 z.1 * col u i.2 z.2
  have he : Form.gram (col (k:=k) (n:=n) u) ⊗ₖ Form.gram (col (k:=k) (n:=n) u) =
      Form.gram f := by
    ext ⟨i,j⟩ ⟨v,w⟩
    simp only [Matrix.kronecker_apply,Form.gram,Matrix.of_apply,f,Fintype.sum_prod_type,
      Finset.sum_mul,Finset.mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [he,Form.gram_eval]
  exact sum_congr rfl fun z _ => by rw [Fintype.sum_prod_type];rfl

theorem obs_origin (u : Arr Q) (x : Col k n r → ℝ) :
    ∑ j, obs Q u x j 0 ^ 2 =
      Form.eval (((atZero u) ⊗ₖ (atZero u)) ⊗ₖ (1 : Form (Fin r))) x := by
  rw [Form.tensor_one]
  apply sum_congr rfl
  intro l _
  let f (i : Pair k n × Pair k n) (_ : Unit) := col u i.1 0 * col u i.2 0
  have he : atZero (k:=k) (n:=n) u ⊗ₖ atZero (k:=k) (n:=n) u = Form.gram f := by
    ext ⟨i,j⟩ ⟨v,w⟩
    simp [Form.gram, Matrix.of_apply, f, atZero,vecMulVec_apply,zeroVec]
    ring
  rw [he,Form.gram_eval,Fintype.sum_unique,Fintype.sum_prod_type]
  rfl

theorem obs_exterior (u : Arr Q) (x : Col k n r → ℝ) :
    ∑ j, ∑ z ∈ univ.erase 0, obs Q u x j z ^ 2 =
      Form.eval (((outside u ⊗ₖ outside u) + (outside u ⊗ₖ atZero u) + (atZero u ⊗ₖ outside u))
        ⊗ₖ (1 : Form (Fin r))) x := by
  apply add_right_cancel (b := ∑ j, obs Q u x j 0 ^ 2)
  rw [← sum_add_distrib,sum_congr rfl (fun j _ => sum_erase_add univ (fun z => obs Q u x j z ^ 2)
    (mem_univ 0)),obs_full,obs_origin,← Form.eval_add]
  rw [← Matrix.add_kronecker, Matrix.add_kronecker, Matrix.kronecker_add, Matrix.kronecker_add,
    ← add_assoc]

end Config
end SCSUpdate.SharpModel
