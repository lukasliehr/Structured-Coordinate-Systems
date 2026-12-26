module

public import Lean_Code.Update.SharpGramSum

@[expose] public section

/-!
# Real quadratic forms for the Hilbert channels

Use the positive semidefinite order on matrices. In this order one-variable
comparisons can be applied on either factor of a product, including matrix
weights in the passive coordinate.
-/

noncomputable section
set_option autoImplicit false
open Finset Matrix
open scoped MatrixOrder Kronecker
namespace SCSUpdate.SharpModel

abbrev Form (I : Type) := Matrix I I ℝ

namespace Form
open SCSUpdate.Lattice
variable {I J O : Type} [Fintype I] [Fintype J] [Fintype O]

def eval (A : Form I) (x : I → ℝ) : ℝ := Read.form A x

theorem eval_eq (A : Form I) (x : I → ℝ) : eval A x = star x ⬝ᵥ A *ᵥ x := by
  simp only [eval, Read.form, dotProduct, mulVec, Pi.star_apply, star_trivial, mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

@[simp] theorem eval_zero (x : I → ℝ) : eval 0 x = 0 := by simp [eval, Read.form]

@[simp] theorem eval_add (A B : Form I) (x : I → ℝ) :
    eval (A+B) x = eval A x + eval B x := by simp only [eval_eq, add_mulVec, dotProduct_add]

@[simp] theorem eval_sub (A B : Form I) (x : I → ℝ) :
    eval (A-B) x = eval A x - eval B x := by simp only [eval_eq, sub_mulVec, dotProduct_sub]

@[simp] theorem eval_smul (t : ℝ) (A : Form I) (x : I → ℝ) :
    eval (t • A) x = t * eval A x := by
  simp only [eval_eq, smul_mulVec, dotProduct_smul, smul_eq_mul]

@[simp] theorem eval_one [DecidableEq I] (x : I → ℝ) :
    eval 1 x = ∑ i, (x i)^2 := by simp [eval_eq, dotProduct, sq]


theorem eval_mono {A B : Form I} (h : A ≤ B) (x : I → ℝ) : eval A x ≤ eval B x := by
  have he : 0 ≤ eval (B-A) x := by
    rw [eval_eq]
    exact (Matrix.le_iff.mp h).dotProduct_mulVec_nonneg x
  rwa [eval_sub, sub_nonneg] at he

theorem eval_nonneg {A : Form I} (h : 0 ≤ A) (x : I → ℝ) : 0 ≤ eval A x := by
  simpa only [eval_zero] using eval_mono h x

theorem le_of_eval {A B : Form I} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (h : ∀ x, eval A x ≤ eval B x) : A ≤ B := by
  rw [Matrix.le_iff]
  apply PosSemidef.of_dotProduct_mulVec_nonneg (hB.sub hA)
  exact fun x => by rw [← eval_eq, eval_sub]; exact sub_nonneg.mpr (h x)

theorem nonneg_of_eval {A : Form I} (hA : A.IsHermitian)
    (h : ∀ x, 0 ≤ eval A x) : 0 ≤ A := by
  apply Matrix.nonneg_iff_posSemidef.mpr
  exact PosSemidef.of_dotProduct_mulVec_nonneg hA (fun x => (eval_eq A x) ▸ h x)

omit [Fintype I] in
theorem nonneg_one [DecidableEq I] : (0 : Form I) ≤ 1 :=
  Matrix.nonneg_iff_posSemidef.mpr PosSemidef.one

omit [Fintype I] in
theorem scale_nonneg {A : Form I} {c : ℝ} (hc : 0 ≤ c) (hA : 0 ≤ A) :
    0 ≤ c • A :=
  Matrix.nonneg_iff_posSemidef.mpr ((Matrix.nonneg_iff_posSemidef.mp hA).smul hc)

omit [Fintype I] in
theorem scale_mono {A B : Form I} {c : ℝ} (hc : 0 ≤ c) (h : A ≤ B) :
    c • A ≤ c • B := by
  rw [Matrix.le_iff, ← smul_sub]
  exact (Matrix.le_iff.mp h).smul hc

omit [Fintype I] in
theorem scalar_mono {A : Form I} {a b : ℝ} (h : a ≤ b) (hA : 0 ≤ A) :
    a • A ≤ b • A := by
  rw [Matrix.le_iff, ← sub_smul]
  exact (Matrix.nonneg_iff_posSemidef.mp hA).smul (sub_nonneg.mpr h)

theorem tensor_nonneg {A : Form I} {B : Form J} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    0 ≤ A ⊗ₖ B :=
  Matrix.nonneg_iff_posSemidef.mpr ((Matrix.nonneg_iff_posSemidef.mp hA).kronecker
    (Matrix.nonneg_iff_posSemidef.mp hB))


theorem tensor_mono_left {A A' : Form I} {B : Form J} (h : A ≤ A') (hB : 0 ≤ B) :
    A ⊗ₖ B ≤ A' ⊗ₖ B := by
  apply sub_nonneg.mp
  rw [show A' ⊗ₖ B - A ⊗ₖ B = (A'-A) ⊗ₖ B by
    ext ⟨i,j⟩ ⟨k,l⟩; simp [sub_mul]]
  exact tensor_nonneg (sub_nonneg.mpr h) hB

theorem tensor_mono_right {A : Form I} {B B' : Form J} (hA : 0 ≤ A) (h : B ≤ B') :
    A ⊗ₖ B ≤ A ⊗ₖ B' := by
  apply sub_nonneg.mp
  rw [show A ⊗ₖ B' - A ⊗ₖ B = A ⊗ₖ (B'-B) by
    ext ⟨i,j⟩ ⟨k,l⟩; simp [mul_sub]]
  exact tensor_nonneg hA (sub_nonneg.mpr h)

theorem tensor_mono {A A' : Form I} {B B' : Form J} (h : A ≤ A') (g : B ≤ B')
    (hA : 0 ≤ A) (hB : 0 ≤ B) : A ⊗ₖ B ≤ A' ⊗ₖ B' :=
  (tensor_mono_left h hB).trans (tensor_mono_right (hA.trans h) g)

/-- Gram matrix of columns of a real array. -/
def gram (a : I → O → ℝ) : Form I :=
  Matrix.of fun i j => ∑ z, a i z * a j z

theorem gram_eval (a : I → O → ℝ) (x : I → ℝ) :
    eval (gram a) x = ∑ z, (∑ i, x i * a i z)^2 := by
  change Read.form (fun i j => ∑ z, a i z * a j z) x = _
  rw [Read.form_swap x (fun i j z => a i z * a j z)]
  apply sum_congr rfl
  intro z _
  rw [sq, sum_mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem gram_nonneg (a : I → O → ℝ) : 0 ≤ gram a := by
  apply nonneg_of_eval
  · rw [IsHermitian]
    ext i j
    simp [gram, mul_comm]
  · intro x
    rw [gram_eval]
    exact sum_nonneg fun _ _ => sq_nonneg _

def main (R : Readings I) : Form I := Matrix.of (Read.A R)
def env (R : Readings I) : Form I := Matrix.of (Read.E R)

theorem main_nonneg (R : Readings I) : 0 ≤ main R := by
  apply nonneg_of_eval
  · rw [IsHermitian]
    ext i j
    simp [main, Read.A, Complex.mul_re, mul_comm]
  · intro x
    change 0 ≤ Read.form (Read.A R) x
    rw [Read.form_A]
    exact sum_nonneg fun _ _ => sq_nonneg _

theorem env_nonneg (R : Readings I) : 0 ≤ env R :=
  gram_nonneg (fun i => R.envelope (fun _ => 1) 2 i)

theorem tensor_one [DecidableEq J] (A : Form I) (x : I × J → ℝ) :
    eval (A ⊗ₖ (1 : Form J)) x = ∑ j, eval A (fun i => x (i,j)) := by
  simp only [eval, Read.form, Fintype.sum_prod_type, kronecker_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true]
  rw [sum_comm]

theorem one_tensor [DecidableEq I] (B : Form J) (x : I × J → ℝ) :
    eval ((1 : Form I) ⊗ₖ B) x = ∑ i, eval B (fun j => x (i,j)) := by
  simp only [eval, Read.form, Fintype.sum_prod_type, kronecker_apply,
    Matrix.one_apply, ite_mul, mul_ite, one_mul, zero_mul, mul_zero]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  simp


end Form
end SCSUpdate.SharpModel
