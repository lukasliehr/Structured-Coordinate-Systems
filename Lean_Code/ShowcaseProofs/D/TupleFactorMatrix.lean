module

public import Mathlib

@[expose] public section

/-! Matrices of the finite tensor products in the tuple coefficient model. -/

noncomputable section
open Finset Matrix

namespace ShowcaseProofs.D

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
  {J K H : ι → Type*}

def tupleFactorMatrix (A : ∀ i, Matrix (J i) (K i) R) : Matrix (∀ i, J i) (∀ i, K i) R :=
  .of fun x y => ∏ i, A i (x i) (y i)

theorem tupleFactorMatrix_mul [∀ i, Fintype (K i)]
    (A : ∀ i, Matrix (J i) (K i) R) (B : ∀ i, Matrix (K i) (H i) R) :
    tupleFactorMatrix (fun i => A i * B i) = tupleFactorMatrix A * tupleFactorMatrix B := by
  classical
  ext x y
  change (∏ i, ∑ k, A i (x i) k * B i k (y i)) = ∑ b : ∀ i, K i, (∏ i, A i (x i) (b i)) * ∏ i, B i (b i) (y i)
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun b _ => prod_mul_distrib

theorem tupleFactorMatrix_one [∀ i, DecidableEq (K i)] :
    tupleFactorMatrix (fun i => (1 : Matrix (K i) (K i) R)) = 1 := by
  ext x y
  change (∏ i, (1 : Matrix (K i) (K i) R) (x i) (y i)) = _
  simp only [Matrix.one_apply, Fintype.prod_boole, funext_iff]

theorem tupleFactorMatrix_mulVec_comp [∀ i, Fintype (K i)] [∀ i, Fintype (H i)]
    (A : ∀ i, Matrix (J i) (K i) R) (B : ∀ i, Matrix (K i) (H i) R)
    (f : (∀ i, H i) → R) :
    (tupleFactorMatrix A).mulVec ((tupleFactorMatrix B).mulVec f) =
      (tupleFactorMatrix fun i => A i * B i).mulVec f := by
  classical
  rw [tupleFactorMatrix_mul, Matrix.mulVec_mulVec]

theorem tupleFactorMatrix_mulVec_pure [∀ i, Fintype (K i)]
    (A : ∀ i, Matrix (J i) (K i) R) (v : ∀ i, K i → R) (x : ∀ i, J i) :
    (tupleFactorMatrix A).mulVec (fun y => ∏ i, v i (y i)) x =
      ∏ i, (A i).mulVec (v i) (x i) := by
  classical
  change (∑ y : ∀ i, K i, (∏ i, A i (x i) (y i)) * ∏ i, v i (y i)) = ∏ i, ∑ k, A i (x i) k * v i k
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun _ _ => prod_mul_distrib.symm

end ShowcaseProofs.D
