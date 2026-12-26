module

public import Lean_Code.Update.SharpReflectGuard

@[expose] public section

/-! Local forms on a fixed label pair and slot. The ordering is kept out of
the matrix identities by reindexing at the level of quadratic forms. -/
noncomputable section
open Finset Matrix
open scoped MatrixOrder Kronecker
namespace SCSUpdate.SharpModel.Config
open Form
variable {k n r Q : ℕ} [NeZero Q] (C : Config k n r Q)
local notation "I" => Fin (2*n)
local notation "D" => Pair k n

abbrev Labels (k : ℕ) := Fin k × Fin k

def swap : Labels k × Patch n ≃ D × D where
  toFun z := ((z.1.1,z.2.1),(z.1.2,z.2.2))
  invFun z := ((z.1.1,z.2.1),(z.1.2,z.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

def patch (x : Col k n r → ℝ) (l : Fin r) (j : Labels k) (t : Patch n) := x (swap (j,t),l)

def localPart : Form (D × D) :=
  C.core + ((C.Z ⊗ₖ (1 : Form D)) + ((1 : Form D) ⊗ₖ C.Z))

lemma local_entry (u v : Labels k × Patch n) :
    C.localPart (swap u) (swap v) = ((1 : Form (Labels k)) ⊗ₖ C.localForm) u v := by
  rcases u with ⟨⟨a,b⟩,⟨i,j⟩⟩
  rcases v with ⟨⟨c,d⟩,⟨s,t⟩⟩
  change C.localPart ((a,i),(b,j)) ((c,s),(d,t)) = _
  simp only [localPart,core,Config.P,Config.D,U,Z,localForm,baseForm,guardForm,
    Matrix.add_apply,kronecker_apply,Matrix.one_apply,Prod.mk.injEq]
  by_cases ha : a = c <;> by_cases hb : b = d <;> simp [ha,hb]

lemma local_eval (x : Col k n r → ℝ) :
    eval (C.localPart ⊗ₖ (1 : Form (Fin r))) x =
      ∑ l, ∑ j, eval C.localForm (patch x l j) := by
  rw [tensor_one]
  refine sum_congr rfl fun l _ => ?_
  let y (z : Labels k × Patch n) := x (swap z,l)
  have he : eval C.localPart (fun i => x (i,l)) = eval ((1 : Form (Labels k)) ⊗ₖ C.localForm) y := by
    unfold eval Read.form
    symm
    exact Fintype.sum_equiv swap _ _ fun i => Fintype.sum_equiv swap _ _ fun j => by
      rw [C.local_entry]
  rw [he,one_tensor]
  rfl

variable {γ : ℝ} (h : C.Small γ)
include h

lemma local_control {x y : Col k n r → ℝ}
    (hy : ∀ l j, patch y l j = patch x l j ∨
      (∃ t, patch y l j = horizontal t (patch x l j)) ∨
      (∃ t v, patch y l j = partialRow t v (patch x l j))) :
    eval (C.localPart ⊗ₖ (1 : Form (Fin r))) y ≤
      (1+3000000*γ) * eval (C.localPart ⊗ₖ (1 : Form (Fin r))) x := by
  rw [local_eval,local_eval,mul_sum]
  refine sum_le_sum fun l _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rcases hy l j with he|⟨t,he⟩|⟨t,v,he⟩
  · rw [he]
    exact le_mul_of_one_le_left (eval_nonneg C.localForm_pos _) (by linarith [h.pos])
  · rw [he]
    exact C.horizontal_local h _ _
  · rw [he]
    exact C.partial_local h _ _ _

end SCSUpdate.SharpModel.Config
