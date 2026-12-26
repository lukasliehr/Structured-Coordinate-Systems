module

public import Lean_Code.Update.LatticeReadings

@[expose] public section

/-! Products of channel measurements. The comparison map A below acts on
real arrays. Its left reconstruction acts on arbitrary complex data. -/
noncomputable section
set_option autoImplicit false

open Finset
namespace SCSUpdate.Lattice
namespace Readings

section Observe
variable {I J : Type} [Fintype I] [Fintype J]

structure Observe (R : Readings I) (p C : ℝ) (A : Op I J) : Prop where
  upper : ∀ x : I → ℝ, countNorm p (R.read p (fun i => (x i : ℂ))) ≤ C * countNorm p (A x)
  inverse : ∃ D : COp R.Out J, (∀ y, countNorm p (D y) ≤ C * countNorm p y) ∧
    ∀ x : I → ℝ, D (R.read p (fun i => (x i : ℂ))) = fun j => (A x j : ℂ)

end Observe

section Pair
variable {I J : Type} (R : Readings I) (S : Readings J)

def pair : Readings (I × J) where
  K := R.K × S.K
  ch k := {
    G := (R.ch k.1).G × (S.ch k.2).G
    f z := (R.ch k.1).f z.1 * (S.ch k.2).f z.2
    env z := (R.ch k.1).env z.1 * (S.ch k.2).env z.2
    dom z := by
      rw [norm_mul]
      exact mul_le_mul ((R.ch _).dom _) ((S.ch _).dom _) (norm_nonneg _)
        ((norm_nonneg _).trans ((R.ch _).dom _))
    mass := (R.ch k.1).mass * (S.ch k.2).mass
    pos := mul_pos (R.ch _).pos (S.ch _).pos
    a i := ((R.ch k.1).a i.1, (S.ch k.2).a i.2)
    phase i := (R.ch k.1).phase i.1 * (S.ch k.2).phase i.2
    unit i := by rw [norm_mul, (R.ch _).unit, (S.ch _).unit, one_mul] }

def pairEquiv : R.Out × S.Out ≃ (pair R S).Out where
  toFun y := ⟨(y.1.1,y.2.1),(y.1.2,y.2.2)⟩
  invFun y := (⟨y.1.1,y.2.1⟩,⟨y.1.2,y.2.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl

end Pair

section Tensor
variable {d : ℕ} {I : Fin d → Type} (R : ∀ i, Readings (I i))

def tensor : Readings ((i : Fin d) → I i) where
  K := (i : Fin d) → (R i).K
  ch k := {
    G := (i : Fin d) → ((R i).ch (k i)).G
    f z := ∏ i, ((R i).ch (k i)).f (z i)
    env z := ∏ i, ((R i).ch (k i)).env (z i)
    dom z := by
      rw [norm_prod]
      exact prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => ((R i).ch (k i)).dom _)
    mass := ∏ i, ((R i).ch (k i)).mass
    pos := prod_pos fun i _ => ((R i).ch (k i)).pos
    a x i := ((R i).ch (k i)).a (x i)
    phase x := ∏ i, ((R i).ch (k i)).phase (x i)
    unit x := by rw [norm_prod]; exact prod_eq_one fun i _ => ((R i).ch (k i)).unit _ }

def tensorEquiv : ((i : Fin d) → (R i).Out) ≃ (tensor R).Out where
  toFun y := ⟨fun i => (y i).1,fun i => (y i).2⟩
  invFun y i := ⟨y.1 i,y.2 i⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Tensor
end Readings
end SCSUpdate.Lattice
