module

public import Lean_Code.Update.SharpReflectSplit
public import Lean_Code.Update.SharpRemainder
public import Lean_Code.Update.SharpLabel

@[expose] public section

/-! Full finite-array reflection estimates. In each slot the last cut
uses either t₂ entries or t₂ + 1 entries of the affected row. -/
noncomputable section
open Finset Matrix
open scoped MatrixOrder Kronecker
namespace SCSUpdate.SharpModel.Config
open Form
variable {k n r Q : ℕ} [NeZero Q] (C : Config k n r Q)
local notation "I" => Fin (2*n)

lemma split_total (x : Col k n r → ℝ) :
    C.V x ^ 2 = eval (C.localPart ⊗ₖ (1 : Form (Fin r))) x + eval C.remainder x := by
  rw [V_sq,total,W,guard,localPart,add_kronecker,remainder]
  simp only [eval_add,add_kronecker]
  ring

variable {ω γ : ℝ} (hw : 0 < ω) (hw' : ω ≤ 1/8) (hg : 0 < γ) (hg' : γ ≤ (ω/1000000000)^2)

lemma assemble (h : C.Small γ) (hw : 0 < ω) (hw' : ω ≤ 1/8) (hg' : γ ≤ (ω/1000000000)^2)
    (j₁ j₂ : Fin k) (x y : Col k n r → ℝ)
    (hoff : ∀ i, ¬ (i.1.1.1 = j₁ ∧ i.1.2.1 = j₂) → y i = x i)
    (ha : ∀ i, |y i| = |x i|)
    (hy : ∀ l j, patch y l j = patch x l j ∨
      (∃ t, patch y l j = horizontal t (patch x l j)) ∨
      (∃ t v, patch y l j = partialRow t v (patch x l j))) :
    C.V y ≤ (1+ω/8) * C.V x := by
  have he := C.remainder_bound h hw hw' hg' j₁ j₂ x y hoff ha
  have hl := C.local_control h hy
  have ht := C.split_total x
  have hh : eval (C.localPart ⊗ₖ (1 : Form (Fin r))) x ≤ C.V x^2 :=
    (le_add_of_nonneg_right (eval_nonneg C.remainder_nonneg x)).trans_eq ht.symm
  have hs : 3000000*γ ≤ ω/16 := by nlinarith
  apply le_of_sq_le_sq _ (mul_nonneg (by positivity) (C.V_nonneg x))
  rw [C.split_total y,mul_pow]
  linarith [mul_le_mul_of_nonneg_right hs (sq_nonneg (C.V x)),
    mul_le_mul_of_nonneg_left hh h.pos.le,mul_nonneg hw.le (sq_nonneg (C.V x)),
    mul_nonneg (sq_nonneg ω) (sq_nonneg (C.V x))]

variable (hq : 1-C.q ≤ γ) (hp : C.p-1 ≤ γ) (hb : ‖C.b - Scalar.level n‖ ≤ γ)
  (hT : C.T^2/(C.scales.card:ℝ) ≤ γ) (hσ : (1+C.H^2+C.B^2)*C.σ/C.ρ ≤ γ)
include hw hw' hg hg' hq hp hb hT hσ

theorem site_bound (j₁ j₂ : Fin k) (t : I) (x : Col k n r → ℝ) :
    C.V (reflect (siteMask j₁ j₂ t) x) ≤ (1+ω/8)*C.V x := by
  have h : C.Small γ := ⟨hg,by nlinarith,hq,hp,hb,hT,hσ⟩
  refine C.assemble h hw hw' hg' j₁ j₂ x _ ?_ ?_ ?_
  · intro i hi
    rw [reflect,ite_eq_right (fun h => hi ⟨h.1,h.2.1⟩)]
  · intro i
    rw [reflect]
    split <;> simp
  intro l j
  by_cases hj : j.1 = j₁ ∧ j.2 = j₂
  · right; left
    refine ⟨t,?_⟩
    funext z
    have hh : siteMask j₁ j₂ t (swap (j,z),l) ↔ z.1 < t := by
      change (j.1 = j₁ ∧ j.2 = j₂ ∧ z.1 < t) ↔ _
      simp [hj.1,hj.2]
    simp only [patch,reflect,hh,horizontal]
  · left
    funext z
    unfold patch
    rw [reflect,ite_eq_right (fun h => hj ⟨h.1,h.2.1⟩)]

theorem row_bound (j₁ j₂ : Fin k) (t s : I) (a : Fin r) (x : Col k n r → ℝ) :
    C.V (reflect (rowMask j₁ j₂ t s a) x) ≤ (1+ω/8)*C.V x := by
  have h : C.Small γ := ⟨hg,by nlinarith,hq,hp,hb,hT,hσ⟩
  refine C.assemble h hw hw' hg' j₁ j₂ x _ ?_ ?_ ?_
  · intro i hi
    rw [reflect,ite_eq_right (fun h => hi ⟨h.1,h.2.1⟩)]
  · intro i
    rw [reflect]
    split <;> simp
  intro l j
  by_cases hj : j.1 = j₁ ∧ j.2 = j₂
  · right; right
    refine ⟨t,if l < a then s.val+1 else s.val,?_⟩
    funext z
    have hh : rowMask j₁ j₂ t s a (swap (j,z),l) ↔
        z.1 = t ∧ z.2.val < (if l < a then s.val+1 else s.val) := by
      change (j.1 = j₁ ∧ j.2 = j₂ ∧ z.1 = t ∧ (z.2 < s ∨ z.2 = s ∧ l < a)) ↔ _
      simp only [hj.1,hj.2,true_and]
      split <;> omega
    simp only [patch,reflect,hh,partialRow]
  · left
    funext z
    unfold patch
    rw [reflect,ite_eq_right (fun h => hj ⟨h.1,h.2.1⟩)]

end SCSUpdate.SharpModel.Config
