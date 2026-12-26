module

public import Lean_Code.Update.LatticeOrderMasks

@[expose] public section

/-! A strict prefix uses d label boxes, d site boxes and one cut in the
passive coordinate. Its bound is independent of every finite size except
the fixed tensor dimension. -/
noncomputable section
set_option autoImplicit false

open Finset ShowcaseProofs.D
open Classical
namespace SCSUpdate.Lattice
namespace LexOrder

open Setup Sites
variable {F : Scale} {s ε p H B : ℝ} {r : ℕ} (P : Setup F s ε)

def bound (F : Scale) (B : ℝ) : ℝ := (2 * F.d + 1) * B

theorem bound_large (F : Scale) (hB : 1 ≤ B) : 1 ≤ bound F B :=
  one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (by positivity)) hB

theorem prefix_eq (e : Fin (Fintype.card (P.Input r)) ≃ P.Input r)
    (he : ∀ u v, (e.symm u).val < (e.symm v).val ↔
      toLex (L P u) < toLex (L P v) ∨ L P u = L P v ∧
      (toLex (S P u) < toLex (S P v) ∨ S P u = S P v ∧ u.2 < v.2))
    (u : P.Input r) (x : P.Input r → ℝ) :
    (fun i => if (e.symm i).val < (e.symm u).val then x i else 0) =
      (∑ j, labelPart P u j x) + (∑ j, sitePart P u j x) + lastPart P u x := by
  funext v
  rw [Pi.add_apply, Pi.add_apply, labels_eq, sites_eq, last_eq]
  have h := he v u
  have hl' : ¬ toLex (L P u) < toLex (L P u) := lt_irrefl _
  have hs' : ¬ toLex (S P u) < toLex (S P u) := lt_irrefl _
  by_cases hl : L P v = L P u
  · by_cases hs : S P v = S P u
    · simp [h,hl,hs,hl',hs']
    · simp [h,hl,hs,hl']
  · simp [h,hl]

theorem box_bound {σ : Fin r → ℝ} (hp : Valid F s p)
    (h : P.Boxes σ p H B) (u : P.Input r) (x : P.Input r → ℝ) :
    P.W σ p H ((∑ j, labelPart P u j x) + (∑ j, sitePart P u j x) + lastPart P u x) ≤
      bound F B * P.W σ p H x := by
  have hp' := (F.W.one_lt hp.covers).le
  have hs (g : P.Dims → P.Input r → ℝ) (hg : ∀ j, P.W σ p H (g j) ≤ B * P.W σ p H x) :
      P.W σ p H (∑ j, g j) ≤ F.d * (B * P.W σ p H x) := by
    refine (P.W_sum hp' _ _ _ _).trans ((sum_le_card_nsmul _ _ _ (fun j _ => hg j)).trans_eq ?_)
    rw [card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h₁ := hs (fun j => labelPart P u j x) (fun j => h.labels _ (label_ok P u j) x)
  have h₂ := hs (fun j => sitePart P u j x) (fun j =>
    h.sites _ _ _ (site_ok P u j) univ x)
  obtain ⟨j,hj⟩ := last_ok P u
  have h₃ : P.W σ p H (lastPart P u x) ≤ B * P.W σ p H x :=
    h.sites _ _ _ hj _ x
  exact (P.W_add hp' σ H _ _).trans ((add_le_add
    ((P.W_add hp' σ H _ _).trans (add_le_add h₁ h₂)) h₃).trans_eq (by unfold bound; ring))

end LexOrder

open LexOrder in
theorem orderBoxes : OrderBoxes := by
  intro F B hB
  refine ⟨bound F B,bound_large F hB,?_⟩
  intro s ε P r _
  obtain ⟨e,he⟩ := enumeration P r
  refine ⟨e,?_⟩
  intro p H σ hp h k x
  by_cases hk : k < Fintype.card (P.Input r)
  · let i := (⟨k,hk⟩ : Fin (Fintype.card (P.Input r)))
    have hh := prefix_eq P e he (e i) x
    rw [Equiv.symm_apply_apply] at hh
    exact (congrArg (P.W σ p H) hh).trans_le (box_bound P hp h (e i) x)
  · have hh : (fun i => if (e.symm i).val < k then x i else 0) = x :=
      funext fun i => ite_eq_left ((e.symm i).isLt.trans_le (le_of_not_gt hk))
    rw [hh]
    exact le_mul_of_one_le_left (P.W_nonneg _ _ _ _) (bound_large F hB)

end SCSUpdate.Lattice
