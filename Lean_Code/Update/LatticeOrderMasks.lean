module

public import Lean_Code.Update.LatticeOrderBasic

@[expose] public section

/-! Identify the matrix masks with the label, site and last-entry parts
of a strict prefix. -/
noncomputable section
set_option autoImplicit false

open Finset ShowcaseProofs.D
open Classical
namespace SCSUpdate.Lattice
namespace LexOrder

open Setup Sites
variable {F : Scale} {s ε p H B : ℝ} {r : ℕ} (P : Setup F s ε)

def labelPart (u : P.Input r) (j : P.Dims) : Op (P.Input r) (P.Input r) :=
  left (tensor fun i => P.labelCut (box ZMod.val (lab P u) j i)) (Fin r)

def sitePart (u : P.Input r) (j : P.Dims) : Op (P.Input r) (P.Input r) :=
  pair (tensor fun i => P.trim (lab P u i) (box (siteVal P) (site P u) j i))
    (mask (univ : Finset (Fin r)))

def lastPart (u : P.Input r) : Op (P.Input r) (P.Input r) :=
  pair (tensor fun i => P.trim (lab P u i) {site P u i})
    (mask (univ.filter fun t => t < u.2))

theorem label_ok (u : P.Input r) (j i : P.Dims) : Cut (box ZMod.val (lab P u) j i) := by
  unfold box
  split_ifs
  · exact cut_single _
  · exact cut_less _
  · exact cut_all

theorem site_ok (u : P.Input r) (j : P.Dims) :
    P.SiteBox j (box (siteVal P) (site P u) j) := by
  refine ⟨?_,fun i hi => ⟨_,ite_eq_left hi⟩,fun i hi => ?_⟩
  · intro i
    unfold box
    split_ifs
    · exact P.ICut_single _
    · exact P.ICut_less _
    · exact P.ICut_all
  · simp [box, hi.not_gt, hi.ne']

theorem last_ok (u : P.Input r) :
    ∃ j, P.SiteBox j (fun i => {site P u i}) := by
  let j : P.Dims := ⟨F.d - 1, by have := F.hd; omega⟩
  refine ⟨j, fun _ => P.ICut_single _, fun _ _ => ⟨_,rfl⟩, ?_⟩
  intro i hi
  change F.d-1 < i.val at hi
  omega

variable (u : P.Input r) (x : P.Input r → ℝ) (v : P.Input r)

theorem labels_eq :
    (∑ j, labelPart P u j x) v =
      if toLex (L P v) < toLex (L P u) then x v else 0 := by
  rw [Finset.sum_apply, ← lex_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [labelPart, left_apply, tensor_mask _
    (fun i z => z.1 ∈ box ZMod.val (lab P u) j i) (fun _ _ _ => rfl)]
  have he := mem_box (ZMod.val_injective _) (lab P u) (lab P v) j
  exact if_congr he rfl rfl

theorem trim_eq (V : P.Dims → Finset P.X) (A : Finset (Fin r)) :
    pair (tensor (fun i => P.trim (lab P u i) (V i))) (mask A) x v =
      if L P v = L P u ∧ (∀ i, site P v i ∈ V i) ∧ v.2 ∈ A then x v else 0 := by
  have he (i : P.Dims) (y : P.Col → ℝ) (z : P.Col) :
      P.trim (lab P u i) (V i) y z =
        if z.1 = lab P u i ∧ z.2 ∈ V i then y z else 0 := by
    obtain ⟨j,t⟩ := z
    by_cases h : j = lab P u i <;> simp [trim_apply,mask_apply,h]
  rw [pair, LinearMap.comp_apply, left_apply,
    tensor_mask _ (fun i z => z.1 = lab P u i ∧ z.2 ∈ V i) he, right_apply, mask_apply]
  simp only [lab_eq, lab, site, forall_and, ← ite_and, and_assoc]

theorem sites_eq :
    (∑ j, sitePart P u j x) v =
      if L P v = L P u ∧ toLex (S P v) < toLex (S P u) then x v else 0 := by
  rw [Finset.sum_apply]
  simp only [sitePart, trim_eq, mem_univ, and_true, mem_box (siteVal_inj P), S]
  by_cases h : L P v = L P u
  · simp only [h, true_and, lex_sum]
  · simp [h]

theorem last_eq :
    lastPart P u x v = if L P v = L P u ∧ S P v = S P u ∧ v.2 < u.2 then x v else 0 := by
  rw [lastPart, trim_eq]
  simp only [site_eq, site, mem_singleton, mem_filter, mem_univ, true_and]

end LexOrder
end SCSUpdate.Lattice
