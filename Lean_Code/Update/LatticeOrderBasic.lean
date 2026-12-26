module

public import Lean_Code.Update.LatticeBoxInput
public import Lean_Code.ShowcaseProofs.D.TupleLexPrefix

@[expose] public section

/-! Lexicographic enumeration of a lattice packet. The order uses the
residue of each site in the padded cycle. Each strict tuple prefix is
the disjoint union of its first-difference boxes. -/
noncomputable section
set_option autoImplicit false

open Finset ShowcaseProofs.D
open Classical
namespace SCSUpdate.Lattice
namespace LexOrder

open Setup Sites
variable {F : Scale} {s ε p H B : ℝ} {r : ℕ} (P : Setup F s ε)

section Boxes
variable {d : ℕ} {I : Type} [Fintype I] [DecidableEq I]

def box (v : I → ℕ) (u : Fin d → I) (j i : Fin d) : Finset I :=
  if i < j then {u i} else if i = j then univ.filter (fun z => v z < v (u i)) else univ

omit [DecidableEq I] in
theorem mem_box {v : I → ℕ} (hv : Function.Injective v) (u z : Fin d → I) (j : Fin d) :
    (∀ i, z i ∈ box v u j i) ↔ (v ∘ z) ∈ tupleLexBox (v ∘ u) j := by
  rw [tupleLexBox_eq_pi]
  simp only [Set.mem_pi, Set.mem_univ, true_implies]
  apply forall_congr'
  intro i
  unfold box
  split_ifs <;> simp [hv.eq_iff]

theorem tensor_mask (A : Fin d → Op I I) (f : Fin d → I → Prop) [∀ i, DecidablePred (f i)]
    (h : ∀ i x z, A i x z = if f i z then x z else 0)
    (x : (Fin d → I) → ℝ) (z : Fin d → I) :
    tensor A x z = if ∀ i, f i (z i) then x z else 0 := by
  rw [tensor_apply, sum_eq_single z]
  · simp only [h, Pi.single_eq_same, Fintype.prod_boole, ite_mul, one_mul, zero_mul]
  · intro j _ hj
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hj
    apply mul_eq_zero_of_left
    refine prod_eq_zero (mem_univ i) ?_
    rw [h, Pi.single_eq_of_ne hi.symm]
    simp
  · simp

theorem lex_sum (u v : Fin d → ℕ) (c : ℝ) :
    (∑ j, if v ∈ tupleLexBox u j then c else 0) = if toLex v < toLex u then c else 0 := by
  by_cases h : v ∈ tupleLexOpenPrefix u
  · rw [ite_eq_left (show toLex v < toLex u from h)]
    rw [tupleLexOpenPrefix_eq_iUnion] at h
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
    rw [sum_eq_single i, ite_eq_left hi]
    · intro j _ hj
      exact ite_eq_right (fun h => Set.disjoint_left.mp (tupleLexBox_pairwise_disjoint _ hj) h hi)
    · simp
  · rw [ite_eq_right (show ¬ toLex v < toLex u from h)]
    rw [tupleLexOpenPrefix_eq_iUnion] at h
    exact sum_eq_zero fun j _ => ite_eq_right (fun hj => h (Set.mem_iUnion.mpr ⟨j,hj⟩))

end Boxes

def lab (u : P.Input r) : P.Dims → P.K := fun i => (u.1 i).1
def site (u : P.Input r) : P.Dims → P.X := fun i => (u.1 i).2
def siteVal (t : P.X) := (position t).val
def L (u : P.Input r) := ZMod.val ∘ lab P u
def S (u : P.Input r) := siteVal P ∘ site P u

theorem siteVal_inj : Function.Injective (siteVal P) :=
  (ZMod.val_injective _).comp position_inj

def key (u : P.Input r) : Lex (P.Dims → ℕ) ×ₗ Lex (P.Dims → ℕ) ×ₗ Fin r :=
  toLex (toLex (L P u),toLex (toLex (S P u),u.2))

theorem lab_eq (u v : P.Input r) :
    L P u = L P v ↔ ∀ i, (u.1 i).1 = (v.1 i).1 := by
  simp only [L, Function.comp_def, lab, funext_iff, (ZMod.val_injective _).eq_iff]

theorem site_eq (u v : P.Input r) :
    S P u = S P v ↔ ∀ i, (u.1 i).2 = (v.1 i).2 := by
  simp only [S, Function.comp_def, site, funext_iff, (siteVal_inj P).eq_iff]

theorem key_inj : Function.Injective (key (r := r) P) := by
  intro u v he
  simp only [key, toLex_inj, Prod.mk.injEq, lab_eq, site_eq] at he
  exact Prod.ext (funext fun i => Prod.ext (he.1 i) (he.2.1 i)) he.2.2

theorem enumeration (r : ℕ) :
    ∃ e : Fin (Fintype.card (P.Input r)) ≃ P.Input r, ∀ u v,
      (e.symm u).val < (e.symm v).val ↔
        toLex (L P u) < toLex (L P v) ∨ L P u = L P v ∧
        (toLex (S P u) < toLex (S P v) ∨ S P u = S P v ∧ u.2 < v.2) := by
  let : LinearOrder (P.Input r) := LinearOrder.lift' (key P) (key_inj P)
  let e := Fintype.orderIsoFinOfCardEq (P.Input r) rfl
  refine ⟨e.toEquiv, fun u v => ?_⟩
  change e.symm u < e.symm v ↔ _
  rw [OrderIso.lt_iff_lt]
  change key P u < key P v ↔ _
  simp only [key, Prod.Lex.toLex_lt_toLex, toLex_inj]

end LexOrder
end SCSUpdate.Lattice
