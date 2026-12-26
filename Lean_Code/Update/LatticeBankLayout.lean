module

public import Lean_Code.Update.LatticeSingle
public import Lean_Code.Update.LatticeTensor

@[expose] public section

/-! Replicate a finite lattice bank over all pairs of list and entry.
A linear functional avoiding the finitely many differences places these
points on the line. It preserves all required sums because the bank
embedding is additive on shifts of its support. -/
noncomputable section
set_option autoImplicit false

open Finset
open scoped ENNReal Topology
namespace SCSUpdate.Lattice
open Density Channels
open Classical

variable {r m : ℕ}

theorem separating_map {I V : Type} [Finite I] [AddCommGroup V] [Module ℝ V]
    {f : I → V} (hf : Function.Injective f) :
    ∃ ℓ : V →ₗ[ℝ] ℝ, Function.Injective (ℓ ∘ f) := by
  let J := {a : I × I // a.1 ≠ a.2}
  let v (a : J) := f a.val.1 - f a.val.2
  obtain ⟨ℓ,hℓ⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ) v
    (fun a => sub_ne_zero.mpr (hf.ne a.property))
  refine ⟨ℓ, fun i j he => ?_⟩
  by_contra hij
  apply hℓ ⟨(i,j), hij⟩
  exact (map_sub ℓ _ _).trans (sub_eq_zero.mpr he)

namespace Bank
variable (P : Bank r m)

abbrev Key (r m : ℕ) := Fin m × Fin r
abbrev Grid := Key r m → P.G
abbrev Site := {z : P.Grid // z ≠ 0}
abbrev Row := Fin r × {g : P.G // g ≠ 0}

def coeff (z : P.Grid) := ∏ a, P.a (z a)

theorem coeff_nonneg (z : P.Grid) : 0 ≤ P.coeff z := prod_nonneg fun _ _ => P.ha _

@[simp] theorem coeff_zero : P.coeff 0 = 1 := by simp [coeff, P.h0]

def loc (i : Fin m × Fin P.n) : P.Grid := Pi.single (i.1,P.entry i.2) (P.mark i.2)

theorem loc_ne (i : Fin m × Fin P.n) : P.loc i ≠ 0 :=
  mt Pi.single_eq_zero_iff.mp (P.hm i.2)

theorem loc_inj : Function.Injective P.loc := by
  rintro ⟨j,i⟩ ⟨k,t⟩ he
  have hh := congrFun he (j,P.entry i)
  simp only [loc, Pi.single_eq_same] at hh
  have hk : (j,P.entry i) = (k,P.entry t) := by
    by_contra h
    exact P.hm i (hh.trans (Pi.single_eq_of_ne h _))
  obtain ⟨rfl,he'⟩ := Prod.mk.inj hk
  rw [← he', Pi.single_eq_same] at hh
  exact Prod.ext rfl (P.distinct i t he' hh)

/-- The only addition identities needed by the translates. -/
structure Placement (f : P.Grid → ℝ) : Prop where
  inj : Function.Injective f
  zero : f 0 = 0
  add : ∀ i z, P.coeff z ≠ 0 → f (P.loc i + z) = f (P.loc i) + f z

theorem placement : ∃ f, P.Placement f := by
  let lift (z : P.Grid) : Key r m → ℝ := fun a => P.e (z a)
  have hi : Function.Injective lift := fun x y h => funext fun a => P.inj (congrFun h a)
  obtain ⟨ℓ,hℓ⟩ := separating_map hi
  refine ⟨ℓ ∘ lift, hℓ, ?_, ?_⟩
  · have he : lift 0 = 0 := by funext a; simp [lift, P.e0]
    rw [Function.comp_apply, he, map_zero]
  · intro i z hz
    simp only [Function.comp_apply, ← map_add]
    apply congrArg ℓ
    funext a
    by_cases h : a = (i.1,P.entry i.2)
    · subst a
      have hn : P.a (z (i.1,P.entry i.2)) ≠ 0 := fun h =>
        hz (prod_eq_zero (mem_univ _) h)
      simpa only [lift, loc, Pi.add_apply, Pi.single_eq_same] using P.add i.2 _ hn
    · simp [lift, loc, Pi.single_eq_of_ne h, P.e0]

def axis (j : Fin m) (q : P.Row) : P.Site :=
  ⟨Pi.single (j,q.1) q.2.val, mt Pi.single_eq_zero_iff.mp q.2.property⟩

theorem axis_inj (j : Fin m) : Function.Injective (P.axis j) := by
  rintro ⟨l,u⟩ ⟨k,v⟩ h
  have he := congrFun (congrArg Subtype.val h) (j,l)
  have ht : u.val = (Pi.single (j,k) v.val : P.Grid) (j,l) := by
    simpa only [axis, Pi.single_eq_same] using he
  have hl : l = k := by
    by_contra hn
    exact u.property (ht.trans (Pi.single_eq_of_ne (by simp [hn]) _))
  subst k
  rw [Pi.single_eq_same] at ht
  exact Prod.ext rfl (Subtype.ext ht)

def tag (j : Fin m) : P.Site → Fin r :=
  Function.extend (P.axis j) Prod.fst (fun _ => P.entry ⟨0,P.hn⟩)

theorem tag_axis (j : Fin m) (q : P.Row) : P.tag j (P.axis j q) = q.1 :=
  (P.axis_inj j).extend_apply _ _ _

def enum := (Fintype.equivFin P.Site).symm

variable {P} {f : P.Grid → ℝ} (h : P.Placement f)

def Placement.packet (h : P.Placement f) : Packet r m where
  n := P.n
  hn := P.hn
  N := Fintype.card P.Site
  c i := P.coeff (P.enum i).val
  hc i := P.coeff_nonneg _
  z i := f (P.enum i).val
  hz i := by rw [← h.zero]; exact h.inj.ne (P.enum i).property
  inj_z := h.inj.comp (Subtype.val_injective.comp P.enum.injective)
  mark i := f (P.loc i)
  hm i := by rw [← h.zero]; exact h.inj.ne (P.loc_ne _)
  inj_m := h.inj.comp P.loc_inj
  entry := P.entry
  sign := P.sign
  hs := P.hs
  K := P.K
  ch := P.ch
  Ω := P.Site
  site z := f z.val
  hsite z := by rw [← h.zero]; exact h.inj.ne z.property
  inj_site := h.inj.comp Subtype.val_injective
  tag := P.tag

end Bank
end SCSUpdate.Lattice
