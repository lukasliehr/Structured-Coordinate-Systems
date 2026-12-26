module

public import Lean_Code.Update.SharpEnergy

@[expose] public section

/-! The origin is a separate coefficient. Enumerate the remaining support
before choosing its positions, as required by the perturbation argument. -/
noncomputable section
open MeasureTheory Filter Finset
open scoped ENNReal
namespace SCSUpdate.SharpModel.Discrete
open Density
variable {r : ℕ} (D : Discrete r) (P : Grid D.d →+ ℝ)

abbrev tails := D.K.support.erase 0
abbrev size := Fintype.card ↥D.tails
def index : Fin D.size ≃ ↥D.tails := (Fintype.equivFin _).symm
def weights (i : Fin D.size) := D.K (D.index i)
def centers (i : Fin D.size) := P (D.index i)

lemma tails_sum (f : Grid D.d → ℝ) :
    ∑ i, f (D.index i) = ∑ z ∈ D.tails, f z :=
  (Fintype.sum_equiv D.index _ (fun z => f z) (fun _ => rfl)).trans (sum_coe_sort _ _)

lemma weights_sq : ∑ i, D.weights i ^ (2:ℝ) = ∑ z ∈ D.K.support.erase 0, D.K z ^ 2 := by
  simp only [weights, Real.rpow_two]
  exact D.tails_sum (fun z => D.K z ^ 2)

lemma origin {z} (hz : z ∈ D.tails) : z ∈ D.sites :=
  mem_insert_of_mem (mem_union_left _ (mem_union_left _ (mem_of_mem_erase hz)))

lemma centers_far {L B : ℝ} (hs : D.Separated P B) (hB : L ≤ B) :
    (∀ i, L < |D.centers P i|) ∧ (∀ i j, i ≠ j → L < |D.centers P i - D.centers P j|) := by
  constructor
  · intro i
    exact hB.trans_lt (D.far P hs _ (D.origin (D.index i).2) (ne_of_mem_erase (D.index i).2))
  · intro i j hij
    exact hB.trans_lt (hs _ (D.origin (D.index i).2) _ (D.origin (D.index j).2)
      (fun he => hij (D.index.injective (Subtype.ext he))))

lemma principal_eq (v : Raw) (t : ℝ) :
    principal v (D.K 0) D.weights (D.centers P) t =
      ∑ z ∈ D.K.support, D.K z * v (t - P z) := by
  let f (z) := D.K z * v (t - P z)
  have he : ∑ z ∈ D.K.support, f z = f 0 + ∑ z ∈ D.tails, f z := by
    by_cases h : 0 ∈ D.K.support
    · exact (add_sum_erase _ _ h).symm
    · have h0 : D.K 0 = 0 := not_ne_iff.mp (mt Finsupp.mem_support_iff.mpr h)
      simp [tails,f,h0]
  change _ = ∑ z ∈ D.K.support, f z
  rw [he, ← D.tails_sum]
  simp [Density.principal,f,weights,centers]

lemma principal_even {v : Raw} (hv : Function.Even v) (hh : ∀ z, D.K (-z) = D.K z) :
    Function.Even (principal v (D.K 0) D.weights (D.centers P)) := by
  intro t
  rw [D.principal_eq, D.principal_eq]
  refine sum_equiv (Equiv.neg _) ?_ ?_
  · intro i
    simp [Finsupp.mem_support_iff, hh]
  · intro i _
    simp only [Equiv.neg_apply,hh,map_neg,sub_neg_eq_add,show -t - P i = -(t + P i) by ring,hv _]

lemma principal_ae {u : Raw} {v : X} (hv : v =ᵐ[volume] u) :
    D.signal P v =ᵐ[volume] principal u (D.K 0) D.weights (D.centers P) := by
  have hh (z) : (D.K z • shift (P z) v : X) =ᵐ[volume] (fun t => D.K z * u (t-P z)) :=
    (Lp.coeFn_smul _ _).trans ((ShowcaseProofs.translate_ae_congr _ _ hv).const_smul _)
  filter_upwards [Lp.coeFn_fun_finsetSum D.K.support (fun z => D.K z • shift (P z) v),
      ae_all_iff.mpr hh] with t he ht
  rw [D.principal_eq,signal,he]
  exact sum_congr rfl fun z _ => ht z

end SCSUpdate.SharpModel.Discrete
