module

public import Lean_Code.Update.SharpDiscrete
public import Lean_Code.ShowcaseProofs.D.StageShifts
public import Lean_Code.Update.ChannelsPlacement

@[expose] public section

/-! Exact synthesis before small shift perturbations. All lattice sums are
finite. No infinite lattice embedding with uniform separation is needed. -/
noncomputable section
open MeasureTheory Filter Finset
open scoped ENNReal Topology
namespace SCSUpdate.SharpModel
open Density
variable {d r : ℕ}

lemma grid_separation (A : Finset (Grid d)) (B : ℝ) :
    ∃ P : Grid d →+ ℝ, ∀ i ∈ A, ∀ j ∈ A, i ≠ j → B < |P i - P j| := by
  obtain ⟨w, hw, -⟩ := ShowcaseProofs.D.exists_independent_shifts d (fun _ => 0) (fun _ => 1)
    (fun _ => zero_lt_one)
  let f : Grid d →+ ℝ := AddMonoidHom.mk' (fun z => ∑ i, (z i : ℝ) * w i)
    (by intro a b; simp [add_mul,sum_add_distrib])
  have inj : Function.Injective f := by
    intro x y he
    have hz : ∑ i, ((x i : ℚ) - (y i : ℚ)) • w i = 0 := by
      change ∑ i, (x i : ℝ) * w i = ∑ i, (y i : ℝ) * w i at he
      simp [Rat.smul_def, sub_mul, Finset.sum_sub_distrib, he]
    funext i
    exact Int.cast_injective (α := ℚ) (sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hw _ hz i))
  have ev : ∀ᶠ c : ℝ in atTop, ∀ i ∈ A, ∀ j ∈ A, i ≠ j → B < c * |f i - f j| := by
    refine A.finite_toSet.eventually_all.mpr fun i _ => A.finite_toSet.eventually_all.mpr fun j _ => ?_
    by_cases h : i = j
    · exact Eventually.of_forall fun _ h' => (h' h).elim
    have hp := abs_pos.mpr (sub_ne_zero.mpr (mt (@inj i j) h))
    exact (eventually_gt_atTop (B / |f i - f j|)).mono fun _ hc _ => (div_lt_iff₀ hp).mp hc
  obtain ⟨c,hc,he⟩ := ((eventually_gt_atTop 0).and ev).exists
  refine ⟨AddMonoidHom.mk' (fun z => c * f z) (by intro a b; simp [mul_add]),?_⟩
  intro i hi j hj hij
  change B < |c * f i - c * f j|
  rw [← mul_sub,abs_mul,abs_of_pos hc]
  exact he i hi j hj hij

namespace Discrete
variable (D : Discrete r) (P : Grid D.d →+ ℝ)

def signal (v : X) : X := ∑ z ∈ D.K.support, D.K z • shift (P z) v

def nominal (l : SignedList r) (i : Fin D.n) := P (D.site i) + l.offset (D.slot i)

def localWave (l : SignedList r) (v : X) (x : Coeff D.n) (z : Grid D.d) : X :=
  mix l.offset v (D.cell x z)

def exterior (l : SignedList r) (v : X) : Coeff D.n →ₗ[ℝ] X where
  toFun x := ∑ z ∈ D.region.erase 0, shift (P z) (D.localWave l v x z)
  map_add' x y := by
    have hadd (z) : D.cell (x+y) z = D.cell x z + D.cell y z := by
      funext j
      simp only [cell, Pi.add_apply, add_mul, ← Finset.sum_add_distrib]
      exact sum_congr rfl fun _ _ => by split <;> simp
    simp only [localWave, hadd, map_add, sum_add_distrib]
  map_smul' t x := by
    have hmul (z) : D.cell (t • x) z = t • D.cell x z := by
      funext j
      simp only [cell,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
      exact sum_congr rfl fun _ _ => by split <;> simp
    simp only [localWave, hmul, map_smul, smul_sum, RingHom.id_apply]

lemma wave_eq (l : SignedList r) (v : X) (x : Coeff D.n) (z : Grid D.d) :
    shift (P z) (D.localWave l v x z) =
      ∑ i, (x i * D.K (z - D.site i)) • shift (P z + l.offset (D.slot i)) v := by
  simp only [localWave, mix_apply, cell, Finset.sum_smul, map_sum, map_smul, shift_add]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i _
  simp [ite_smul]

lemma column_expand (l : SignedList r) (v : X) (x : Coeff D.n) (i : Fin D.n) :
    x i • shift (D.nominal P l i) (D.signal P v) =
    ∑ z ∈ insert 0 D.region,
        (x i * D.K (z - D.site i)) • shift (P z + l.offset (D.slot i)) v := by
  let T := D.K.support.image (fun z => z + D.site i)
  have sub : T ⊆ insert 0 D.region :=
    fun z hz => mem_insert_of_mem (mem_biUnion.mpr ⟨i,mem_univ _,hz⟩)
  have hf (z) (_ : z ∈ insert 0 D.region) (hz : z ∉ T) :
      (x i * D.K (z - D.site i)) • shift (P z + l.offset (D.slot i)) v = 0 := by
    have hk : D.K (z - D.site i) = 0 := by
      by_contra h
      exact hz (mem_image.mpr ⟨z - D.site i, Finsupp.mem_support_iff.mpr h, sub_add_cancel _ _⟩)
    rw [hk,mul_zero,zero_smul]
  rw [← sum_subset sub hf]
  unfold T signal
  rw [sum_image (by intro a _ b _ he; exact add_right_cancel he)]
  simp only [map_sum, smul_sum, map_smul, shift_add, nominal, add_sub_cancel_right,
    map_add, smul_smul]
  exact sum_congr rfl fun z _ => by rw [show P (D.site i) + l.offset (D.slot i) + P z =
    P z + P (D.site i) + l.offset (D.slot i) by ring]

lemma expand (l : SignedList r) (v : X) (x : Coeff D.n) :
    ∑ i, x i • shift (D.nominal P l i) (D.signal P v) =
      D.exterior P l v x + D.localWave l v x 0 := by
  simp_rw [D.column_expand P l v x]
  rw [sum_comm]
  simp_rw [← D.wave_eq P l v x]
  rw [← sum_erase_add _ _ (mem_insert_self 0 D.region), erase_insert_eq_erase, map_zero]
  have hz : shift 0 (D.localWave l v x 0) = D.localWave l v x 0 :=
    ShowcaseProofs.translate_zero _
  rw [hz]
  rfl

end Discrete
end SCSUpdate.SharpModel
