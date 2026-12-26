module

public import Lean_Code.Update.LatticeBankNorm
public import Lean_Code.Update.LatticeBankRead

@[expose] public section

/-! Exact synthesis before estimating the error. A column translates just
one coordinate of the product kernel. The axis part contributes exterior
readings and one central term, leaving only the inactive product. -/
noncomputable section
set_option autoImplicit false

open Finset
open scoped ENNReal Topology
namespace SCSUpdate.Lattice
open Density Channels
open Classical

variable {r m : ℕ}

namespace Bank
variable (P : Bank r m) (j : Fin m) (x : Fin P.n → ℝ)

def row (l : Fin r) (g : P.G) := P.obs j x (l,g)

def full (l : Fin r) (z : P.Grid) :=
  P.row j x l (z (j,l)) * P.product (Other (j,l)) (P.erase (j,l) z)

theorem erase_sub (i : Fin P.n) (z : P.Grid) :
    P.erase (j,P.entry i) (z - P.loc (j,i)) = P.erase (j,P.entry i) z := by
  funext k
  simp [erase, loc, Pi.single_eq_of_ne k.property]

theorem coeff_sub (i : Fin P.n) (z : P.Grid) :
    P.coeff (z - P.loc (j,i)) = P.a (z (j,P.entry i) - P.mark i) *
      P.product (Other (j,P.entry i)) (P.erase (j,P.entry i) z) := by
  rw [P.factor (j,P.entry i), erase_sub]
  simp [loc]

variable {P} {f : P.Grid → ℝ} (h : P.Placement f)
    {E : Type} [AddCommGroup E] [Module ℝ E]

include h in
theorem move_column (i : Fin m × Fin P.n) (T : ℝ → E) :
    T (f (P.loc i)) + ∑ a, h.packet.c a • T (f (P.loc i) + h.packet.z a) =
      ∑ z, P.coeff (z - P.loc i) • T (f z) := by
  have he : (∑ a, h.packet.c a • T (f (P.loc i) + h.packet.z a)) =
      ∑ y : P.Site, P.coeff y.val • T (f (P.loc i) + f y.val) :=
    Equiv.sum_comp P.enum (fun y : P.Site => P.coeff y.val • T (f (P.loc i) + f y.val))
  rw [he]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.addLeft (P.loc i))]
  simp only [Equiv.coe_addLeft, add_sub_cancel_left]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.optionSubtypeNe (0 : P.Grid)), Fintype.sum_option]
  simp only [Equiv.optionSubtypeNe_none, Equiv.optionSubtypeNe_some, coeff_zero, add_zero, one_smul]
  congr 1
  refine sum_congr rfl fun z _ => ?_
  by_cases hz : P.coeff z.val = 0
  · rw [hz, zero_smul, zero_smul]
  · rw [h.add i _ hz]

theorem group_entries (P : Bank r m) (j : Fin m) (x : Fin P.n → ℝ) (z : P.Grid)
    (V : Fin r → E) :
    ∑ i, ((P.sign (j,i) * x i) * P.coeff (z - P.loc (j,i))) • V (P.entry i) =
      ∑ l, P.full j x l z • V l := by
  simp only [full, row, obs, sum_mul, sum_smul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single (P.entry i)]
  · rw [ite_eq_left rfl, P.coeff_sub]
    simp only [mul_assoc]
  · intro l _ hl
    rw [ite_eq_right hl.symm, zero_mul, zero_smul]
  · simp

include h in
theorem full_synthesis (j : Fin m) (x : Fin P.n → ℝ) (T : ℝ → Fin r → E) :
    (∑ i, (h.packet.sign (j,i) * x i) • (T (h.packet.mark (j,i)) (h.packet.entry i) +
      ∑ a, h.packet.c a • T (h.packet.mark (j,i) + h.packet.z a) (h.packet.entry i))) =
      ∑ l, ∑ z, P.full j x l z • T (f z) l := by
  change (∑ i, (P.sign (j,i) * x i) • (T (f (P.loc (j,i))) (P.entry i) +
    ∑ a, h.packet.c a • T (f (P.loc (j,i)) + h.packet.z a) (P.entry i))) = _
  have he (i : Fin P.n) := move_column h (j,i) (fun v => T v (P.entry i))
  simp_rw [he, Finset.smul_sum, smul_smul]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun z _ => group_entries P j x z (T (f z))

variable (P)

theorem erase_eq_zero_iff (a : Key r m) (z : P.Grid) :
    P.erase a z = 0 ↔ z = Pi.single a (z a) := by
  constructor
  · intro h
    funext b
    by_cases hb : b = a
    · subst b; rw [Pi.single_eq_same]
    rw [Pi.single_eq_of_ne hb]
    exact congrFun h ⟨b,hb⟩
  · intro h
    funext b
    change z b.val = 0
    rw [h, Pi.single_eq_of_ne b.property]

theorem one_axis (a : Key r m) (v : P.G → ℝ) (V : P.Grid → E) :
    (∑ z, (v (z a) * P.product (Other a) (P.erase a z)) • V z) =
      (∑ g, v g • V (Pi.single a g)) + ∑ z, P.leak a v z • V z := by
  let core (z : P.Grid) := if P.erase a z = 0 then v (z a) else 0
  have he : ∑ g, v g • V (Pi.single a g) = ∑ z, core z • V z := by
    refine Fintype.sum_of_injective (fun g => (Pi.single a g : P.Grid)) (Pi.single_injective (M := fun _ => P.G) a)
      _ _ ?_ ?_
    · intro z hz
      have hn : P.erase a z ≠ 0 := fun h =>
        hz ⟨z a, ((P.erase_eq_zero_iff a z).mp h).symm⟩
      simp [core, hn]
    · intro g
      have hz : P.erase a (Pi.single a g) = 0 := (P.erase_eq_zero_iff _ _).mpr
        (by rw [Pi.single_eq_same])
      simp [core, hz]
  rw [he, ← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  by_cases hz : P.erase a z = 0 <;> simp [core, leak, tail, hz]

def errorGrid (w : Fin r → ℝ) (l : Fin r) : P.Grid → ℝ :=
  (P.row j x l 0 - w l) • Pi.single 0 1 + P.leak (j,l) (P.row j x l)

def remainder (w : Fin r → ℝ) (l : Fin r) (z : Option P.Site) : ℝ :=
  P.errorGrid j x w l (Equiv.optionSubtypeNe 0 z)

variable {P}

theorem split_axis (P : Bank r m) (j : Fin m) (x : Fin P.n → ℝ) (w : Fin r → ℝ)
    (l : Fin r) (V : P.Grid → E) :
    ∑ z, P.full j x l z • V z =
      (∑ u : {g : P.G // g ≠ 0}, P.row j x l u.val • V (Pi.single (j,l) u.val)) +
      w l • V 0 + ∑ z, P.errorGrid j x w l z • V z := by
  unfold full
  rw [P.one_axis (j,l) (P.row j x l)]
  conv_lhs => lhs; rw [← Equiv.sum_comp (Equiv.optionSubtypeNe (0 : P.G)), Fintype.sum_option]
  simp only [Equiv.optionSubtypeNe_none, Equiv.optionSubtypeNe_some, Pi.single_zero,
    errorGrid, Pi.add_apply, add_smul, sum_add_distrib]
  have he : ∑ z : P.Grid, ((P.row j x l 0 - w l) • (Pi.single 0 1 : P.Grid → ℝ)) z • V z =
      (P.row j x l 0 - w l) • V 0 := by
    rw [sum_eq_single 0]
    · simp
    · intro z _ hz
      simp [Pi.single_eq_of_ne hz]
    · simp
  rw [he, sub_smul]
  abel

include h in
theorem error_sum (j : Fin m) (x : Fin P.n → ℝ) (w : Fin r → ℝ) (l : Fin r)
    (T : ℝ → Fin r → E) :
    ∑ z, P.errorGrid j x w l z • T (f z) l =
      ∑ z : Option P.Site, P.remainder j x w l z • T (h.packet.place z) l := by
  rw [← Equiv.sum_comp (Equiv.optionSubtypeNe (0 : P.Grid))]
  refine sum_congr rfl fun z _ => ?_
  cases z with
  | none => simp [remainder, h.zero, Packet.place]
  | some z => rfl

include h in
theorem expansion (j : Fin m) (x : Fin P.n → ℝ) (σ : Fin r → ℝ) (d : ℝ)
    (T : ℝ → Fin r → E) :
    (∑ i, (h.packet.sign (j,i) * x i) • (T (h.packet.mark (j,i)) (h.packet.entry i) +
      ∑ a, h.packet.c a • T (h.packet.mark (j,i) + h.packet.z a) (h.packet.entry i))) =
      (∑ z, P.exterior j x z • T (h.packet.site z) (h.packet.tag j z)) +
      d • (∑ l, σ l • T 0 l) +
      (∑ l, ∑ z, P.remainder j x (d • σ) l z • T (h.packet.place z) l) := by
  rw [full_synthesis h]
  have he (l : Fin r) := split_axis P j x (d • σ) l (fun z => T (f z) l)
  have he' : (∑ z, P.exterior j x z • T (h.packet.site z) (h.packet.tag j z)) = _ :=
    P.exterior_sum j x f T
  rw [he']
  simp_rw [he, h.zero, error_sum h j x (d • σ) _ T, sum_add_distrib,
    Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
  rfl

theorem remainder_norm (P : Bank r m) (j : Fin m) (x : Fin P.n → ℝ)
    (w : Fin r → ℝ) (l : Fin r) {p : ℝ} (hp : 1 ≤ p) :
    countNorm p (P.remainder j x w l) ≤ |P.obs j x (l,0) - w l| +
      countNorm p (P.obs j x) * countNorm p (P.tail (Other (j,l))) := by
  have hp0 := zero_lt_one.trans_le hp
  have he := countNorm_reindex p (Equiv.optionSubtypeNe (0 : P.Grid)) (P.errorGrid j x w l)
  change countNorm p (P.remainder j x w l) = _ at he
  rw [he, errorGrid]
  refine (countNorm_add_le hp _ _).trans ?_
  rw [countNorm_smul hp0, Real.norm_eq_abs, countNorm_unit hp0, mul_one, leak_norm]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (countNorm_fiber hp0 (P.obs j x) l) (countNorm_nonneg _ _))

end Bank
end SCSUpdate.Lattice
