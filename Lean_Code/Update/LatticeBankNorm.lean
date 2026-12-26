module

public import Lean_Code.Update.LatticeBankLayout

@[expose] public section

/-! Exact power cost of the product kernel off its origin. A punctured
subproduct with any one active position removed costs at most this much. -/
noncomputable section
set_option autoImplicit false

open Finset
open scoped ENNReal Topology
namespace SCSUpdate.Lattice
open Density Channels
open Classical

variable {r m : ℕ}

namespace Bank

theorem norm_off_zero {I : Type} [Fintype I] [Zero I] [DecidableEq I]
    {p : ℝ} (hp : 0 < p) (a : I → ℝ) (ha : a 0 = 1) :
    countNorm p a ^ p = 1 + countNorm p (fun i => if i = 0 then 0 else a i) ^ p := by
  rw [countNorm_rpow hp, countNorm_rpow hp]
  let e := Equiv.optionSubtypeNe (0 : I)
  rw [← Equiv.sum_comp e, Fintype.sum_option]
  conv_rhs => rhs; rw [← Equiv.sum_comp e, Fintype.sum_option]
  simp [e, ha, Real.zero_rpow hp.ne']
  exact sum_congr rfl fun z _ => by rw [ite_eq_right z.property]

variable (P : Bank r m) (I : Type) [Fintype I] [DecidableEq I]

def product (z : I → P.G) := ∏ i, P.a (z i)
def tail (z : I → P.G) := if z = 0 then 0 else P.product I z

omit [DecidableEq I] in
@[simp] theorem product_zero : P.product I 0 = 1 := by simp [product, P.h0]

theorem product_norm {p : ℝ} (hp : 0 < p) : countNorm p (P.product I) ^ p =
    (1 + countNorm p P.off ^ p) ^ Fintype.card I := by
  have he : countNorm p P.a ^ p = 1 + countNorm p P.off ^ p :=
    norm_off_zero hp P.a P.h0
  have hh : countNorm p (P.product I) = ∏ _ : I, countNorm p P.a :=
    countNorm_tensor (I := fun _ : I => P.G) p (fun _ => P.a)
  rw [hh, ← he, prod_const, card_univ]
  exact Real.rpow_natCast_mul (countNorm_nonneg _ _) _ _ |>.symm.trans
    (by rw [mul_comm, Real.rpow_mul_natCast (countNorm_nonneg _ _)])

theorem tail_norm {p : ℝ} (hp : 0 < p) : countNorm p (P.tail I) ^ p =
    (1 + countNorm p P.off ^ p) ^ Fintype.card I - 1 := by
  have he : countNorm p (P.product I) ^ p = 1 + countNorm p (P.tail I) ^ p :=
    norm_off_zero hp (P.product I) (P.product_zero I)
  rw [P.product_norm I hp] at he
  linarith

theorem coeff_cost {s : ℝ} (hs : 0 < s) {f : P.Grid → ℝ} (h : P.Placement f) :
    (∑ i, h.packet.c i ^ s) =
      (1 + countNorm s P.off ^ s) ^ Fintype.card (Key r m) - 1 := by
  have he : (∑ i, h.packet.c i ^ s) = ∑ z : P.Site, P.coeff z.val ^ s :=
    Equiv.sum_comp P.enum (fun z : P.Site => P.coeff z.val ^ s)
  rw [he, ← P.tail_norm (Key r m) hs, countNorm_rpow hs,
    ← Equiv.sum_comp (Equiv.optionSubtypeNe (0 : P.Grid)), Fintype.sum_option]
  simp only [Equiv.optionSubtypeNe_none, Equiv.optionSubtypeNe_some, tail, ite_true,
    norm_zero, Real.zero_rpow hs.ne', zero_add]
  refine sum_congr rfl fun z _ => ?_
  change P.coeff z.val ^ s = ‖P.tail (Key r m) z.val‖ ^ s
  rw [tail, ite_eq_right z.property]
  exact congrArg (fun t : ℝ => t^s) (Real.norm_of_nonneg (P.coeff_nonneg z.val)).symm

theorem tail_le {s p t : ℝ} (hs : 0 < s) (hsp : s ≤ p)
    (hI : Fintype.card I ≤ Fintype.card (Key r m)) (ht : 0 ≤ t)
    (hb : (1 + countNorm s P.off ^ s) ^ Fintype.card (Key r m) - 1 ≤ t^s) :
    countNorm p (P.tail I) ≤ t := by
  refine (countNorm_antitone hs hsp _).trans ?_
  rw [← Real.rpow_le_rpow_iff (countNorm_nonneg _ _) ht hs, P.tail_norm _ hs]
  apply le_trans _ hb
  exact sub_le_sub (pow_le_pow_right₀ (le_add_of_nonneg_right
    (Real.rpow_nonneg (countNorm_nonneg _ _) _)) hI) le_rfl

abbrev Other (a : Key r m) := {i : Key r m // i ≠ a}

def erase (a : Key r m) (z : P.Grid) : Other a → P.G := fun i => z i.val

theorem factor (a : Key r m) (z : P.Grid) :
    P.coeff z = P.a (z a) * P.product (Other a) (P.erase a z) := by
  unfold coeff product erase
  rw [← mul_prod_erase _ _ (mem_univ a)]
  congr 1
  exact Finset.prod_subtype _ (fun i => by simp) _

def leak (a : Key r m) (v : P.G → ℝ) (z : P.Grid) : ℝ :=
  v (z a) * P.tail (Other a) (P.erase a z)

theorem leak_norm (p : ℝ) (a : Key r m) (v : P.G → ℝ) :
    countNorm p (P.leak a v) = countNorm p v * countNorm p (P.tail (Other a)) := by
  let e := Equiv.piSplitAt a (fun _ => P.G)
  let u := fun y : P.G × (Other a → P.G) => v y.1 * P.tail (Other a) y.2
  exact (countNorm_reindex p e u).trans (countNorm_pure p v (P.tail (Other a)))

end Bank
end SCSUpdate.Lattice
