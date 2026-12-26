module

public import Lean_Code.ShowcaseProofs.D.CyclicBoundaryMatrix

@[expose] public section

/-! Indexing the periodized boundary commutator by total shift or by copy. -/

noncomputable section

open Finset

namespace ShowcaseProofs.D

variable {N : ℕ} [NeZero N]

/-- A point in a nonpositive copy of the manuscript's interval of
representatives. -/
def cycleCopy (y : ZMod N) (m : ℕ) : ℤ :=
  cycleRep y - (m : ℤ) * (N : ℤ)

/-- Total shift and the lifted column are two parametrizations of the
integer points at or to the left of the specified row. -/
def cycleShiftIndex (x : ZMod N) :
    {ym : ZMod N × ℕ // cycleCopy ym.1 ym.2 ≤ cycleRep x} ≃ ℕ :=
  Equiv.ofBijective (fun ym => (cycleRep x - cycleCopy ym.val.1 ym.val.2).toNat) (by
    have hN : 0 < (N : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    constructor
    · intro u v huv
      apply Subtype.ext
      have hu := u.property
      have hv := v.property
      have hcopy : cycleCopy u.val.1 u.val.2 = cycleCopy v.val.1 v.val.2 := by
        change (cycleRep x - cycleCopy u.val.1 u.val.2).toNat =
          (cycleRep x - cycleCopy v.val.1 v.val.2).toNat at huv
        omega
      have hmod (y : ZMod N) (m : ℕ) : (↑(cycleCopy y m - 1) : ZMod N) = y := by
        simp [cycleCopy, cycleRep, ZMod.natCast_zmod_val]
      have hval : u.val.1 = v.val.1 := by rw [← hmod u.val.1 u.val.2, hcopy, hmod]
      apply Prod.ext hval
      unfold cycleCopy at hcopy
      rw [hval] at hcopy
      have hmul : (u.val.2 : ℤ) * (N : ℤ) = (v.val.2 : ℤ) * (N : ℤ) := by omega
      have := mul_right_cancel₀ hN.ne' hmul
      exact_mod_cast this
    · intro n
      let k : ℤ := (x.val : ℤ) - (n : ℤ)
      let t : ℤ := k / (N : ℤ)
      let y : ZMod N := (k : ZMod N)
      have hx : (x.val : ℤ) < (N : ℤ) := by exact_mod_cast x.val_lt
      have hk : k < (N : ℤ) := by dsimp [k]; omega
      have ht' : t < 1 := (Int.ediv_lt_iff_lt_mul hN).mpr (by simpa using hk)
      have ht : t ≤ 0 := by omega
      let m := (-t).toNat
      have hm : (m : ℤ) = -t := Int.toNat_of_nonneg (by omega)
      have hy : (y.val : ℤ) = k % (N : ℤ) := ZMod.val_intCast k
      have hdecomp := Int.emod_add_mul_ediv k (N : ℤ)
      have hcopy : cycleCopy y m = cycleRep x - (n : ℤ) := by
        unfold cycleCopy cycleRep
        rw [hm, hy, neg_mul, sub_neg_eq_add, mul_comm t]
        dsimp only [t]
        dsimp [k] at hdecomp ⊢
        omega
      refine ⟨⟨(y, m), by rw [hcopy]; omega⟩, ?_⟩
      change (cycleRep x - cycleCopy y m).toNat = n
      rw [hcopy]
      omega)

theorem cycleShiftIndex_cast {x : ZMod N}
    (ym : {ym : ZMod N × ℕ // cycleCopy ym.1 ym.2 ≤ cycleRep x}) :
    (cycleShiftIndex x ym : ℤ) = cycleRep x - cycleCopy ym.val.1 ym.val.2 :=
  Int.toNat_of_nonneg (sub_nonneg.mpr ym.property)

theorem cycleShiftIndex_column {x : ZMod N}
    (ym : {ym : ZMod N × ℕ // cycleCopy ym.1 ym.2 ≤ cycleRep x}) :
    x - (cycleShiftIndex x ym : ZMod N) = ym.val.1 := by
  have he := congrArg (fun z : ℤ => (z : ZMod N)) (cycleShiftIndex_cast ym)
  push_cast at he
  simpa [cycleCopy, cycleRep, ZMod.natCast_zmod_val] using congrArg (fun z : ZMod N => x - z) he

theorem cycleShiftIndex_copy_le {x : ZMod N}
    (ym : {ym : ZMod N × ℕ // cycleCopy ym.1 ym.2 ≤ cycleRep x}) :
    ym.val.2 ≤ cycleShiftIndex x ym := by
  have hmul : (ym.val.2 : ℤ) ≤ (ym.val.2 : ℤ) * (N : ℤ) := by
    have hN : 1 ≤ (N : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hN (Int.natCast_nonneg ym.val.2)
  have hN : (0 : ℤ) < (N : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hx := cycleRep_one_le x
  have hy := cycleRep_le ym.val.1
  have hn := cycleShiftIndex_cast ym
  by_contra! h
  have hextra := mul_le_mul_of_nonneg_right
    (show (cycleShiftIndex x ym : ℤ) + 1 ≤ (ym.val.2 : ℤ) by omega) hN.le
  rw [add_mul, one_mul] at hextra
  have hnn : (cycleShiftIndex x ym : ℤ) ≤ (cycleShiftIndex x ym : ℤ) * (N : ℤ) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (show 1 ≤ (N : ℤ) by omega)
      (Int.natCast_nonneg (cycleShiftIndex x ym))
  dsimp only [cycleCopy] at hn
  omega

end ShowcaseProofs.D
