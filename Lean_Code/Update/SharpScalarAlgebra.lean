module

public import Lean_Code.Update.SharpScalarDefs

@[expose] public section

/-! Cyclic convolution and parity of the odd-step kernel. -/
noncomputable section
namespace SCSUpdate.SharpModel.Scalar
open SCSUpdate.Lattice
open SCSUpdate.Lattice.Kernel
open Finset
variable {Q H a n w A : ℕ} [NeZero Q]

omit [NeZero Q] in
theorem radius_add (x y : ZMod Q) :
    (x+y).valMinAbs.natAbs ≤ x.valMinAbs.natAbs + y.valMinAbs.natAbs :=
  (ZMod.natAbs_valMinAbs_add_le _ _).trans (Int.natAbs_add_le _ _)

omit [NeZero Q] in
theorem χ_cast (hE : Even Q) (t : ℤ) : χ (t : ZMod Q) = (-1:ℝ)^t := by
  have he : (((t:ZMod Q).valMinAbs - t : ℤ) : ZMod Q) = 0 := by simp
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he
  have hq : Even (Q:ℤ) := by exact_mod_cast hE
  obtain ⟨k,hk⟩ := hd
  have ht : Even ((t:ZMod Q).valMinAbs - t) := by rw [hk]; exact hq.mul_right k
  rw [χ,show (t:ZMod Q).valMinAbs = ((t:ZMod Q).valMinAbs-t) + t by ring,
    zpow_add₀ (by norm_num : (-1:ℝ) ≠ 0), ht.neg_one_zpow, one_mul]

omit [NeZero Q] in
theorem χ_add (hE : Even Q) (x y : ZMod Q) : χ (x+y) = χ x * χ y := by
  have hh := χ_cast (Q := Q) hE (x.valMinAbs+y.valMinAbs)
  rw [Int.cast_add, ZMod.coe_valMinAbs, ZMod.coe_valMinAbs,
    zpow_add₀ (by norm_num : (-1:ℝ) ≠ 0)] at hh
  exact hh

omit [NeZero Q] in
theorem χ_abs (x : ZMod Q) : |χ x| = 1 := by rw [χ,abs_zpow]; simp

omit [NeZero Q] in
theorem χ_zero : χ (0 : ZMod Q) = 1 := by simp [χ]

omit [NeZero Q] in
theorem χ_inv (x : ZMod Q) : χ x * χ x = 1 := by rw [← sq,← sq_abs, χ_abs,one_pow]

omit [NeZero Q] in
theorem avg_comm (t u : ℝ) (H w : ℕ) (x : Arr Q) :
    avg t H (avg u w x) = avg u w (avg t H x) := by
  simp only [avg_apply,map_smul,map_sum]
  rw [← Finset.smul_sum, ← Finset.smul_sum, smul_comm (2*(H:ℝ))⁻¹, Finset.sum_comm]
  congr 2
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  funext k
  simp only [move_apply, sub_sub]
  rw [mul_left_comm,add_comm]

omit [NeZero Q] in
theorem conv_avg_comm (t : ℝ) (H w : ℕ) (x : Arr Q) :
    conv H (avg t w x) = avg t w (conv H x) := by
  rw [conv_apply,conv_apply,map_add,map_sub,avg_comm t 1,avg_comm t (-1)]

omit [NeZero Q] in
theorem conv_move_comm (j : ℤ) (H : ℕ) (x : Arr Q) :
    conv H (move 1 j x) = move 1 j (conv H x) := by
  rw [conv_apply,conv_apply,map_add,map_sub,avg_one_comm,avg_one_comm]

omit [NeZero Q] in
theorem conv_pow_move (j : ℤ) (H a : ℕ) (x : Arr Q) :
    (conv H ^ a) (move 1 j x) = move 1 j ((conv H ^ a) x) := by
  induction a with
  | zero => simp
  | succ a ih => rw [pow_succ',Module.End.mul_apply,Module.End.mul_apply,ih,conv_move_comm]

theorem raw_convolve (H a : ℕ) (x : Arr Q) :
    convolve (raw Q H a) x = (conv (2*H) ^ a) x := by
  let T : Op (ZMod Q) (ZMod Q) := conv (2*H) ^ a
  have hsingle (z t : ZMod Q) : T (Pi.single t 1) z = raw Q H a (z-t) := by
    have hh : Pi.single t (1:ℝ) = move 1 t.valMinAbs (Pi.single 0 1 : Arr Q) := by
      funext y
      simp [move_apply,Pi.single_apply,sub_eq_zero]
    rw [hh]
    unfold T
    rw [conv_pow_move,move_apply,one_zpow,one_mul,ZMod.coe_valMinAbs]
    rfl
  have hdecomp : x = ∑ t, x t • Pi.single t (1:ℝ) := by
    funext z
    simp [Finset.sum_apply,Pi.single_apply]
  change convolve _ _ = T x
  conv_rhs => rw [hdecomp,map_sum]
  funext z
  simp only [convolve, Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,hsingle]

theorem κ_convolve (H a : ℕ) (x : Arr Q) :
    convolve (κ Q H a) x = (raw Q H a 0)⁻¹ • (conv (2*H)^a) x := by
  rw [← raw_convolve]
  funext z
  simp only [κ,convolve,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_left_comm (x _)]

theorem raw_step (H a : ℕ) (z : ZMod Q) :
    raw Q H (a+1) z = ∑ t, raw Q H a t * coeff (2*H) (z-t) := by
  have he : raw Q H (a+1) = conv (2*H) (raw Q H a) := by
    rw [raw,pow_succ',Module.End.mul_apply]; rfl
  have hh := raw_convolve H 1 (raw Q H a)
  rw [pow_one] at hh
  rw [he,← hh]
  simp only [convolve,raw,pow_one,coeff]

theorem coeff_even (hH : 0 < H) (hQ : 4*H < Q) (t : ZMod Q) :
    coeff (2*H) (-t) = coeff (2*H) t := by
  have hh : 2*(2*H) < Q := by omega
  have hp : 0 < 2*H := by positivity
  have he (z : ZMod Q) (hz : coeff (2*H) z ≠ 0) : coeff (2*H) (-z) = coeff (2*H) z := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (coeff_mem hp z hz)
    by_cases h : i = 0
    · subst i
      have hn : offset Q (2*H) 0 ≠ 0 := by
        intro he
        have hmin := offset_val hh 0 hi
        rw [he, ZMod.valMinAbs_eq_zero _ |>.mpr rfl] at hmin
        omega
      have hs : (-1:ℝ)^((0:ℤ) - ↑(2*H)) = 1 := by
        apply Even.neg_one_zpow
        exact ⟨-(H:ℤ),by push_cast; ring⟩
      exact (hz (by
        rw [coeff,conv_apply,Pi.add_apply,Pi.sub_apply,Pi.single_eq_of_ne hn,
          avg_unit hh _ hi,avg_unit hh _ hi,Nat.cast_zero,hs,one_zpow];ring)).elim
    let j := 2*(2*H)-i
    have hj : j ∈ range (2*(2*H)) := by rw [mem_range] at *; unfold j; omega
    have hij : (j:ℤ)-↑(2*H) = -((i:ℤ)-↑(2*H)) := by
      rw [mem_range] at hi
      unfold j; omega
    have hneg : -offset Q (2*H) i = offset Q (2*H) j := by
      unfold offset
      rw [hij,Int.cast_neg]
    have hs : (-1:ℝ)^((j:ℤ)-↑(2*H)) = (-1:ℝ)^((i:ℤ)-↑(2*H)) := by
      rw [hij,zpow_neg]
      apply inv_eq_of_mul_eq_one_right
      rw [← sq,← sq_abs,abs_zpow]
      simp
    rw [hneg]
    simp only [coeff,conv_apply,Pi.add_apply,Pi.sub_apply,avg_unit hh _ hi,avg_unit hh _ hj,
      hs,one_zpow]
    simp [← hneg,Pi.single_apply]
  by_cases ht : coeff (2*H) t = 0
  · by_cases ht' : coeff (2*H) (-t) = 0
    · exact ht'.trans ht.symm
    · simpa using (he (-t) ht').symm
  exact he _ ht


theorem raw_even (hH : 0 < H) (hQ : 4*H < Q) (t : ZMod Q) :
    raw Q H a (-t) = raw Q H a t := by
  induction a generalizing t with
  | zero => simp [raw, Pi.single_apply]
  | succ a ih =>
    rw [raw_step,raw_step,← Equiv.sum_comp (Equiv.neg (ZMod Q))
      (fun z => raw Q H a z * coeff (2*H) (-t-z))]
    exact Finset.sum_congr rfl fun z _ => by
      rw [Equiv.neg_apply,ih, ← neg_sub', coeff_even hH hQ]

theorem raw_support (hH : 0 < H) (hQ : 4*H < Q) (t : ZMod Q)
    (ht : raw Q H a t ≠ 0) : t.valMinAbs.natAbs ≤ a*(2*H) := by
  induction a generalizing t with
  | zero =>
    by_cases h : t = 0
    · simp [h]
    · simp [raw,h] at ht
  | succ a ih =>
    rw [raw_step] at ht
    obtain ⟨z,_,hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
    have hu := ih z (left_ne_zero_of_mul hz)
    have hv := coeff_support (by omega : 2*(2*H) < Q) (by omega) _ (right_ne_zero_of_mul hz)
    have hy := radius_add z (t-z)
    rw [add_sub_cancel] at hy
    rw [Nat.succ_mul]
    exact hy.trans (Nat.add_le_add hu hv)

theorem raw_sign (hE : Even Q) (hH : 0 < H) (hQ : 4*H < Q) (t : ZMod Q) :
    0 ≤ χ t * raw Q H a t := by
  induction a generalizing t with
  | zero =>
    by_cases h : t = 0
    · simp [h, raw, χ_zero]
    · simp [raw,h]
  | succ a ih =>
    rw [raw_step,Finset.mul_sum]
    apply Finset.sum_nonneg
    intro z _
    have ht : χ t = χ z * χ (t-z) := by rw [← χ_add hE,add_sub_cancel]
    rw [ht, mul_mul_mul_comm]
    exact mul_nonneg (ih z) (coeff_sign (by omega : 2*(2*H) < Q) (by omega) _)

theorem raw_anchor (hE : Even Q) (hH : 0 < H) (hQ : 4*H < Q) :
    1 ≤ raw Q H a 0 := by
  induction a with
  | zero => simp [raw]
  | succ a ih =>
    rw [raw_step]
    have hn (z : ZMod Q) : 0 ≤ raw Q H a z * coeff (2*H) (0-z) := by
      have hh := raw_sign (a := a) hE hH hQ z
      have hk : 0 ≤ χ z * coeff (2*H) z :=
        coeff_sign (by omega : 2*(2*H) < Q) (by omega) _
      have h := mul_nonneg hh hk
      rw [mul_mul_mul_comm, χ_inv, one_mul] at h
      rwa [zero_sub,coeff_even hH hQ]
    apply le_trans _ (Finset.single_le_sum (fun z _ => hn z) (Finset.mem_univ 0))
    rwa [sub_zero, coeff_zero (by omega) (by omega),mul_one]

end SCSUpdate.SharpModel.Scalar
