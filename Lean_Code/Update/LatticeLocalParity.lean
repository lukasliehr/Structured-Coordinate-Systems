module

public import Lean_Code.Update.LatticeLocalMean

@[expose] public section

/-! The unsigned envelope of the difference channel is the sum of two
neighboring translates of the absolute kernel. On a filled profile the
alternating signs turn this sum into a first difference. -/

noncomputable section
namespace SCSUpdate.Lattice
open Finset Sites ShowcaseProofs.D
namespace Local
variable {n a : ℕ} [NeZero n] [NeZero a]

def bitSign (i : ZMod 2) : ℝ := (-1:ℝ)^i.val

theorem bit_unit (i : ZMod 2) : |bitSign i| = 1 := by simp [bitSign]
theorem bit_step (i : ZMod 2) : bitSign (i-1) = -bitSign i := by
  have he : i = 0 ∨ i = 1 := by revert i; decide
  have h0 : bitSign 0 = 1 := rfl
  have h1 : bitSign 1 = -1 := by change (-1:ℝ)^(1:ℕ) = _; rw [pow_one]
  rcases he with rfl | rfl
  · rw [show (0:ZMod 2)-1 = 1 by decide,h0,h1]
  · rw [sub_self,h0,h1,neg_neg]

def modTwo (n a : ℕ) : Line n a →+* ZMod 2 :=
  ZMod.castHom (show 2 ∣ size n a from dvd_mul_of_dvd_left (by decide : 2 ∣ 8) _) _

def altSign (x : Line n a) : ℝ := -bitSign (modTwo n a x)

omit [NeZero n] [NeZero a] in
theorem altSign_step (x : Line n a) : altSign (x-1) = -altSign x := by
  rw [altSign, map_sub, map_one, bit_step, altSign]

omit [NeZero n] [NeZero a] in
theorem altSign_unit (x : Line n a) : |altSign x| = 1 := by
  rw [altSign,abs_neg,bit_unit]

theorem index_bit (t : Site n a) : (index t : ZMod 2) = t.2.2 := by
  have he : (withinEquiv a t.2).val = t.2.2.val + 2 * t.2.1.val :=
    finProdFinEquiv_apply_val _
  have h2 : (2:ZMod 2) = 0 := by decide
  rw [index_formula,he,width]
  push_cast
  rw [h2,zero_mul,mul_zero,zero_mul,add_zero,add_zero,ZMod.natCast_zmod_val]

theorem position_bit (t : Site n a) : modTwo n a (position t) = t.2.2 - 1 := by
  rw [position,map_intCast,digit]
  have hneg : ∀ i : ZMod 2, -i = i := by decide
  split_ifs <;> push_cast <;> rw [index_bit] <;> simp [hneg,sub_eq_add_neg]

theorem alt_position (t : Site n a) : altSign (position t) = parity t := by
  rw [altSign,position_bit,bit_step,neg_neg]
  rfl

theorem put_parity :
    put (fun i : Site n a => profile i * parity i) =
      fun z => altSign z * put profile z := by
  funext z
  by_cases h : ∃ t, position (n := n) (a := a) t = z
  · obtain ⟨t,rfl⟩ := h
    rw [put,push_apply position_inj,push_apply position_inj,alt_position,mul_comm]
  · rw [put,push_zero h,push_zero h,mul_zero]

def nextSum (x : Line n a → ℝ) (z : Line n a) := x z + x (z-1)

theorem alt_norm (p : ℝ) (x : Line n a → ℝ) :
    countNorm p (fun z => altSign z * x z) = countNorm p x := by
  simp only [countNorm,norm_mul,Real.norm_eq_abs,altSign_unit,one_mul]

theorem alt_difference (p : ℝ) :
    countNorm p (nextSum (put (fun i : Site n a => profile i * parity i))) =
      countNorm p (put profile - Kernel.move 1 1 (put (profile (n:=n) (a:=a)))) := by
  rw [put_parity, ← alt_norm p (put profile - Kernel.move 1 1 (put (profile (n:=n) (a:=a))))]
  congr 1
  funext z
  simp only [nextSum, altSign_step, Pi.sub_apply, Kernel.move_apply, one_zpow, one_mul, Int.cast_one]
  ring

variable {F : Scale} {s ε p : ℝ} (P : Setup F s ε)
theorem pair_profile (hp : Setup.Valid F s p) :
    countNorm p (nextSum (put (fun i : P.X => profile i * parity i))) ≤ 3 := by
  have hp1 := P.hs.trans_le hp.lower
  have hp0 := F.W.pos hp.covers
  have hH : (1:ℝ) ≤ P.H := by exact_mod_cast P.bounds.H_pos
  have hmv := bar_move hp0 P.hN 1 (by simpa using hH)
  have he : ((P.H:ℝ) / P.n) * (size P.n P.a : ℝ) ^ p⁻¹ ≤ 1 := by
    have hh := P.bounds.flat p hp.covers
    have hx : 0 ≤ (2 * ((P.H:ℝ) / P.n) * Scale.P P.n P.a p) := by
      unfold Scale.P
      positivity
    have h := (le_mul_of_one_le_left hx P.k_one).trans (hh.trans P.small)
    unfold Scale.P at h
    linarith
  let d : P.Z → ℝ := Pi.single 0 1
  have hd : countNorm p (Kernel.move 1 1 d - d) ≤ 2 := by
    refine (countNorm_sub_le hp1.le _ _).trans ?_
    rw [Kernel.move_norm hp0 (by norm_num : |(1:ℝ)| = 1), show countNorm p d = _ from countNorm_unit hp0 0]
    norm_num
  have hsplit : (put (profile (n:=P.n) (a:=P.a))) - Kernel.move 1 1 (put profile) =
      (Kernel.move 1 1 d - d) - (Kernel.move 1 1 bar - bar) := by
    rw [put_profile,map_sub]
    unfold d
    abel
  rw [alt_difference,hsplit]
  exact (countNorm_sub_le hp1.le _ _).trans ((add_le_add hd (hmv.trans he)).trans_eq (by norm_num))

end Local
end SCSUpdate.Lattice
