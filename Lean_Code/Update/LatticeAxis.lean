module

public import Lean_Code.Update.LatticeCoarse
public import Lean_Code.Update.LatticeScaleBasic
public import Lean_Code.Update.LatticeBankNorm

@[expose] public section

/-!
# Product kernel and axis approximation

Sizes are chosen with enough slack that a triangle inequality over the k
axes suffices. The small parameter includes the factor k² in this estimate.
-/

noncomputable section
namespace SCSUpdate.Lattice
open Finset Sites

structure Setup (F : Scale) (s ε : ℝ) where
  k : ℕ
  n : ℕ
  a : ℕ
  H : ℕ
  bounds : F.Bounds s ε k n a H
  hs : 1 < s
  small : ε ≤ 1/100

namespace Setup
variable {F : Scale} {s ε p : ℝ} (P : Setup F s ε)

instance : NeZero P.k := ⟨by have := P.bounds.k_ge; omega⟩
instance : NeZero P.n := ⟨P.bounds.n_pos.ne'⟩
instance : NeZero P.a := ⟨P.bounds.a_pos.ne'⟩
instance : NeZero P.H := ⟨P.bounds.H_pos.ne'⟩

abbrev K := ZMod P.k
abbrev X := Site P.n P.a
abbrev Z := Line P.n P.a
abbrev Arms := P.K → P.Z
abbrev Col := P.K × P.X
abbrev Grid := P.K × P.Z

structure Valid (F : Scale) (s p : ℝ) : Prop where
  covers : F.W.covers p
  lower : s ≤ p
  dual : s ≤ Real.conjExponent p

lemma k_one : (1:ℝ) ≤ P.k := by exact_mod_cast NeZero.pos P.k
lemma hN : 2*P.H < size P.n P.a := by
  unfold size
  have := P.bounds.radius
  have := P.bounds.H_pos
  omega

def τ (P : Setup F s ε) : ℝ := 2 * (2 * (P.H : ℝ)) ^ (s⁻¹ - 1)

lemma τ_pos : 0 < P.τ := by
  have := P.bounds.H_pos
  unfold τ
  positivity

lemma kτ : P.k * P.τ ≤ ε := by
  have := P.k_one
  have hn := P.τ_pos
  exact (mul_le_mul_of_nonneg_right (by nlinarith : (P.k : ℝ) ≤ (P.k:ℝ)^2) hn.le).trans
    P.bounds.kernel

lemma τ_le : P.τ ≤ ε := (le_mul_of_one_le_left P.τ_pos.le P.k_one).trans P.kτ
include P in
lemma ε_pos : 0 < ε := P.τ_pos.trans_le P.τ_le
lemma τ_small : P.τ ≤ 1/100 := P.τ_le.trans P.small

def κ : P.Z → ℝ := Kernel.coeff P.H

def φ (z : P.Arms) := ∏ j, P.κ (z j)

lemma κ_zero : P.κ 0 = 1 := Kernel.coeff_zero P.hN P.bounds.H_pos

lemma φ_zero : P.φ 0 = 1 := by simp [φ, κ_zero]

lemma κ_small (hp : s ≤ p) :
    countNorm p (P.κ - Pi.single 0 1) ≤ P.τ :=
  (countNorm_antitone (zero_lt_one.trans P.hs) hp _).trans
    (Kernel.coeff_small P.hs.le P.hN P.bounds.H_pos)

lemma product_small {I : Type} [Fintype I] [DecidableEq I] (hp : s ≤ p)
    (hi : Fintype.card I ≤ P.k) :
    countNorm p (fun z : I → P.Z => if z = 0 then 0 else ∏ i, P.κ (z i)) ≤
      2 * P.k * P.τ := by
  let v (z : I → P.Z) := ∏ i, P.κ (z i)
  have he : v 0 = 1 := by simp [v, κ_zero]
  have hs := P.hs.le.trans hp
  have hp0 := zero_lt_one.trans_le hs
  have hn := P.τ_pos
  have hk := P.k_one
  have h₀ : (P.κ - Pi.single 0 1) = fun i => if i = 0 then 0 else P.κ i := by
    funext i
    by_cases h : i = 0 <;> simp [h, κ_zero]
  have h₁ := Bank.norm_off_zero hp0 P.κ P.κ_zero
  rw [← h₀] at h₁
  have h₂ : countNorm p v = countNorm p P.κ ^ Fintype.card I := by
    simpa only [prod_const, card_univ] using
      countNorm_tensor (I := fun _ : I => P.Z) p (fun _ => P.κ)
  have h₃ := Bank.norm_off_zero hp0 v he
  rw [h₂, ← Real.rpow_natCast_mul (countNorm_nonneg _ _), mul_comm, Real.rpow_mul_natCast
    (countNorm_nonneg _ _), h₁] at h₃
  have ht := Real.rpow_le_self_of_le_one hn.le (P.τ_small.trans (by norm_num)) hs
  have hpow (m : ℕ) (hm : m ≤ P.k) :
      (1 + P.τ ^ p) ^ m ≤ 1 + 2 * m * P.τ ^ p := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hm' : (m:ℝ) ≤ P.k := by exact_mod_cast Nat.le_of_succ_le hm
      have hmt := (mul_le_mul hm' ht (by positivity) (by positivity)).trans (P.kτ.trans P.small)
      rw [pow_succ, Nat.cast_succ]
      refine (mul_le_mul_of_nonneg_right (ih (Nat.le_of_succ_le hm)) (by positivity)).trans ?_
      nlinarith only [mul_le_mul_of_nonneg_right hmt (by positivity : 0 ≤ P.τ ^ p),
        Real.rpow_nonneg hn.le p]
  rw [← Real.rpow_le_rpow_iff (countNorm_nonneg _ _) (by positivity) hp0,
    Real.mul_rpow (by positivity) hn.le]
  have hb := (pow_le_pow_left₀ (add_nonneg zero_le_one (Real.rpow_nonneg (countNorm_nonneg _ _) _))
    (add_le_add_right (Real.rpow_le_rpow (countNorm_nonneg _ _) (P.κ_small hp) hp0.le) 1)
      (Fintype.card I)).trans (hpow _ hi)
  have hc : (2:ℝ) * Fintype.card I ≤ (2 * P.k : ℝ) ^ p := by
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hi) (by norm_num : (0:ℝ) ≤ 2)).trans
      (Real.self_le_rpow_of_one_le (by linarith) hs)
  rw [h₃] at hb
  exact (le_of_add_le_add_left hb).trans (mul_le_mul_of_nonneg_right hc (by positivity))

abbrev Other (j : P.K) := {i : P.K // i ≠ j}

def avoid (j : P.K) (z : P.Arms) : P.Other j → P.Z := fun i => z i

def side (j : P.K) (y : P.Other j → P.Z) := ∏ i, P.κ (y i)

lemma side_zero (j : P.K) : P.side j 0 = 1 := by simp [side, κ_zero]

lemma φ_factor (z : P.Arms) (j : P.K) : P.φ z = P.κ (z j) * P.side j (P.avoid j z) := by
  unfold φ side avoid
  rw [← mul_prod_erase _ _ (mem_univ j)]
  congr 1
  exact prod_subtype _ (fun i => by simp) _

lemma side_small (hp : s ≤ p) (j : P.K) :
    countNorm p (fun y : P.Other j → P.Z => if y = 0 then 0 else P.side j y) ≤
      2 * P.k * P.τ := by
  apply P.product_small hp
  exact (Fintype.card_subtype_le _).trans_eq (ZMod.card _)

lemma side_bound (hp : s ≤ p) (j : P.K) : countNorm p (P.side j) ≤ 2 := by
  have hp0 := (zero_lt_one.trans P.hs).trans_le hp
  let v (y : P.Other j → P.Z) := if y = 0 then 0 else P.side j y
  have he : P.side j = Pi.single 0 1 + v := by
    funext y
    by_cases h : y = 0 <;> simp [h, v, side_zero]
  rw [he]
  refine (countNorm_add_le (P.hs.le.trans hp) _ _).trans ?_
  rw [countNorm_unit hp0]
  have hv : countNorm p v ≤ 2 * P.k * P.τ := P.side_small hp j
  linarith only [hv, P.kτ, P.small]

def branch (j : P.K) : Op P.Z P.Arms where
  toFun x z := x (z j) * P.side j (P.avoid j z)
  map_add' x y := by funext z; simp [add_mul]
  map_smul' t x := by funext z; simp [mul_assoc]

lemma branch_bound (hp : s ≤ p) (j : P.K) (x : P.Z → ℝ) :
    countNorm p (P.branch j x) ≤ 2 * countNorm p x := by
  have he : countNorm p (P.branch j x) = countNorm p x * countNorm p (P.side j) :=
    (countNorm_reindex p (Equiv.piSplitAt j (fun _ => P.Z))
      (fun z => x z.1 * P.side j z.2)).trans (countNorm_pure p x (P.side j))
  rw [he, mul_comm]
  exact mul_le_mul_of_nonneg_right (P.side_bound hp j) (countNorm_nonneg _ _)

def Q : Op P.Col P.Arms where
  toFun x := ∑ j : P.K, P.branch j (Kernel.conv P.H (put (fun i => x (j,i))))
  map_add' x y := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rw [← map_add, ← map_add, ← map_add]
    rfl
  map_smul' t x := by
    rw [Finset.smul_sum]
    apply sum_congr rfl
    intro j _
    rw [← map_smul, ← map_smul, ← map_smul]
    rfl

lemma Q_apply (x : P.Col → ℝ) :
    P.Q x = ∑ j : P.K, P.branch j (Kernel.conv P.H (put (fun i => x (j,i)))) := rfl

lemma Q_single (i : P.Col) (z : P.Arms) :
    P.Q (Pi.single i 1) z = P.φ (z - Pi.single i.1 (position i.2)) := by
  rw [P.Q_apply, sum_eq_single i.1]
  · have he : (fun t => (Pi.single i 1 : P.Col → ℝ) (i.1,t)) = Pi.single i.2 1 := by
      funext t
      simp [Pi.single_apply, Prod.ext_iff]
    have hu : P.avoid i.1 (z - Pi.single i.1 (position i.2)) = P.avoid i.1 z := by
      funext j
      simp [avoid, Pi.single_eq_of_ne j.property]
    rw [he, put, push_single, φ_factor _ _ i.1, hu, Pi.sub_apply, Pi.single_eq_same]
    exact congrArg (· * _) (Kernel.conv_single P.H (position i.2) (z i.1))
  · intro j _ hj
    have he : (fun t => (Pi.single i 1 : P.Col → ℝ) (j,t)) = 0 := by
      funext t
      simp [Prod.ext_iff, hj]
    rw [he, map_zero, map_zero, map_zero]
  · simp

def fill : Op P.K P.Col where
  toFun c i := c i.1 * profile i.2
  map_add' x y := by funext i; simp [add_mul]
  map_smul' t x := by funext i; simp [mul_assoc]

lemma branch_κ (j : P.K) : P.branch j P.κ = P.φ :=
  funext fun z => (P.φ_factor z j).symm

lemma Q_fill (hp : Valid F s p) (c : P.K → ℝ) :
    countNorm p (P.Q (P.fill c) + (∑ j, c j) • P.φ) ≤ 2 * ε * countNorm p c := by
  have hp0 := F.W.pos hp.covers
  have hp1 := F.W.one_lt hp.covers
  have he (j : P.K) :
      P.branch j (Kernel.conv P.H (put (fun i => P.fill c (j,i)))) + c j • P.φ =
      c j • P.branch j (Kernel.conv P.H bar) := by
    change P.branch j (Kernel.conv P.H (put (c j • profile))) + _ = _
    rw [map_smul, put_profile, map_smul, map_sub, map_smul, map_sub]
    change c j • (_ - P.branch j P.κ) + _ = _
    rw [P.branch_κ, smul_sub, sub_add_cancel]
  let M := 2 * ((P.H:ℝ) / P.n) * Scale.P P.n P.a p
  have hM : 0 ≤ M := by unfold M Scale.P; positivity
  have hbar : countNorm p (Kernel.conv P.H (bar : P.Z → ℝ)) ≤ M := by
    simpa only [M, Scale.P, mul_assoc] using bar_flat hp1.le P.hN P.bounds.H_pos
  rw [Q_apply, sum_smul, ← sum_add_distrib]
  simp_rw [he]
  refine (countNorm_sum_le hp1.le _ _).trans ?_
  calc
    _ ≤ ∑ _j : P.K, countNorm p c * (2 * M) := by
      apply sum_le_sum
      intro j _
      rw [countNorm_smul hp0]
      exact mul_le_mul (point_le_countNorm hp0 c j)
        ((P.branch_bound hp.lower j _).trans (mul_le_mul_of_nonneg_left hbar (by positivity)))
        (countNorm_nonneg _ _) (countNorm_nonneg _ _)
    _ = 2 * ((P.k:ℝ) * M) * countNorm p c := by
      rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (P.bounds.flat p hp.covers) (by positivity)) (countNorm_nonneg _ _)

end Setup
end SCSUpdate.Lattice
