module

public import Lean_Code.Update.LatticeTensor

@[expose] public section

/-!
# An odd-step convolution kernel

Let A be the uniform average over the 2H successive shifts from -H to H-1,
and R the alternating average on the same interval. We take K = I - A + R.
Its nontrivial coefficients are negative on odd steps, with zero even steps.

The averaging estimate gives ‖R-R²‖ ≤ 1. Thus (I-R/2)(I+R) differs from the
identity by at most 1/2, giving a uniform inverse without a Fourier series.
-/

noncomputable section
namespace SCSUpdate.Lattice
open Finset

section Inverse
variable {I : Type} [Fintype I] {p C : ℝ}

lemma inverse_of_lower (hp : 0 < p) (A : Op I I)
    (h : ∀ x, countNorm p x ≤ C * countNorm p (A x)) :
    ∃ B : Op I I, (∀ x, B (A x) = x) ∧ (∀ x, countNorm p (B x) ≤ C * countNorm p x) := by
  have hi : Function.Injective A := by
    refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
    intro x hx
    have hc := h x
    rw [hx, countNorm_zero hp, mul_zero] at hc
    exact funext fun i => norm_le_zero_iff.mp ((point_le_countNorm hp x i).trans hc)
  let e := LinearEquiv.ofBijective A ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
  refine ⟨e.symm.toLinearMap, e.symm_apply_apply, ?_⟩
  intro x
  have he : A (e.symm x) = x := e.apply_symm_apply x
  have hx := h (e.symm x)
  rw [he] at hx
  exact hx

end Inverse

namespace Kernel
variable {N : ℕ} [NeZero N] {H : ℕ} {p t : ℝ}

def move (t : ℝ) (i : ℤ) : Op (ZMod N) (ZMod N) :=
  t ^ i • LinearMap.funLeft ℝ ℝ (fun j => j - (i : ZMod N))

omit [NeZero N] in
lemma move_apply (t : ℝ) (i : ℤ) (x : ZMod N → ℝ) (j : ZMod N) :
    move t i x j = t ^ i * x (j - i) := rfl

omit [NeZero N] in
lemma move_add (ht : |t| = 1) (i j : ℤ) (x : ZMod N → ℝ) :
    move t i (move t j x) = move t (i+j) x := by
  have hn : t ≠ 0 := by intro h; simp [h] at ht
  funext k
  rw [move_apply, move_apply, move_apply, Int.cast_add, sub_sub,
    zpow_add₀ hn, mul_assoc]

omit [NeZero N] in
lemma move_zero (t : ℝ) (x : ZMod N → ℝ) : move t 0 x = x := by
  funext j
  simp [move_apply]

lemma move_norm (hp : 0 < p) (ht : |t| = 1) (i : ℤ) (x : ZMod N → ℝ) :
    countNorm p (move t i x) = countNorm p x := by
  change countNorm p ((t ^ i) • (fun j => x (j - (i : ZMod N)))) = _
  rw [countNorm_smul hp, Real.norm_eq_abs, abs_zpow, ht, one_zpow, one_mul]
  exact countNorm_reindex p (Equiv.subRight (i : ZMod N)) x

def avg (t : ℝ) (H : ℕ) : Op (ZMod N) (ZMod N) :=
  (2 * (H : ℝ))⁻¹ • ∑ i ∈ range (2 * H), move t ((i : ℤ) - H)

omit [NeZero N] in
lemma avg_apply (t : ℝ) (H : ℕ) (x : ZMod N → ℝ) :
    avg t H x = (2 * (H : ℝ))⁻¹ • ∑ i ∈ range (2 * H), move t ((i : ℤ) - H) x := by
  rw [avg, LinearMap.smul_apply, LinearMap.sum_apply]

lemma avg_norm (hp : 1 ≤ p) (ht : |t| = 1) (hH : 0 < H) (x : ZMod N → ℝ) :
    countNorm p (avg t H x) ≤ countNorm p x := by
  have hp0 := zero_lt_one.trans_le hp
  rw [avg_apply, countNorm_smul hp0, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (countNorm_sum_le hp _ _) (by positivity)).trans_eq ?_
  simp only [move_norm hp0 ht, sum_const, card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  exact inv_mul_cancel_left₀ (by positivity) _

lemma avg_step (hp : 1 ≤ p) (ht : |t| = 1) (hH : 0 < H) (x : ZMod N → ℝ) :
    countNorm p (move t 1 (avg t H x) - avg t H x) ≤ (H : ℝ)⁻¹ * countNorm p x := by
  let f (i : ℕ) := move t ((i : ℤ) - H) x
  have he (i : ℕ) : move t 1 (f i) = f (i+1) := by
    unfold f
    rw [move_add ht, Nat.cast_add, Nat.cast_one, show 1 + ((i : ℤ) - H) = i + 1 - H by ring]
  have hp0 := zero_lt_one.trans_le hp
  rw [avg_apply]
  change countNorm p (move t 1 ((2 * (H:ℝ))⁻¹ • ∑ i ∈ range (2*H), f i) - _) ≤ _
  rw [map_smul, map_sum, ← smul_sub, ← sum_sub_distrib]
  simp only [he]
  rw [sum_range_sub, countNorm_smul hp0, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (countNorm_sub_le hp _ _) (by positivity)).trans_eq ?_
  simp only [f, move_norm hp0 ht]
  ring

lemma avg_move (hp : 1 ≤ p) (ht : |t| = 1) (hH : 0 < H) (x : ZMod N → ℝ) (i : ℤ) :
    countNorm p (move t i (avg t H x) - avg t H x) ≤
      |(i : ℝ)| * (H : ℝ)⁻¹ * countNorm p x := by
  let y := avg t H x
  have hp0 := zero_lt_one.trans_le hp
  have hn (n : ℕ) :
      countNorm p (move t (n : ℤ) y - y) ≤ (n : ℝ) * (H : ℝ)⁻¹ * countNorm p x := by
    induction n with
    | zero => simp [move_zero, countNorm_zero hp0]
    | succ n ih =>
      have he : move t ((n+1 : ℕ) : ℤ) y - y =
          move t (n : ℤ) (move t 1 y - y) + (move t (n : ℤ) y - y) := by
        rw [map_sub, move_add ht, Nat.cast_add, Nat.cast_one, sub_add_sub_cancel]
      rw [he]
      refine (countNorm_add_le hp _ _).trans ?_
      rw [move_norm hp0 ht, Nat.cast_succ]
      exact (add_le_add (avg_step hp ht hH x) ih).trans_eq (by ring)
  obtain ⟨n, rfl | rfl⟩ : ∃ n : ℕ, i = (n : ℤ) ∨ i = -(n : ℤ) := by
    exact ⟨i.natAbs, by omega⟩
  · simpa only [Int.cast_natCast, Nat.abs_cast] using hn n
  · rw [← move_norm hp0 ht (n : ℤ), map_sub, move_add ht, add_neg_cancel, move_zero,
      ← neg_sub, countNorm_neg, Int.cast_neg, abs_neg, Int.cast_natCast, Nat.abs_cast]
    exact hn n

lemma avg_close (hp : 1 ≤ p) (hH : 0 < H) (x y : ZMod N → ℝ) {C : ℝ}
    (h : ∀ i : ℤ, |(i : ℝ)| ≤ H → countNorm p (move t i x - y) ≤ C) :
    countNorm p (avg t H x - y) ≤ C := by
  have hp0 := zero_lt_one.trans_le hp
  have he : avg t H x - y = (2 * (H:ℝ))⁻¹ •
      ∑ i ∈ range (2 * H), (move t ((i : ℤ) - H) x - y) := by
    rw [sum_sub_distrib, smul_sub, avg_apply, sum_const, card_range, ← Nat.cast_smul_eq_nsmul ℝ,
      Nat.cast_mul, Nat.cast_ofNat, inv_smul_smul₀ (by positivity)]
  rw [he, countNorm_smul hp0, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (countNorm_sum_le hp _ _) (by positivity)).trans ?_
  have hi (i : ℕ) (hi : i ∈ range (2 * H)) : |(((i : ℤ) - H : ℤ) : ℝ)| ≤ H := by
    rw [mem_range] at hi
    exact_mod_cast (show |(i : ℤ) - H| ≤ H by rw [abs_le]; omega)
  refine (mul_le_mul_of_nonneg_left (sum_le_card_nsmul _ _ C (fun i h' => h _ (hi i h')))
    (by positivity)).trans_eq ?_
  rw [card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat, inv_mul_cancel_left₀ (by positivity)]

lemma avg_square (hp : 1 ≤ p) (ht : |t| = 1) (hH : 0 < H) (x : ZMod N → ℝ) :
    countNorm p (avg t H (avg t H x) - avg t H x) ≤ countNorm p x := by
  apply avg_close hp hH
  intro i hi
  refine (avg_move hp ht hH x i).trans ?_
  exact mul_le_of_le_one_left (countNorm_nonneg _ _) ((mul_le_mul_of_nonneg_right hi
    (by positivity : 0 ≤ (H:ℝ)⁻¹)).trans_eq (mul_inv_cancel₀ (by positivity)))

lemma avg_inverse (hp : 1 ≤ p) (ht : |t| = 1) (hH : 0 < H) :
    ∃ B : Op (ZMod N) (ZMod N), (∀ x, B (x + avg t H x) = x) ∧
      (∀ x, countNorm p (B x) ≤ 3 * countNorm p x) := by
  have hp0 := zero_lt_one.trans_le hp
  refine inverse_of_lower hp0 (C := 3) (LinearMap.id + avg (N := N) t H) ?_
  intro x
  let R : Op (ZMod N) (ZMod N) := avg t H
  let y := x + R x
  have he : x = (y - (1/2:ℝ) • R y) + (1/2:ℝ) • (R (R x) - R x) := by
    dsimp [y]
    rw [map_add]
    module
  change countNorm p x ≤ 3 * countNorm p y
  have hi := ((congrArg (countNorm p) he).le.trans (countNorm_add_le hp _ _)).trans
    (add_le_add_left (countNorm_sub_le hp _ _) _)
  rw [countNorm_smul hp0, countNorm_smul hp0,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)] at hi
  change countNorm p x ≤ countNorm p y + 1 / 2 * countNorm p (avg t H y) +
    1 / 2 * countNorm p (avg t H (avg t H x) - avg t H x) at hi
  linarith only [hi, avg_norm hp ht hH y, avg_square hp ht hH x]
omit [NeZero N] in
lemma avg_one_comm (t : ℝ) (H : ℕ) (j : ℤ) (x : ZMod N → ℝ) :
    avg t H (move 1 j x) = move 1 j (avg t H x) := by
  rw [avg_apply, avg_apply, map_smul, map_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  funext k
  simp only [move_apply, one_zpow, one_mul, sub_sub]
  rw [add_comm _ (j : ZMod N)]

lemma avg_diff (hp : 1 ≤ p) (ht : |t| = 1) (hH : 0 < H) (x : ZMod N → ℝ)
    {C : ℝ} (h : ∀ i : ℤ, |(i : ℝ)| ≤ H → countNorm p (move 1 i x - x) ≤ C) :
    countNorm p (avg t H x -
      ((2 * (H:ℝ))⁻¹ * ∑ i ∈ range (2 * H), t ^ ((i:ℤ)-H)) • x) ≤ C := by
  have hp0 := zero_lt_one.trans_le hp
  rw [avg_apply, mul_smul, sum_smul, ← smul_sub, ← sum_sub_distrib,
    countNorm_smul hp0, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (countNorm_sum_le hp _ _) (by positivity)).trans ?_
  have hi (i : ℕ) (hi : i ∈ range (2 * H)) : |(((i : ℤ) - H : ℤ) : ℝ)| ≤ H := by
    rw [mem_range] at hi
    exact_mod_cast (show |(i : ℤ) - H| ≤ H by rw [abs_le]; omega)
  have he (j : ℤ) : move t j x = t ^ j • move 1 j x := by
    funext u
    simp [move_apply]
  refine (mul_le_mul_of_nonneg_left (sum_le_card_nsmul _ _ C (fun i h' => ?_))
    (by positivity)).trans_eq ?_
  · rw [he, ← smul_sub, countNorm_smul hp0, Real.norm_eq_abs, abs_zpow, ht, one_zpow,
      one_mul]
    exact h _ (hi i h')
  · rw [card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat, inv_mul_cancel_left₀ (by positivity)]

def conv (H : ℕ) : Op (ZMod N) (ZMod N) := LinearMap.id - avg 1 H + avg (-1) H

omit [NeZero N] in
lemma conv_apply (H : ℕ) (x : ZMod N → ℝ) :
    conv H x = (x - avg 1 H x) + avg (-1) H x := rfl

lemma conv_bound (hp : 1 ≤ p) (hH : 0 < H) (x : ZMod N → ℝ) :
    countNorm p (conv H x) ≤ 3 * countNorm p x := by
  rw [conv_apply]
  refine (countNorm_add_le hp _ _).trans ((add_le_add_left (countNorm_sub_le hp _ _) _).trans ?_)
  linarith only [avg_norm hp (by simp : |(1:ℝ)| = 1) hH x,
    avg_norm hp (by simp : |(-1:ℝ)| = 1) hH x]

lemma conv_flat (hp : 1 ≤ p) (hH : 0 < H) (x : ZMod N → ℝ)
    {C : ℝ} (h : ∀ i : ℤ, |(i : ℝ)| ≤ H → countNorm p (move 1 i x - x) ≤ C) :
    countNorm p (conv H x) ≤ 2 * C := by
  have hs : ∑ i ∈ range (2 * H), (-1:ℝ) ^ ((i:ℤ)-H) = 0 := by
    simp_rw [zpow_sub₀ (by norm_num : (-1:ℝ) ≠ 0), zpow_natCast]
    rw [← sum_div]
    have hg := geom_sum_mul (-1:ℝ) (2*H)
    rw [pow_mul, neg_one_sq, one_pow, sub_self] at hg
    rw [show ∑ i ∈ range (2 * H), (-1:ℝ) ^ i = 0 by linarith, zero_div]
  have hr := avg_diff hp (by simp : |(-1:ℝ)| = 1) hH x h
  rw [hs, mul_zero, zero_smul, sub_zero] at hr
  rw [conv_apply, two_mul]
  refine (countNorm_add_le hp _ _).trans (add_le_add ?_ hr)
  rw [← neg_sub, countNorm_neg]
  exact avg_close hp hH x x h

def coeff (H : ℕ) : ZMod N → ℝ := conv H (Pi.single 0 1)

omit [NeZero N] in
lemma conv_single (H : ℕ) (u v : ZMod N) :
    conv H (Pi.single u 1) v = coeff H (v-u) := by
  have he (t : ℝ) : avg t H (Pi.single u 1) v = avg t H (Pi.single 0 1) (v-u) := by
    simp only [avg_apply, Pi.smul_apply, Finset.sum_apply, move_apply, smul_eq_mul]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    have hh (a : ZMod N) : v - a = u ↔ v - u - a = 0 := by
      rw [sub_eq_zero, sub_eq_iff_eq_add, sub_eq_iff_eq_add, add_comm]
    simp [Pi.single_apply, hh]
  simp only [coeff, conv_apply, Pi.add_apply, Pi.sub_apply, he]
  simp [Pi.single_apply, sub_eq_zero]

def offset (N H i : ℕ) : ZMod N := ((i : ℤ) - H : ℤ)

lemma offset_val (h : 2 * H < N) (i : ℕ) (hi : i ∈ range (2 * H)) :
    (offset N H i).valMinAbs = (i:ℤ) - H := by
  rw [ZMod.valMinAbs_spec]
  rw [mem_range] at hi
  exact ⟨rfl, by rw [Set.mem_Ioc]; omega⟩

lemma offset_inj (h : 2 * H < N) : Set.InjOn (offset N H) (↑(range (2*H)) : Set ℕ) := by
  intro i hi j hj hij
  have he := congrArg ZMod.valMinAbs hij
  rw [offset_val h i hi, offset_val h j hj] at he
  omega

lemma avg_unit (h : 2*H < N) (i : ℕ) (hi : i ∈ range (2*H)) :
    avg t H (Pi.single 0 1) (offset N H i) = (2 * (H:ℝ))⁻¹ * t ^ ((i:ℤ)-H) := by
  simp only [avg_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, move_apply]
  rw [sum_eq_single_of_mem i hi]
  · simp [offset]
  · intro j hj hji
    have hne : offset N H i - offset N H j ≠ 0 :=
      sub_ne_zero.mpr (fun he => hji (offset_inj h hj hi he.symm))
    erw [Pi.single_eq_of_ne hne, mul_zero]

omit [NeZero N] in
lemma avg_unit_vanish {u : ZMod N} (hu : u ∉ (range (2*H)).image (offset N H)) :
    avg t H (Pi.single 0 1) u = 0 := by
  simp only [avg_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, move_apply]
  rw [sum_eq_zero, mul_zero]
  intro j hj
  have hne : u - offset N H j ≠ 0 := sub_ne_zero.mpr
    (fun he => hu (mem_image.mpr ⟨j,hj,he.symm⟩))
  erw [Pi.single_eq_of_ne hne, mul_zero]

lemma coeff_zero (h : 2*H < N) (hH : 0 < H) : coeff H (0 : ZMod N) = 1 := by
  have he (t : ℝ) := avg_unit (t := t) h H (mem_range.mpr (by omega))
  simp [offset] at he
  simp [coeff, conv_apply, he]

omit [NeZero N] in
lemma coeff_mem (hH : 0 < H) (u : ZMod N) (hu : coeff H u ≠ 0) :
    u ∈ (range (2*H)).image (offset N H) := by
  by_contra hn
  have hz : u ≠ 0 := by
    intro he
    exact hn (mem_image.mpr ⟨H, mem_range.mpr (by omega), by simp [offset, he]⟩)
  apply hu
  simp only [coeff, conv_apply, Pi.add_apply, Pi.sub_apply, avg_unit_vanish hn,
    Pi.single_eq_of_ne hz, sub_zero, add_zero]

lemma coeff_support (h : 2*H < N) (hH : 0 < H) (u : ZMod N) (hu : coeff H u ≠ 0) :
    u.valMinAbs.natAbs ≤ H := by
  obtain ⟨i, hi, rfl⟩ := mem_image.mp (coeff_mem hH u hu)
  rw [offset_val h i hi]
  rw [mem_range] at hi
  omega

lemma coeff_sign (h : 2*H < N) (hH : 0 < H) (u : ZMod N) :
    0 ≤ (-1 : ℝ) ^ u.valMinAbs * coeff H u := by
  by_cases hu : coeff H u = 0
  · rw [hu, mul_zero]
  by_cases hz : u = 0
  · simp [hz, coeff_zero h hH]
  obtain ⟨i, hi, rfl⟩ := mem_image.mp (coeff_mem hH u hu)
  simp only [coeff, conv_apply, Pi.add_apply, Pi.sub_apply, Pi.single_eq_of_ne hz,
    avg_unit h i hi, offset_val h i hi, one_zpow, mul_one]
  have hs : |(-1 : ℝ) ^ ((i:ℤ) - H)| = 1 := by rw [abs_zpow]; simp
  rcases abs_eq (by norm_num : (0:ℝ) ≤ 1) |>.mp hs with e | e
  · rw [e]
    ring_nf
    exact le_rfl
  · rw [e]
    ring_nf
    positivity

lemma avg_unit_norm (hp : 0 < p) (ht : |t| = 1) (h : 2*H < N) (hH : 0 < H) :
    countNorm p (avg t H (Pi.single (0 : ZMod N) 1)) =
      (2 * (H:ℝ)) ^ (p⁻¹ - 1) := by
  unfold countNorm
  rw [← sum_subset (subset_univ ((range (2*H)).image (offset N H))) (fun u _ hu => by
    rw [avg_unit_vanish hu, norm_zero, Real.zero_rpow hp.ne']), sum_image (offset_inj h)]
  have he (i : ℕ) (hi : i ∈ range (2*H)) :
      ‖avg t H (Pi.single 0 1) (offset N H i)‖ ^ p = ((2 * (H:ℝ))⁻¹) ^ p := by
    rw [avg_unit h i hi, Real.norm_eq_abs, abs_mul, abs_zpow, ht, one_zpow, mul_one,
      abs_of_nonneg (by positivity)]
  rw [sum_congr rfl he, sum_const, card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat,
    Real.mul_rpow (by positivity) (by positivity), Real.rpow_rpow_inv (by positivity) hp.ne',
    Real.rpow_sub_one (by positivity), div_eq_mul_inv]

lemma coeff_small (hp : 1 ≤ p) (h : 2*H < N) (hH : 0 < H) :
    countNorm p (coeff H - (Pi.single 0 1 : ZMod N → ℝ)) ≤
      2 * (2 * (H:ℝ)) ^ (p⁻¹ - 1) := by
  have he (x y z : ZMod N → ℝ) : x - y + z - x = z - y := by abel
  rw [coeff, conv_apply, he, two_mul]
  have hp0 := zero_lt_one.trans_le hp
  refine (countNorm_sub_le hp _ _).trans ?_
  rw [avg_unit_norm hp0 (by simp : |(1:ℝ)| = 1) h hH,
    avg_unit_norm hp0 (by simp : |(-1:ℝ)| = 1) h hH]

end Kernel
end SCSUpdate.Lattice
