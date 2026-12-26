module

public import Lean_Code.Update.SharpModelRow

@[expose] public section

/-!
# Alternating guards in the dyadic norms

The pair-constant part of a vector becomes pair-cancelling after modulation.
Its only contribution to a cut is the one incomplete pair. The complementary
part already has its Euclidean norm controlled by the weighted energy.
-/
noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace
namespace SCSUpdate.SharpModel.Dyadic

variable {N m : ℕ}

def twist (χ : Fin N → ℝ) (x : Vec N) : Vec N :=
  WithLp.toLp 2 fun i => χ i * x i

theorem twist_apply (χ : Fin N → ℝ) (x : Vec N) (i : Fin N) :
    twist χ x i = χ i * x i := rfl

theorem twist_norm {χ : Fin N → ℝ} (hχ : ∀ i, |χ i| = 1) (x : Vec N) :
    ‖twist χ x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  simp only [twist_apply, norm_mul, Real.norm_eq_abs, hχ, one_mul]

theorem twist_add (χ : Fin N → ℝ) (x y : Vec N) :
    twist χ (x + y) = twist χ x + twist χ y := by
  apply PiLp.ext
  intro i
  simp only [twist_apply, PiLp.add_apply, mul_add]

theorem twist_flipAt (χ : Fin N → ℝ) (t : ℕ) (x : Vec N) :
    twist χ (flipAt t x) = flipAt t (twist χ x) := by
  apply PiLp.ext
  intro i
  rw [flipAt_apply, twist_apply, flipAt_apply, twist_apply]
  split <;> simp

structure Alternating (χ : Fin N → ℝ) : Prop where
  unit : ∀ i, |χ i| = 1
  pair : ∀ i : Fin N, ∑ j ∈ cell N 2 (i.val / 2), χ j = 0

variable {χ : Fin N → ℝ}

theorem Alternating.cancel (h : Alternating χ) (x : Vec N) : C 2 (twist χ (C 2 x)) = 0 := by
  apply PiLp.ext
  intro i
  have he (j : Fin N) (hj : j ∈ cell N 2 (i.val / 2)) :
      twist χ (C 2 x) j = χ j * C 2 x i := by
    rw [twist_apply, C_const x (mem_cell.mp hj)]
  rw [C_apply, Finset.sum_congr rfl he, ← Finset.sum_mul, h.pair, zero_mul, mul_zero, PiLp.zero_apply]

theorem layer_zero_norm (hm : 0 < m) {q : ℝ} (hq : 0 ≤ q) (x : Vec N) :
    ‖x - C 2 x‖ ^ 2 ≤ W m q x := by
  have h := Finset.single_le_sum (f := fun j => q^j * ‖layers m j x‖^2)
    (fun j _ => by positivity) (Finset.mem_range.mpr (Nat.succ_pos m))
  change q^0 * ‖layers m 0 x‖ ^ 2 ≤ W m q x at h
  rw [layers, ite_eq_left hm, pow_zero, pow_zero, C_one, one_mul] at h
  exact h

theorem coarse_point (hd : 2^m ∣ N) {q : ℝ} (h₁ : 8/9 ≤ q) (h₂ : q ≤ 9/8)
    (hm : 0 < m) (x : Vec N) (i : Fin N) :
    C 2 x i ^ 2 ≤ 258 * W m q x := by
  have hq : 0 ≤ q := by linarith
  have h₀ := layer_zero_norm hm hq x
  have hp := pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (x - C 2 x) i) 2
  rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs] at hp
  nlinarith [point_bound hd h₁ h₂ x i, sq_nonneg (2 * x i - C 2 x i)]

theorem piece_pair (hd : 2^m ∣ N) {q : ℝ} (h₁ : 8/9 ≤ q) (h₂ : q ≤ 9/8)
    (hm : 0 < m) (h : Alternating χ) (t : ℕ) (side : Bool) (x : Vec N) :
    (∑ i ∈ fragment N 2 t side, twist χ (C 2 x) i)^2 ≤ 1032 * W m q x := by
  have hq : 0 ≤ q := by linarith
  have hd' : 2 ∣ N := dvd_trans (dvd_pow_self _ hm.ne') hd
  let G := fragment N 2 t side
  have hcard : (G.card : ℝ) ≤ 2 := by
    exact_mod_cast (show G.card ≤ 2 from
      (Finset.card_filter_le _ _).trans (cell_card_le (by norm_num) hd'))
  have hb := Finset.sum_mul_sq_le_sq_mul_sq G (fun _ => (1 : ℝ)) (fun i => twist χ (C 2 x) i)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hb
  have hsq (i : Fin N) : twist χ (C 2 x) i ^ 2 ≤ 258 * W m q x := by
    rw [twist_apply, mul_pow, ← sq_abs (χ i), h.unit, one_pow, one_mul]
    exact coarse_point hd h₁ h₂ hm x i
  have hs : ∑ i ∈ G, twist χ (C 2 x) i ^ 2 ≤ G.card * (258 * W m q x) := by
    simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul G _ _ (fun i _ => hsq i)
  have := W_nonneg m hq x
  refine (hb.trans (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _))).trans ?_
  calc
    _ ≤ 2 * (2 * (258 * W m q x)) := by gcongr
    _ = _ := by ring


theorem pair_tail (hd : 2^m ∣ N) {q : ℝ} (h₁ : 8/9 ≤ q) (h₂ : q ≤ 9/8)
    (hm : 0 < m) (h : Alternating χ) (t : ℕ) (side : Bool) (x : Vec N) :
    ∑ i ∈ Finset.range m, piece (2^(i+1)) t side (twist χ (C 2 x)) ^ 2 ≤ 1032 * W m q x := by
  have hq : 0 ≤ q := by linarith
  have hd' : 2 ∣ N := dvd_trans (dvd_pow_self _ hm.ne') hd
  have he (i : ℕ) : piece (2^(i+1)) t side (twist χ (C 2 x)) ^ 2 ≤
      (1/2 : ℝ) ^ (i+1) * (1032 * W m q x) := by
    have hc : C (2^(i+1)) (twist χ (C 2 x)) = 0 := by
      rw [← C_coarse (by norm_num) hd' (dvd_pow_self _ (Nat.succ_ne_zero i)), h.cancel x]
      apply PiLp.ext
      intro j
      simp [C_apply]
    rw [piece_sq, fragment_sum_of_cancel (by positivity) t side hc,
      ← fragment_sum_of_cancel (by norm_num : 0 < 2) t side (h.cancel x),
      Nat.cast_pow, Nat.cast_ofNat, div_pow, one_pow, one_div, mul_comm, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (piece_pair hd h₁ h₂ hm h t side x) (by positivity)
  have hg := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num : (1 / 2 : ℝ) < 1)
  have hsum : ∑ i ∈ Finset.range m, (1/2 : ℝ) ^ (i+1) ≤ 1 := by
    have hh := (hg.summable.sum_le_tsum (Finset.range (m+1))
      (fun i _ => by positivity)).trans_eq hg.tsum_eq
    rw [Finset.sum_range_succ', pow_zero] at hh
    linarith
  refine (Finset.sum_le_sum (fun i _ => he i)).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_of_le_one_left (mul_nonneg (by norm_num) (W_nonneg m hq _)) hsum

theorem alternating_piece (hd : 2^m ∣ N) {q : ℝ} (h₁ : 8/9 ≤ q) (h₂ : q ≤ 9/8)
    (hm : 0 < m) (h : Alternating χ) (t : ℕ) (side : Bool) (x : Vec N) :
    ∑ i ∈ Finset.range m, piece (2^(i+1)) t side (twist χ x) ^ 2 ≤ 2352 * W m q x := by
  have hq : 0 ≤ q := by linarith
  let z := twist χ (x - C 2 x)
  let y := twist χ (C 2 x)
  have hx : twist χ x = z + y := by
    rw [show z + y = twist χ ((x - C 2 x) + C 2 x) from (twist_add _ _ _).symm, sub_add_cancel]
  have hz : ∑ i ∈ Finset.range m, piece (2^(i+1)) t side z ^ 2 ≤ 144 * W m q x := by
    have hh := shifted_piece hd (q := 1) (by norm_num) (by norm_num) t side z
    simp only [one_pow, one_mul, W, W_unweighted hd] at hh
    rw [show ‖z‖ = ‖x - C 2 x‖ from twist_norm h.unit _] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (layer_zero_norm hm hq x) (by norm_num))
  have hy : ∑ i ∈ Finset.range m, piece (2^(i+1)) t side y ^ 2 ≤ 1032 * W m q x :=
    pair_tail hd h₁ h₂ hm h t side x
  have he (i : ℕ) : piece (2^(i+1)) t side (twist χ x) ^ 2 ≤
      2 * (piece (2^(i+1)) t side z ^ 2 + piece (2^(i+1)) t side y ^ 2) := by
    rw [hx, piece_add]
    nlinarith [sq_nonneg (piece (2^(i+1)) t side z - piece (2^(i+1)) t side y)]
  refine (Finset.sum_le_sum (fun i _ => he i)).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  linarith


def guards (s : Finset ℕ) (T : ℝ) (χ : Fin N → ℝ) (x : Vec N) : ℝ :=
  T^2 / (s.card : ℝ) * ∑ i ∈ s, ‖C (2^(i+1)) (twist χ x)‖^2

theorem guards_flip (hd : 2^m ∣ N) {q : ℝ} (h₁ : 8/9 ≤ q) (h₂ : q ≤ 9/8)
    (hm : 0 < m) (h : Alternating χ) (t : ℕ) (x : Vec N)
    {s : Finset ℕ} (hs : s ⊆ Finset.range m) (T : ℝ) :
    |guards s T χ (flipAt t x) - guards s T χ x| ≤
      T^2 / (s.card : ℝ) * (9408 * W m q x) := by
  rw [guards, guards, twist_flipAt, ← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he (side : Bool) :
      ∑ i ∈ s, piece (2^(i+1)) t side (twist χ x) ^ 2 ≤ 2352 * W m q x :=
    (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)).trans
      (alternating_piece hd h₁ h₂ hm h t side x)
  have hchange (i : ℕ) (hi : i ∈ s) :
      |‖C (2^(i+1)) (flipAt t (twist χ x))‖^2 - ‖C (2^(i+1)) (twist χ x)‖^2| ≤
        2 * (piece (2^(i+1)) t true (twist χ x) ^ 2 + piece (2^(i+1)) t false (twist χ x) ^ 2) := by
    have hd' : 2^(i+1) ∣ N := (pow_dvd_pow _ (Finset.mem_range.mp (hs hi))).trans hd
    rw [flipAt_change (by positivity) hd']
    set a := piece (2^(i+1)) t true (twist χ x)
    set b := piece (2^(i+1)) t false (twist χ x)
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (a-b)], by nlinarith [sq_nonneg (a+b)]⟩
  rw [← Finset.sum_sub_distrib]
  refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hchange)).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  linarith [he true, he false]


theorem guards_coarse {s : Finset ℕ} (hs : s.Nonempty)
    {a : ℕ} (ha : ∀ i ∈ s, i ≤ a) (hd : 2^(a+1) ∣ N) (T : ℝ) (x : Vec N) :
    T^2 * ‖C (2^(a+1)) (twist χ x)‖^2 ≤ guards s T χ x := by
  let A := averages (a+2) N (fun i => 2^i) (fun _ _ => by positivity)
    (fun i hi => (pow_dvd_pow _ (by omega : i ≤ a+1)).trans hd)
    (fun _ _ hij _ => pow_dvd_pow _ hij)
  have he (i : ℕ) (hi : i ∈ s) :
      ‖C (2^(a+1)) (twist χ x)‖^2 ≤ ‖C (2^(i+1)) (twist χ x)‖^2 := by
    let y := twist χ x
    have hu := A.inner_pair (Nat.succ_le_succ (ha i hi)) (Nat.lt_succ_self (a+1)) y
    have hn := sq_nonneg (‖A.C (i+1) y - A.C (a+1) y‖)
    rw [norm_sub_sq_real, hu] at hn
    change ‖A.C (a+1) y‖^2 ≤ ‖A.C (i+1) y‖^2
    linarith
  have hp := Finset.card_pos.mpr hs
  have hh := Finset.sum_le_sum he
  rw [Finset.sum_const, nsmul_eq_mul] at hh
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ T ^ 2 / s.card))
  exact le_of_eq (by field_simp)

end SCSUpdate.SharpModel.Dyadic
