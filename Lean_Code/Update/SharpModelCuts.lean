module

public import Lean_Code.Update.SharpModelWeights

@[expose] public section

/-!
# Sharp prefix estimates for geometric Haar weights

At each scale a reflection only changes the average on the block through
the cut. We estimate the two fragments of that block on each Haar level.
-/
noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace
namespace SCSUpdate.SharpModel.Dyadic

variable {N L M u m k : ℕ}

theorem C_sub (L : ℕ) (x y : Vec N) : C L (x - y) = C L x - C L y := by
  apply PiLp.ext
  intro i
  simp only [C_apply, PiLp.sub_apply, Finset.sum_sub_distrib, mul_sub]

theorem C_coarse (hL : 0 < L) (hd : L ∣ N) (hLM : L ∣ M) (x : Vec N) :
    C M (C L x) = C M x := by
  apply ext_inner_right ℝ
  intro z
  rw [C_symm, C_symm L, C_nested hL hd hLM, C_symm M x]

theorem C_sum_eq_zero (hL : 0 < L) {x : Vec N} (h : C L x = 0) (u : ℕ) :
    ∑ i ∈ cell N L u, x i = 0 := by
  rcases (cell N L u).eq_empty_or_nonempty with he | ⟨i, hi⟩
  · rw [he, Finset.sum_empty]
  · have hh : C L x i = 0 := by rw [h]; rfl
    rw [C_apply, mem_cell.mp hi] at hh
    exact (mul_eq_zero.mp hh).resolve_left (by positivity)

theorem fibers (L t : ℕ) (f : Fin N → ℝ) :
    ∑ i, f i = ∑ u ∈ Finset.range (t + N + 1), ∑ i ∈ cell N L u, f i := by
  symm
  apply Finset.sum_fiberwise_of_maps_to (g := fun i : Fin N => i.val / L)
  intro i _
  exact Finset.mem_range.mpr (by have := Nat.div_le_self i.val L; omega)

theorem C_energy (hL : 0 < L) (hd : L ∣ N) (x : Vec N) (t : ℕ) :
    ‖C L x‖ ^ 2 = ∑ u ∈ Finset.range (t + N + 1),
      (∑ i ∈ cell N L u, x i)^2 / (L : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, C_symm, C_nested hL hd (dvd_refl _), PiLp.inner_apply,
    fibers L t]
  apply Finset.sum_congr rfl
  intro u _
  have hs (i : Fin N) (hi : i ∈ cell N L u) : ⟪x i, C L x i⟫_ℝ =
      (L : ℝ)⁻¹ * (∑ j ∈ cell N L u, x j) * x i := by
    rw [Real.inner_apply, C_apply, mem_cell.mp hi, mul_comm (x i)]
  rw [Finset.sum_congr rfl hs, ← Finset.mul_sum]
  ring

def flipAt (t : ℕ) (x : Vec N) : Vec N :=
  WithLp.toLp 2 fun i => if i.val < t then -x i else x i

theorem flipAt_apply (t : ℕ) (x : Vec N) (i : Fin N) :
    flipAt t x i = if i.val < t then -x i else x i := rfl

theorem flipAt_norm (t : ℕ) (x : Vec N) : ‖flipAt t x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_congr rfl
  intro i _
  rw [flipAt_apply]
  split <;> simp

def fragment (N L t : ℕ) (side : Bool) :=
  (cell N L (t / L)).filter fun i => if side then i.val < t else ¬ i.val < t

def piece (L t : ℕ) (side : Bool) (x : Vec N) : ℝ :=
  (∑ i ∈ fragment N L t side, x i) / Real.sqrt L

theorem flipAt_cell {t : ℕ} (h : u ≠ t / L) (x : Vec N) :
    (∑ i ∈ cell N L u, flipAt t x i)^2 = (∑ i ∈ cell N L u, x i)^2 := by
  rcases lt_or_gt_of_ne h with h | h
  · have he (i : Fin N) (hi : i ∈ cell N L u) : flipAt t x i = -x i := by
      rw [flipAt_apply, ite_eq_left]
      exact lt_of_not_ge fun hn => h.not_ge ((Nat.div_le_div_right hn).trans_eq (mem_cell.mp hi))
    rw [Finset.sum_congr rfl he, Finset.sum_neg_distrib, neg_sq]
  · have he (i : Fin N) (hi : i ∈ cell N L u) : flipAt t x i = x i := by
      rw [flipAt_apply, ite_eq_right]
      intro hi'
      exact h.not_ge ((mem_cell.mp hi).symm.trans_le (Nat.div_le_div_right hi'.le))
    rw [Finset.sum_congr rfl he]

theorem flipAt_change (hL : 0 < L) (hd : L ∣ N) (t : ℕ) (x : Vec N) :
    ‖C L (flipAt t x)‖^2 - ‖C L x‖^2 = -4 * piece L t true x * piece L t false x := by
  rw [C_energy hL hd _ t, C_energy hL hd _ t, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem (t / L) (Finset.mem_range.mpr (by have := Nat.div_le_self t L; omega))]
  · have h (z : Vec N) : ∑ i ∈ cell N L (t / L), z i =
        ∑ i ∈ fragment N L t true, z i + ∑ i ∈ fragment N L t false, z i := by
      simpa only [fragment, Bool.false_eq_true, ite_true, ite_false] using
        (Finset.sum_filter_add_sum_filter_not (cell N L (t / L)) (fun i => i.val < t) (fun i => z i)).symm
    have hl (i : Fin N) (hi : i ∈ fragment N L t true) : flipAt t x i = -x i := by
      rw [flipAt_apply, ite_eq_left]
      simpa [fragment] using (Finset.mem_filter.mp hi).2
    have hr (i : Fin N) (hi : i ∈ fragment N L t false) : flipAt t x i = x i := by
      rw [flipAt_apply, ite_eq_right]
      simpa [fragment] using (Finset.mem_filter.mp hi).2
    rw [h, h, Finset.sum_congr rfl hl, Finset.sum_congr rfl hr, Finset.sum_neg_distrib,
      piece, piece, mul_assoc (-4 : ℝ), div_mul_div_comm, ← sq, Real.sq_sqrt (Nat.cast_nonneg _)]
    ring
  · intro j _ hj
    rw [flipAt_cell hj, sub_self]

theorem fragment_sum_of_cancel (hL : 0 < L) (t : ℕ) (side : Bool)
    {x : Vec N} (hc : C L x = 0) :
    ∑ i ∈ fragment N L t side, x i =
      ∑ i : Fin N, if (if side then i.val < t else ¬ i.val < t) then x i else 0 := by
  rw [fibers L t, Finset.sum_eq_single_of_mem (t / L)
    (Finset.mem_range.mpr (by have := Nat.div_le_self t L; omega))]
  · exact Finset.sum_filter _ _
  · intro j _ hj
    have all (i : Fin N) (hi : i ∈ cell N L j) :
        (i.val < t) ↔ j < t / L := by
      have hh := mem_cell.mp hi
      constructor
      · intro h
        exact lt_of_le_of_ne (hh.symm.trans_le (Nat.div_le_div_right h.le)) hj
      · intro h
        exact lt_of_not_ge fun hn => h.not_ge ((Nat.div_le_div_right hn).trans_eq hh)
    have he (i : Fin N) (hi : i ∈ cell N L j) :
        (if (if side then i.val < t else ¬ i.val < t) then x i else 0) =
        if (if side then j < t / L else ¬ j < t / L) then x i else 0 := by
      simp only [all i hi]
    rw [Finset.sum_congr rfl he]
    split_ifs <;> simp [C_sum_eq_zero hL hc]

theorem piece_sq (L t : ℕ) (side : Bool) (x : Vec N) :
    piece L t side x ^ 2 = (∑ i ∈ fragment N L t side, x i)^2 / (L : ℝ) := by
  rw [piece, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

theorem subsum_sq (s : Finset (Fin N)) (x : Vec N) :
    (∑ i ∈ s, x i)^2 ≤ s.card * ‖x‖^2 := by
  have hc := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => x i)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hc
  refine hc.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [Real.norm_eq_abs, sq_abs]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)

theorem piece_fine (hL : 0 < L) (hM : 0 < M) (hd : M ∣ N) (t : ℕ) (side : Bool)
    {x : Vec N} (hc : C L x = 0) (hc' : C M x = 0) :
    piece L t side x ^ 2 ≤ ((M : ℝ) / L) * ‖x‖^2 := by
  rw [piece_sq, fragment_sum_of_cancel hL t side hc, ← fragment_sum_of_cancel hM t side hc',
    div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ((subsum_sq _ _).trans ?_) (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact_mod_cast ((Finset.card_filter_le _ _).trans (cell_card_le hM hd))

theorem point_sq (hM : 0 < M) (hd : M ∣ N) {x : Vec N} (hx : C M x = x) (i : Fin N) :
    (x i)^2 ≤ ‖x‖^2 / (M : ℝ) := by
  have he : x i = C M x i := by rw [hx]
  have hb := subsum_sq (cell N M (i.val / M)) x
  rw [cell_card_at hM hd] at hb
  calc
    (x i)^2 = ((M : ℝ)⁻¹ * ∑ j ∈ cell N M (i.val / M), x j)^2 := congrArg (· ^ 2) he
    _ ≤ _ := by
      rw [mul_pow]
      exact (mul_le_mul_of_nonneg_left hb (sq_nonneg _)).trans_eq (by field_simp)

theorem piece_coarse (hL : 0 < L) (hd' : L ∣ N) (hM : 0 < M) (hd : M ∣ N)
    (t : ℕ) (side : Bool) {x : Vec N} (hc : C M x = x) :
    piece L t side x ^ 2 ≤ ((L : ℝ) / M) * ‖x‖^2 := by
  let G := fragment N L t side
  have hcard : (G.card : ℝ) ≤ L := by
    exact_mod_cast (show G.card ≤ L from (Finset.card_filter_le _ _).trans (cell_card_le hL hd'))
  have hb := Finset.sum_mul_sq_le_sq_mul_sq G (fun _ => (1 : ℝ)) (fun i => x i)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hb
  have hs : ∑ i ∈ G, (x i)^2 ≤ G.card * (‖x‖^2 / (M : ℝ)) := by
    simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul G (fun i => (x i)^2)
      (‖x‖^2 / (M : ℝ)) (fun i _ => point_sq hM hd hc i)
  rw [piece_sq]
  refine div_le_of_le_mul₀ (by positivity) (by positivity) (hb.trans ?_)
  refine (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)).trans ?_
  calc
    _ ≤ (L : ℝ) * (L * (‖x‖ ^ 2 / (M : ℝ))) := by gcongr
    _ = _ := by ring

theorem layer_fixed (hd : 2^m ∣ N) (x : Vec N) {k : ℕ} (hk : k ≤ m) :
    C (2^k) (layers m k x) = layers m k x := by
  have hk' : 2^k ∣ N := (pow_dvd_pow _ hk).trans hd
  unfold layers
  split
  · rw [C_sub, C_nested (by positivity) hk' (dvd_refl _),
      C_nested (by positivity) hk' (pow_dvd_pow _ (Nat.le_succ k))]
  · rw [C_nested (by positivity) hk' (dvd_refl _)]

theorem layer_zero (hd : 2^m ∣ N) (x : Vec N) {k j : ℕ} (hk : k < m) (hj : k < j) :
    C (2^j) (layers m k x) = 0 := by
  have hd' : 2^(k+1) ∣ N := (pow_dvd_pow _ hk).trans hd
  have hd'' : 2^k ∣ N := (pow_dvd_pow _ hk.le).trans hd
  rw [layers, ite_eq_left hk, C_sub, C_coarse (by positivity) hd'' (pow_dvd_pow _ hj.le),
    C_coarse (by positivity) hd' (pow_dvd_pow _ hj), sub_self]

theorem dyadic_ratio {i j : ℕ} (h : i ≤ j) :
    (↑((2:ℕ)^i) : ℝ) / ↑((2:ℕ)^j) = (1/2 : ℝ) ^ Nat.dist i j := by
  rw [Nat.dist_eq_sub_of_le h, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, div_pow, one_pow,
    pow_sub₀ _ (by norm_num : (2 : ℝ) ≠ 0) h]
  field_simp

theorem piece_layer (hd : 2^m ∣ N) (t : ℕ) (side : Bool) (x : Vec N) {j : ℕ} (hj : j ≤ m)
    {k : ℕ} (hk : k ≤ m) :
    piece (2^j) t side (layers m k x) ^ 2 ≤
      2 * (1/2 : ℝ)^Nat.dist j k * ‖layers m k x‖ ^ 2 := by
  rcases lt_or_ge k j with h | h
  · have hd' : 2^(k+1) ∣ N := (pow_dvd_pow _ (h.trans_le hj)).trans hd
    refine (piece_fine (by positivity) (by positivity) hd' t side
      (layer_zero hd x (h.trans_le hj) h) (layer_zero hd x (h.trans_le hj) (Nat.lt_succ_self _))).trans_eq ?_
    rw [Nat.dist_comm, ← dyadic_ratio h.le, pow_succ' (2:ℕ), Nat.cast_mul, Nat.cast_ofNat]
    ring
  · have hd' : 2^j ∣ N := (pow_dvd_pow _ hj).trans hd
    have hh := piece_coarse (by positivity) hd' (by positivity) ((pow_dvd_pow _ hk).trans hd)
      t side (layer_fixed hd x hk)
    rw [dyadic_ratio h] at hh
    have hnn : 0 ≤ (1/2 : ℝ)^Nat.dist j k * ‖layers m k x‖^2 := by positivity
    exact hh.trans (by linarith)

theorem piece_add (L t : ℕ) (side : Bool) (x y : Vec N) :
    piece L t side (x + y) = piece L t side x + piece L t side y := by
  simp only [piece, PiLp.add_apply, Finset.sum_add_distrib, add_div]

theorem piece_sum (L t : ℕ) (side : Bool) (x : Vec N) (m : ℕ) :
    piece L t side x = ∑ j ∈ Finset.range (m+1), piece L t side (layers m j x) := by
  have he (n : ℕ) : piece L t side (∑ j ∈ Finset.range n, layers m j x) =
      ∑ j ∈ Finset.range n, piece L t side (layers m j x) := by
    induction n with
    | zero => simp [piece]
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, piece_add, ih]
  simpa only [layers_sum] using he (m+1)

theorem weighted_piece (hd : 2^m ∣ N) {q : ℝ} (h₁ : 8/9 ≤ q) (h₂ : q ≤ 9/8)
    (t : ℕ) (side : Bool) (x : Vec N) :
    ∑ j ∈ Finset.range (m+1), q^j * piece (2^j) t side x ^ 2 ≤ 128 * W m q x := by
  have h := weighted_sum h₁ h₂ (Finset.range (m+1)) (Finset.range (m+1))
    (fun j k => piece (2^j) t side (layers m k x)) (fun k => ‖layers m k x‖^2)
    (fun _ _ => sq_nonneg _) (fun j hj k hk =>
      piece_layer hd t side x (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
        (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
  simpa only [← piece_sum, W] using h


theorem shifted_piece (hd : 2^m ∣ N) {q : ℝ} (h₁ : 8/9 ≤ q) (h₂ : q ≤ 9/8)
    (t : ℕ) (side : Bool) (x : Vec N) :
    ∑ j ∈ Finset.range m, q^j * piece (2^(j+1)) t side x ^ 2 ≤ 144 * W m q x := by
  have hh := weighted_piece hd h₁ h₂ t side x
  have hq : 0 < q := by linarith
  rw [Finset.sum_range_succ'] at hh
  have he : q * (∑ j ∈ Finset.range m, q^j * piece (2^(j+1)) t side x ^ 2) =
      ∑ j ∈ Finset.range m, q^(j+1) * piece (2^(j+1)) t side x ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [pow_succ' q, mul_assoc]
  apply le_of_mul_le_mul_left _ hq
  rw [he]
  simp only [pow_zero, one_mul] at hh
  nlinarith [sq_nonneg (piece 1 t side x), mul_le_mul_of_nonneg_right h₁ (W_nonneg m hq.le x)]

/-- A bound for the reflection excess that does not depend on the number of levels. -/
theorem W_flipAt (hd : 2^m ∣ N) {q : ℝ} (h₁ : 8/9 ≤ q) (h₂ : q ≤ 9/8)
    (t : ℕ) (x : Vec N) :
    |W m q (flipAt t x) - W m q x| ≤ 576 * |q - 1| * W m q x := by
  have hq : 0 < q := by linarith
  conv_lhs => rw [W_alt hd, W_alt hd, flipAt_norm, add_sub_add_left_eq_sub, ← mul_sub,
    ← Finset.sum_sub_distrib, abs_mul]
  have h := add_le_add (shifted_piece hd h₁ h₂ t true x) (shifted_piece hd h₁ h₂ t false x)
  have he : 576 * |q - 1| * W m q x =
      |q - 1| * (2 * (144 * W m q x + 144 * W m q x)) := by ring
  rw [he]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)))
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hd' : 2 ^ (i+1) ∣ N := (pow_dvd_pow _ (Finset.mem_range.mp hi)).trans hd
  rw [← mul_sub, flipAt_change (by positivity) hd', abs_mul, abs_of_nonneg (pow_nonneg hq.le _),
    ← mul_add, mul_left_comm (2:ℝ) (q^i)]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hq.le _)
  set a := piece (2^(i+1)) t true x
  set b := piece (2^(i+1)) t false x
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (a-b)], by nlinarith [sq_nonneg (a+b)]⟩

end SCSUpdate.SharpModel.Dyadic
