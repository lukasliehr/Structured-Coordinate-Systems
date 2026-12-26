module

public import Lean_Code.Update.SharpModelTranslation

@[expose] public section

/-!
# Almost orthogonality of errors at separated scales

The ordinary averaging window is half-open. Moving the translation onto
the second argument of the real inner product handles its adjoint exactly.
-/

noncomputable section
set_option autoImplicit false
open Finset
open scoped InnerProductSpace
namespace SCSUpdate.SharpModel.Cycle
open SCSUpdate.Lattice SCSUpdate.Lattice.Kernel Scalar SCSUpdate.SharpModel.Dyadic

variable {Q H L : ℕ} [NeZero Q]

def err (H a : ℕ) (x : Arr Q) := (ordinary Q H ^ a) x - x + proj H x

theorem err_apply (H a : ℕ) (x : Arr Q) :
    err H a x = (ordinary Q H ^ a) x - x + proj H x := rfl

theorem ordinary_step (H a : ℕ) (x : Arr Q) :
    (ordinary Q H ^ (a+1)) x =
      (ordinary Q H ^ a) x - avg 1 (2 * H) ((ordinary Q H ^ a) x) := by
  rw [pow_succ']
  rfl

theorem ordinary_bound (hH : 0 < H) (a : ℕ) (x : Arr Q) :
    countNorm 2 ((ordinary Q H ^ a) x) ≤ 2 ^ a * countNorm 2 x := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [ordinary_step, pow_succ]
    refine (countNorm_sub_le (by norm_num) _ _).trans ?_
    have h := avg_norm (by norm_num : (1:ℝ) ≤ 2) (by simp : |(1:ℝ)| = 1)
      (by omega : 0 < 2 * H) ((ordinary Q H ^ a) x)
    linarith

theorem err_bound (hH : 0 < H) (hd : H ∣ Q) (a : ℕ) (x : Arr Q) :
    countNorm 2 (err H a x) ≤ (2 ^ a + 2) * countNorm 2 x := by
  rw [err_apply]
  refine (countNorm_add_le (by norm_num) _ _).trans ?_
  have h := countNorm_sub_le (by norm_num : (1:ℝ) ≤ 2) ((ordinary Q H ^ a) x) x
  linarith [proj_norm hH hd x, ordinary_bound hH a x]

theorem vec_inner (x y : Arr Q) : ⟪vec x, vec y⟫_ℝ = ∑ t, x t * y t := by
  rw [PiLp.inner_apply]
  simp only [vec_apply, Real.inner_apply]
  exact Equiv.sum_comp (idx Q) (fun t => x t * y t)

theorem move_inner (x y : Arr Q) (i : ℤ) :
    ⟪vec (move 1 i x), vec y⟫_ℝ = ⟪vec x, vec (move 1 (-i) y)⟫_ℝ := by
  rw [vec_inner, vec_inner]
  refine Fintype.sum_equiv (Equiv.subRight (i : ZMod Q)) _ _ fun j => ?_
  simp [move_apply_one]

theorem avg_inner (L : ℕ) (x y : Arr Q) :
    ⟪vec (avg 1 L x), vec y⟫_ℝ =
      (2 * (L:ℝ))⁻¹ * ∑ i ∈ range (2 * L), ⟪vec x, vec (move 1 (-((i:ℤ)-L)) y)⟫_ℝ := by
  simp_rw [← move_inner]
  simp only [vec_inner, avg_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
    mul_assoc, Finset.sum_mul, ← Finset.mul_sum]
  rw [Finset.sum_comm]


theorem ordinary_inner (hH : 0 < H) (x y : Arr Q) {D : ℝ}
    (h : ∀ i : ℤ, |(i:ℝ)| ≤ 2 * H → countNorm 2 (move 1 i y - y) ≤ D) :
    |⟪vec (ordinary Q H x), vec y⟫_ℝ| ≤ countNorm 2 x * D := by
  let L := 2 * H
  have hh : 0 < L := by unfold L; positivity
  let g (i : ℕ) := ⟪vec x, vec y⟫_ℝ - ⟪vec x, vec (move 1 (-((i:ℤ)-L)) y)⟫_ℝ
  have he : ⟪vec (ordinary Q H x), vec y⟫_ℝ =
      (2 * (L:ℝ))⁻¹ * ∑ i ∈ range (2 * L), g i := by
    change ⟪vec (x - avg 1 L x), vec y⟫_ℝ = _
    unfold g
    rw [vec_sub, inner_sub_left, avg_inner, sum_sub_distrib, sum_const, card_range,
      nsmul_eq_mul, Nat.cast_mul 2 L, Nat.cast_ofNat, mul_sub, inv_mul_cancel_left₀ (by positivity)]
  have hu (i : ℕ) (hi : i ∈ range (2*L)) : |g i| ≤ countNorm 2 x * D := by
    have hi' : |((-( (i:ℤ) - L) : ℤ) : ℝ)| ≤ 2 * H := by
      have hh' : |(-((i:ℤ)-L))| ≤ (L : ℤ) := by
        have := mem_range.mp hi
        rw [abs_le]
        omega
      exact_mod_cast hh'
    unfold g
    rw [← inner_sub_right, ← vec_sub]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [vec_norm, vec_norm, ← neg_sub, countNorm_neg]
    exact mul_le_mul_of_nonneg_left (h _ hi') (countNorm_nonneg _ _)
  rw [he, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 * (L : ℝ))⁻¹)]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_card_nsmul _ _ _ hu)) (by positivity)).trans_eq ?_
  rw [card_range, nsmul_eq_mul, Nat.cast_mul 2 L, Nat.cast_ofNat, inv_mul_cancel_left₀ (by positivity)]

theorem err_inner (hH : 0 < H) (hd : H ∣ Q) {a : ℕ} (ha : 0 < a) (x y : Arr Q)
    {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ i : ℤ, |(i:ℝ)| ≤ 2 * H → countNorm 2 (move 1 i y - y) ≤ D) :
    |⟪vec (err H a x), vec y⟫_ℝ| ≤ (2 ^ a + 2) * countNorm 2 x * D := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  have he : err H (b+1) x =
      ordinary Q H ((ordinary Q H ^ b) x) + (proj H x - x) := by
    rw [err_apply, pow_succ', Module.End.mul_apply]
    abel
  have hproj : ⟪vec (proj H x - x), vec y⟫_ℝ = ⟪vec x, vec (proj H y - y)⟫_ℝ := by
    rw [vec_sub, vec_sub, inner_sub_left, inner_sub_right, vec_proj, vec_proj, C_symm]
  have h₁ := ordinary_inner hH ((ordinary Q H ^ b) x) y h
  have h₂ := (abs_real_inner_le_norm (vec x) (vec (proj H y - y)))
  rw [vec_norm, vec_norm] at h₂
  have hh := coarse_error hH hd y hD (fun i hi => h i (by linarith))
  rw [he, show ∀ u v : Arr Q, vec (u + v) = vec u + vec v from fun _ _ => rfl,
    inner_add_left, hproj]
  refine (abs_add_le _ _).trans ?_
  have hxx := countNorm_nonneg 2 x
  have h₁' := h₁.trans (mul_le_mul_of_nonneg_right (ordinary_bound hH b x) hD)
  have h₂' := h₂.trans (mul_le_mul_of_nonneg_left hh hxx)
  rw [pow_succ]
  linarith [show 0 ≤ 2 ^ b * countNorm 2 x * D by positivity]


theorem difference_modulus (hL : 0 < L) (a : ℕ) (x : Arr Q) (i : ℤ) :
    let v := (ordinary Q L ^ a) x - x
    countNorm 2 (move 1 i v - v) ≤ (2 ^ a - 1) * (|(i:ℝ)| * (2 * (L:ℝ))⁻¹) * countNorm 2 x := by
  induction a with
  | zero => simp [countNorm_zero (by norm_num : (0 : ℝ) < 2)]
  | succ a ih =>
    let v := (ordinary Q L ^ a) x - x
    let u := avg 1 (2 * L) ((ordinary Q L ^ a) x)
    have he : (ordinary Q L ^ (a+1)) x - x = v - u := by
      rw [ordinary_step]
      unfold v u
      abel
    dsimp only
    rw [he, map_sub, show move 1 i v - move 1 i u - (v - u) =
      (move 1 i v - v) - (move 1 i u - u) by abel]
    refine (countNorm_sub_le (by norm_num) _ _).trans ?_
    have hh := avg_move (by norm_num : (1:ℝ) ≤ 2) (by simp : |(1 : ℝ)| = 1)
      (by omega : 0 < 2*L) ((ordinary Q L ^ a) x) i
    have hu := hh.trans (mul_le_mul_of_nonneg_left (ordinary_bound hL a x) (by positivity))
    refine (add_le_add ih hu).trans_eq ?_
    rw [pow_succ, Nat.cast_mul, Nat.cast_ofNat]
    ring

theorem err_modulus (_hH : 0 < H) (hL : 0 < L) (hd : L ∣ Q) (hHL : 2*H ≤ L)
    (a : ℕ) (x : Arr Q) {i : ℤ} (hi : |(i:ℝ)| ≤ 2 * H) :
    countNorm 2 (move 1 i (err L a x) - err L a x) ≤
      ((2 ^ a - 1) * (H / (L:ℝ)) + 2 * Real.sqrt (2 * H / (L:ℝ))) * countNorm 2 x := by
  let v := (ordinary Q L ^ a) x - x
  rw [err_apply, map_add, show move 1 i v + move 1 i (proj L x) - (v + proj L x) =
    (move 1 i v - v) + (move 1 i (proj L x) - proj L x) by abel]
  refine (countNorm_add_le (by norm_num) _ _).trans ?_
  have h₁ := difference_modulus hL a x i
  have h₂ := move_proj hL hd x (i := i) (by simpa using hi) hHL
  rw [Nat.cast_mul, Nat.cast_ofNat] at h₂
  rw [add_mul]
  refine add_le_add (h₁.trans ?_) h₂
  have he : |(i:ℝ)| * (2 * (L:ℝ))⁻¹ ≤ H / (L:ℝ) := by
    field_simp
    linarith
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))) (countNorm_nonneg _ _)


def modulus (a : ℕ) (d : ℝ) : ℝ := (2^a - 1) * d + 2 * Real.sqrt (2*d)

theorem modulus_nonneg (a : ℕ) {d : ℝ} (hd : 0 ≤ d) : 0 ≤ modulus a d :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) hd) (by positivity)

theorem cross_bound (hH : 0 < H) (hdH : H ∣ Q) (hL : 0 < L) (hdL : L ∣ Q)
    (hHL : 2*H ≤ L) {d : ℝ} (hrel : (H:ℝ) / L ≤ d) {a : ℕ} (ha : 0 < a) (x : Arr Q) :
    ⟪vec (err H a x), vec (err L a x)⟫_ℝ ≤
      (2^a + 2) * modulus a d * countNorm 2 x ^ 2 := by
  have hd : 0 ≤ d := (by positivity : 0 ≤ (H:ℝ) / L).trans hrel
  have hx := countNorm_nonneg 2 x
  have hh (i : ℤ) (hi : |(i:ℝ)| ≤ 2 * H) :
      countNorm 2 (move 1 i (err L a x) - err L a x) ≤ modulus a d * countNorm 2 x := by
    refine (err_modulus hH hL hdL hHL a x hi).trans ?_
    have hpos : 0 ≤ (2:ℝ)^a - 1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
    rw [mul_div_assoc, modulus]
    gcongr
  exact (le_abs_self _).trans ((err_inner hH hdH ha x _ (mul_nonneg (modulus_nonneg a hd) hx) hh).trans_eq
    (by ring))

theorem average_error {a s : ℕ} (ha : 0 < a) (hs : 0 < s) {d : ℝ} (hd : 0 ≤ d)
    (H : ℕ → ℕ) (hH : ∀ i < s, 0 < H i) (hdiv : ∀ i < s, H i ∣ Q)
    (hgap : ∀ i j, i < j → j < s → 2 * H i ≤ H j ∧ (H i : ℝ) / H j ≤ d)
    (x : Arr Q) :
    ‖(s:ℝ)⁻¹ • ∑ i ∈ range s, vec (err (H i) a x)‖ ≤
      Real.sqrt ((2^a + 2)^2 / (s:ℝ) + (2^a + 2) * modulus a d) * countNorm 2 x := by
  have hx := countNorm_nonneg 2 x
  have hm := modulus_nonneg a hd
  apply le_of_sq_le_sq _ (by positivity)
  have he (i : ℕ) (hi : i < s) :
      ‖vec (err (H i) a x)‖^2 ≤ (2^a + 2)^2 * countNorm 2 x ^ 2 := by
    rw [vec_norm, ← mul_pow]
    exact pow_le_pow_left₀ (countNorm_nonneg _ _) (err_bound (hH i hi) (hdiv i hi) a x) _
  have hg (i j : ℕ) (hij : i < j) (hj : j < s) :=
    cross_bound (hH i (hij.trans hj)) (hdiv i (hij.trans hj)) (hH j hj) (hdiv j hj)
      (hgap i j hij hj).1 (hgap i j hij hj).2 ha x
  refine (norm_average_sq_le (fun i => vec (err (H i) a x)) (by positivity) hs he hg).trans_eq ?_
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  ring

end SCSUpdate.SharpModel.Cycle
