module

public import Lean_Code.Update.SharpModelDyadic

@[expose] public section

/-!
# Geometrically weighted Haar energies

The difference between neighboring block averages gives an orthogonal
resolution. A weight close to one at each scale permits exponentially large
overall distortion while retaining uniform control of individual cuts.
-/

noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace

namespace SCSUpdate.SharpModel.Dyadic

theorem weighted_geom {q : ℝ} (h₁ : 8/9 ≤ q) (h₂ : q ≤ 9/8) (i j : ℕ) :
    q ^ i * (1/2 : ℝ) ^ Nat.dist i j ≤ ((3/4 : ℝ) ^ Nat.dist i j)^2 * q ^ j := by
  have hq : 0 ≤ q := by linarith
  rw [← pow_mul, mul_comm _ (2 : ℕ), pow_mul]
  rcases le_total j i with h | h
  · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le h]
    nth_rw 1 [← Nat.sub_add_cancel h]
    rw [pow_add, mul_right_comm, ← mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)
  · rw [Nat.dist_eq_sub_of_le h]
    have he := pow_add q (j-i) i
    rw [Nat.sub_add_cancel h] at he
    rw [he, ← mul_assoc, ← mul_pow, mul_comm (q ^ i)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by linarith) _) (by positivity)

theorem weighted_sum {q : ℝ} (h₁ : 8/9 ≤ q) (h₂ : q ≤ 9/8)
    (s t : Finset ℕ) (u : ℕ → ℕ → ℝ) (b : ℕ → ℝ)
    (hb : ∀ j ∈ t, 0 ≤ b j)
    (hu : ∀ i ∈ s, ∀ j ∈ t, u i j ^ 2 ≤ 2 * (1/2 : ℝ) ^ Nat.dist i j * b j) :
    ∑ i ∈ s, q ^ i * (∑ j ∈ t, u i j)^2 ≤ 128 * ∑ j ∈ t, q ^ j * b j := by
  have hq : 0 ≤ q := by linarith
  let w (i j : ℕ) := (3/4 : ℝ) ^ Nat.dist i j
  have hw (i : ℕ) (a : Finset ℕ) : ∑ j ∈ a, w i j ≤ 8 :=
    (geom_row a i (by norm_num : (0 : ℝ) ≤ 3/4) (by norm_num)).trans (by norm_num)
  have he (i : ℕ) (hi : i ∈ s) :
      q ^ i * (∑ j ∈ t, u i j)^2 ≤
        8 * ∑ j ∈ t, w i j * (2 * q ^ j * b j) := by
    let r := Real.sqrt (q ^ i)
    have hsq : ∀ j ∈ t, (r * u i j)^2 ≤ w i j * (w i j * (2 * q ^ j * b j)) := by
      intro j hj
      rw [mul_pow, show r^2 = q^i from Real.sq_sqrt (by positivity)]
      refine (mul_le_mul_of_nonneg_left (hu i hi j hj) (by positivity : 0 ≤ q^i)).trans ?_
      calc
        _ = 2 * (q ^ i * (1/2 : ℝ) ^ Nat.dist i j) * b j := by ring
        _ ≤ 2 * ((w i j)^2 * q ^ j) * b j :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (weighted_geom h₁ h₂ i j) (by norm_num)) (hb j hj)
        _ = _ := by ring
    have hu' := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul t
      (fun j _ => show 0 ≤ w i j by unfold w; positivity)
      (fun j hj => show 0 ≤ w i j * (2 * q ^ j * b j) by
        have := hb j hj; unfold w; positivity) hsq
    rw [← Finset.mul_sum, mul_pow, show r^2 = q^i from Real.sq_sqrt (by positivity)] at hu'
    refine hu'.trans (mul_le_mul_of_nonneg_right (hw i t) ?_)
    exact Finset.sum_nonneg fun j hj => by have := hb j hj; unfold w; positivity
  refine (Finset.sum_le_sum he).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  rw [← Finset.sum_mul]
  have hsw : ∑ i ∈ s, w i j ≤ 8 := by
    simpa only [w, Nat.dist_comm j] using hw j s
  have hbj := hb j hj
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hsw (by positivity : 0 ≤ 2 * q ^ j * b j))
    (by norm_num : (0 : ℝ) ≤ 8)).trans_eq ?_
  ring

variable {N m : ℕ}

def layers (m j : ℕ) (x : Vec N) : Vec N :=
  if j < m then C (2^j) x - C (2^(j+1)) x else C (2^j) x

def W (m : ℕ) (q : ℝ) (x : Vec N) : ℝ :=
  ∑ j ∈ Finset.range (m+1), q^j * ‖layers m j x‖^2

theorem layers_sum (m : ℕ) (x : Vec N) :
    ∑ j ∈ Finset.range (m+1), layers m j x = x := by
  have hl (j : ℕ) (hj : j ∈ Finset.range m) :
      layers m j x = C (2^j) x - C (2^(j+1)) x := ite_eq_left (Finset.mem_range.mp hj)
  rw [Finset.sum_range_succ, Finset.sum_congr rfl hl]
  rw [Finset.sum_range_sub' (fun j => C (2^j) x), layers, ite_eq_right (lt_irrefl _),
    sub_add_cancel, pow_zero, C_one]

theorem layers_norm (hd : 2^m ∣ N) (x : Vec N) {j : ℕ} (hj : j < m) :
    ‖layers m j x‖ ^ 2 = ‖C (2^j) x‖ ^ 2 - ‖C (2^(j+1)) x‖ ^ 2 := by
  have he : ⟪C (2^j) x, C (2^(j+1)) x⟫_ℝ = ‖C (2^(j+1)) x‖ ^ 2 := by
    let A := averages (m+1) N (fun i => 2^i) (fun _ _ => by positivity)
      (fun i hi => (pow_dvd_pow _ (by omega : i ≤ m)).trans hd)
      (fun _ _ hij _ => pow_dvd_pow _ hij)
    exact A.inner_pair (Nat.le_succ j) (Nat.succ_lt_succ hj) x
  rw [layers, ite_eq_left hj, norm_sub_sq_real, he]
  ring

theorem W_alt (hd : 2^m ∣ N) (q : ℝ) (x : Vec N) :
    W m q x = ‖x‖^2 + (q - 1) * ∑ j ∈ Finset.range m, q^j * ‖C (2^(j+1)) x‖^2 := by
  let f (j : ℕ) := q ^ j * ‖C (2 ^ j) x‖ ^ 2
  have he (j : ℕ) (hj : j ∈ Finset.range m) :
      q ^ j * ‖layers m j x‖ ^ 2 = (f j - f (j+1)) +
        (q - 1) * (q ^ j * ‖C (2 ^ (j+1)) x‖ ^ 2) := by
    rw [layers_norm hd x (Finset.mem_range.mp hj)]
    unfold f
    rw [pow_succ q]
    ring
  rw [W, Finset.sum_range_succ, Finset.sum_congr rfl he, Finset.sum_add_distrib,
    Finset.sum_range_sub' f, ← Finset.mul_sum, layers, ite_eq_right (lt_irrefl _)]
  simp only [f, pow_zero, C_one]
  ring

theorem W_unweighted (hd : 2^m ∣ N) (x : Vec N) :
    ∑ j ∈ Finset.range (m+1), ‖layers m j x‖ ^ 2 = ‖x‖ ^ 2 := by
  simpa [W] using W_alt hd 1 x

theorem W_nonneg (m : ℕ) {q : ℝ} (hq : 0 ≤ q) (x : Vec N) : 0 ≤ W m q x :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem W_lower (hd : 2^m ∣ N) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) (x : Vec N) :
    q ^ m * ‖x‖^2 ≤ W m q x := by
  rw [← W_unweighted hd x, Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one hq hq' (Nat.le_of_lt_succ (Finset.mem_range.mp hi))) (sq_nonneg _)

theorem W_upper (hd : 2^m ∣ N) {q : ℝ} (hq : 1 ≤ q) (x : Vec N) :
    W m q x ≤ q ^ m * ‖x‖^2 := by
  rw [← W_unweighted hd x, Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hq (Nat.le_of_lt_succ (Finset.mem_range.mp hi))) (sq_nonneg _)


end SCSUpdate.SharpModel.Dyadic
