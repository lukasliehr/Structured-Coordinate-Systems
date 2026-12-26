module

public import Lean_Code.Update.Models

@[expose] public section

/-!
# Energy identities for the multiscale Hilbert model

Scales are numbered from zero in increasing order of the averaging length.
The identities apply to real Hilbert spaces, including the underlying real
space of a complex Hilbert space.
-/
noncomputable section
set_option autoImplicit false
open Filter
open scoped InnerProductSpace Topology

namespace SCSUpdate.SharpModel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Weights of the averaged channels. -/
def theta (s i : ℕ) : ℝ := (2 * s - (2 * i + 1)) / (s : ℝ)^2

theorem theta_nonneg {i s : ℕ} (hi : i < s) : 0 ≤ theta s i := by
  have : (i : ℝ) + 1 ≤ s := by exact_mod_cast hi
  exact div_nonneg (by linarith) (sq_nonneg _)

theorem odd_sum (s : ℕ) :
    ∑ i ∈ Finset.range s, (2 * (i : ℝ) + 1) = (s : ℝ)^2 := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

theorem theta_sum {s : ℕ} (hs : 0 < s) : ∑ i ∈ Finset.range s, theta s i = 1 := by
  unfold theta
  rw [← Finset.sum_div, Finset.sum_sub_distrib, odd_sum, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, div_eq_iff (by positivity)]
  ring

/-- Only nestedness and self-adjointness on the chosen scales are needed. -/
structure Averages (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (s : ℕ) where
  C : ℕ → E → E
  symm : ∀ i < s, ∀ x y, ⟪C i x, y⟫_ℝ = ⟪x, C i y⟫_ℝ
  nested : ∀ i j, i ≤ j → j < s → ∀ x, C i (C j x) = C j x

namespace Averages
variable {s : ℕ} (A : Averages E s)

def V (x : E) : E := x - (s : ℝ)⁻¹ • ∑ i ∈ Finset.range s, A.C i x

theorem inner_eq {i : ℕ} (hi : i < s) (x : E) :
    ⟪x, A.C i x⟫_ℝ = ‖A.C i x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, A.symm i hi, A.nested i i le_rfl hi]

theorem inner_pair {i j : ℕ} (hij : i ≤ j) (hj : j < s) (x : E) :
    ⟪A.C i x, A.C j x⟫_ℝ = ‖A.C j x‖ ^ 2 := by
  rw [A.symm i (hij.trans_lt hj), A.nested i j hij hj, A.inner_eq hj]

theorem contraction {i : ℕ} (hi : i < s) (x : E) : ‖A.C i x‖ ≤ ‖x‖ := by
  have h := (le_abs_self _).trans (abs_real_inner_le_norm x (A.C i x))
  rw [A.inner_eq hi] at h
  nlinarith [norm_nonneg x, norm_nonneg (A.C i x)]

theorem norm_sum_sq {n : ℕ} (hn : n ≤ s) (x : E) :
    ‖∑ i ∈ Finset.range n, A.C i x‖ ^ 2 =
      ∑ i ∈ Finset.range n, (2 * (i : ℝ) + 1) * ‖A.C i x‖ ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, norm_add_sq_real, ih (by omega), sum_inner]
    have h : ∑ i ∈ Finset.range n, ⟪A.C i x, A.C n x⟫_ℝ = n * ‖A.C n x‖ ^ 2 := by
      rw [Finset.sum_congr rfl (fun i hi => A.inner_pair (Finset.mem_range.mp hi).le hn x),
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [h]
    ring

/-- Exact energy conservation for a high-pass channel and its nested averages. -/
theorem energy (x : E) :
    ‖A.V x‖ ^ 2 + ∑ i ∈ Finset.range s, theta s i * ‖A.C i x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [V, norm_sub_sq_real, real_inner_smul_right, inner_sum,
    Finset.sum_congr rfl (fun i hi => A.inner_eq (Finset.mem_range.mp hi) x),
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, A.norm_sum_sq le_rfl]
  have hw : ∑ i ∈ Finset.range s, theta s i * ‖A.C i x‖ ^ 2 =
      2 * (s : ℝ)⁻¹ * (∑ i ∈ Finset.range s, ‖A.C i x‖ ^ 2) -
        ((s : ℝ)⁻¹)^2 * ∑ i ∈ Finset.range s, (2 * (i : ℝ) + 1) * ‖A.C i x‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hs : 0 < s := Nat.zero_lt_of_lt (Finset.mem_range.mp hi)
    unfold theta
    field_simp
  rw [hw]
  ring

theorem coarse_bound (x : E) :
    ∑ i ∈ Finset.range s, theta s i * ‖A.C i x‖ ^ 2 ≤ ‖x‖ ^ 2 :=
  (le_add_of_nonneg_left (sq_nonneg _)).trans_eq (A.energy x)

theorem V_bound (x : E) : ‖A.V x‖ ≤ ‖x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  have he := A.energy x
  exact (le_add_of_nonneg_right (Finset.sum_nonneg fun i hi =>
    mul_nonneg (theta_nonneg (Finset.mem_range.mp hi)) (sq_nonneg _))).trans_eq he


/-- Relative errors of squared energies in each coarse channel pass to their
weighted sum with the same constant. -/
theorem energy_approx (x : E) {ε : ℝ} (he : 0 ≤ ε) (u : ℕ → ℝ)
    (hu : ∀ i < s, |u i - ‖A.C i x‖ ^ 2| ≤ ε * ‖A.C i x‖ ^ 2) :
    |‖A.V x‖ ^ 2 + ∑ i ∈ Finset.range s, theta s i * u i - ‖x‖ ^ 2| ≤ ε * ‖x‖ ^ 2 := by
  have hdiff : ‖A.V x‖ ^ 2 + ∑ i ∈ Finset.range s, theta s i * u i - ‖x‖ ^ 2 =
      ∑ i ∈ Finset.range s, theta s i * (u i - ‖A.C i x‖ ^ 2) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    linarith [A.energy x]
  rw [hdiff]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (A.coarse_bound x) he))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hp := theta_nonneg (Finset.mem_range.mp hi)
  rw [abs_mul, abs_of_nonneg hp, mul_left_comm ε]
  exact mul_le_mul_of_nonneg_left (hu i (Finset.mem_range.mp hi)) hp

end Averages

/-- The diagonal contributes only linearly in the number of scales. -/
theorem sum_norm_sq_le (f : ℕ → E) {M D : ℝ} (hD : 0 ≤ D) {s : ℕ}
    (hM : ∀ i < s, ‖f i‖ ^ 2 ≤ M)
    (hcross : ∀ i j, i < j → j < s → ⟪f i, f j⟫_ℝ ≤ D) :
    ‖∑ i ∈ Finset.range s, f i‖ ^ 2 ≤ s * M + (s : ℝ)^2 * D := by
  induction s with
  | zero => simp
  | succ n ih =>
    have hsum : ∑ i ∈ Finset.range n, ⟪f i, f n⟫_ℝ ≤ n * D := by
      simpa only [Finset.card_range, nsmul_eq_mul] using
        Finset.sum_le_card_nsmul (Finset.range n) (fun i => ⟪f i, f n⟫_ℝ) D
          (fun i hi => hcross i n (Finset.mem_range.mp hi) (Nat.lt_succ_self _))
    have ih' := ih (fun i hi => hM i (by omega)) (fun i j hij hj => hcross i j hij (by omega))
    rw [Finset.sum_range_succ, norm_add_sq_real, sum_inner, Nat.cast_succ]
    linarith [hM n (Nat.lt_succ_self n)]

theorem norm_average_sq_le (f : ℕ → E) {M D : ℝ} (hD : 0 ≤ D) {s : ℕ} (hs : 0 < s)
    (hM : ∀ i < s, ‖f i‖ ^ 2 ≤ M)
    (hcross : ∀ i j, i < j → j < s → ⟪f i, f j⟫_ℝ ≤ D) :
    ‖(s : ℝ)⁻¹ • ∑ i ∈ Finset.range s, f i‖ ^ 2 ≤ M / s + D := by
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  refine (mul_le_mul_of_nonneg_left (sum_norm_sq_le f hD hM hcross) (sq_nonneg _)).trans_eq ?_
  field_simp

/-- Comparison for the mean of self-adjoint errors at separated scales. -/
theorem norm_average_le (A : ℕ → E → E) {C δ : ℝ} (hδ : 0 ≤ δ) {s : ℕ} (hs : 0 < s)
    (hsymm : ∀ i < s, ∀ x y, ⟪A i x, y⟫_ℝ = ⟪x, A i y⟫_ℝ)
    (hC : ∀ i < s, ∀ x, ‖A i x‖ ≤ C * ‖x‖)
    (hcross : ∀ i j, i < j → j < s → ∀ x, ‖A i (A j x)‖ ≤ δ * ‖x‖) (x : E) :
    ‖(s : ℝ)⁻¹ • ∑ i ∈ Finset.range s, A i x‖ ≤ Real.sqrt (C ^ 2 / s + δ) * ‖x‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  have hM (i : ℕ) (hi : i < s) : ‖A i x‖ ^ 2 ≤ C ^ 2 * ‖x‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hC i hi x) _
  have hD (i j : ℕ) (hij : i < j) (hj : j < s) : ⟪A i x, A j x⟫_ℝ ≤ δ * ‖x‖ ^ 2 := by
    rw [hsymm i (hij.trans hj)]
    refine (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans ?_)
    exact (mul_le_mul_of_nonneg_left (hcross i j hij hj x) (norm_nonneg _)).trans_eq (by ring)
  refine (norm_average_sq_le (fun i => A i x) (by positivity) hs hM hD).trans_eq ?_
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  ring

end SCSUpdate.SharpModel
