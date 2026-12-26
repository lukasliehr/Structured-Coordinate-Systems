module

public import Lean_Code.Update.SharpModelScales

@[expose] public section

/-!
# Bessel estimates at boundaries of dyadic averages

A prefix can split at most one cell at a given scale. The matrix of inner
products of the resulting fragments admits a geometric bound in the scale
difference. This gives a bound for the total boundary error independent of
the number of scales.
-/
noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace

namespace SCSUpdate.SharpModel

theorem geom_row (s : Finset ℕ) (i : ℕ) {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    ∑ j ∈ s, r ^ Nat.dist i j ≤ 2 * (1 - r)⁻¹ := by
  have hg := hasSum_geometric_of_lt_one hr hr1
  have h (u : Finset ℕ) (hu : Set.InjOn (Nat.dist i) (u : Set ℕ)) :
      ∑ j ∈ u, r ^ Nat.dist i j ≤ (1 - r)⁻¹ := by
    rw [← Finset.sum_image hu]
    exact (hg.summable.sum_le_tsum _ (fun j _ => pow_nonneg hr j)).trans_eq hg.tsum_eq
  rw [← Finset.sum_filter_add_sum_filter_not s (· < i), two_mul]
  apply add_le_add (h _ ?_) (h _ ?_)
  · intro j hj k hk he
    have := (Finset.mem_filter.mp hj).2
    have := (Finset.mem_filter.mp hk).2
    unfold Nat.dist at he
    omega
  · intro j hj k hk he
    have := (Finset.mem_filter.mp hj).2
    have := (Finset.mem_filter.mp hk).2
    unfold Nat.dist at he
    omega

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A row sum bound on the absolute Gram matrix bounds the synthesis norm. -/
theorem gram_synthesis {ι : Type*} (s : Finset ι) (v : ι → E) {B : ℝ}
    (h : ∀ i ∈ s, ∑ j ∈ s, |⟪v i, v j⟫_ℝ| ≤ B) (a : ι → ℝ) :
    ‖∑ i ∈ s, a i • v i‖ ^ 2 ≤ B * ∑ i ∈ s, (a i)^2 := by
  let G := fun i j => |⟪v i, v j⟫_ℝ| * (a i)^2
  have hb : ∑ i ∈ s, ∑ j ∈ s, G i j ≤ B * ∑ i ∈ s, (a i)^2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    unfold G
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (h i hi) (sq_nonneg _)
  have he (i j : ι) :
      ⟪a i • v i, a j • v j⟫_ℝ ≤ (G i j + G j i) / 2 := by
    simp only [real_inner_smul_left, real_inner_smul_right, G, real_inner_comm (v i) (v j)]
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul]
    nlinarith [mul_nonneg (abs_nonneg ⟪v i, v j⟫_ℝ) (sq_nonneg (|a i| - |a j|)),
      congrArg (fun t => |⟪v i, v j⟫_ℝ| * t) (sq_abs (a i)),
      congrArg (fun t => |⟪v i, v j⟫_ℝ| * t) (sq_abs (a j))]
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp only [inner_sum]
  refine (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => he i j))).trans ?_
  simp only [← Finset.sum_div, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => G j i)]
  linarith

theorem gram_bessel {ι : Type*} (s : Finset ι) (v : ι → E) {B : ℝ}
    (h : ∀ i ∈ s, ∑ j ∈ s, |⟪v i, v j⟫_ℝ| ≤ B) (hB : 0 ≤ B) (x : E) :
    ∑ i ∈ s, ⟪x, v i⟫_ℝ ^ 2 ≤ B * ‖x‖ ^ 2 := by
  let a := fun i => ⟪x, v i⟫_ℝ
  let y := ∑ i ∈ s, a i • v i
  have he : ⟪x, y⟫_ℝ = ∑ i ∈ s, a i ^ 2 := by
    simp only [y, a, inner_sum, real_inner_smul_right, sq]
  have hi := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm x y) 2
  rw [sq_abs, he, mul_pow] at hi
  have hu : ‖y‖ ^ 2 ≤ B * ∑ i ∈ s, a i ^ 2 := gram_synthesis s v h a
  change ∑ i ∈ s, (a i)^2 ≤ _
  by_contra! hbad
  have hp : 0 < ∑ i ∈ s, a i ^ 2 := (mul_nonneg hB (sq_nonneg _)).trans_lt hbad
  have hh := hi.trans (mul_le_mul_of_nonneg_left hu (sq_nonneg _))
  nlinarith [mul_lt_mul_of_pos_right hbad hp]


theorem geom_bessel (s : Finset ℕ) {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1)
    (v : ℕ → E) (hv : ∀ i ∈ s, ∀ j ∈ s, |⟪v i, v j⟫_ℝ| ≤ r ^ Nat.dist i j) (x : E) :
    ∑ i ∈ s, ⟪x, v i⟫_ℝ ^ 2 ≤ 2 * (1 - r)⁻¹ * ‖x‖ ^ 2 := by
  apply gram_bessel s v _ (by have := sub_pos.mpr hr1; positivity)
  exact fun i hi => (Finset.sum_le_sum (hv i hi)).trans (geom_row s i hr hr1)

/-- The only changed term at each scale is the product of the two fragments. -/
theorem guard_change (s : Finset ℕ) (u v : ℕ → E) (x : E) (a b : ℕ → ℝ)
    (h : ∀ i ∈ s, |a i - b i| ≤ 4 * |⟪x, u i⟫_ℝ| * |⟪x, v i⟫_ℝ|)
    {U V : ℝ} (hu : ∑ i ∈ s, ⟪x, u i⟫_ℝ ^ 2 ≤ U)
    (hv : ∑ i ∈ s, ⟪x, v i⟫_ℝ ^ 2 ≤ V) :
    |∑ i ∈ s, a i - ∑ i ∈ s, b i| ≤ 2 * U + 2 * V := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left hu (by norm_num : (0 : ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left hv (by norm_num : (0 : ℝ) ≤ 2)))
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => (h i hi).trans ?_
  nlinarith [sq_nonneg (|⟪x, u i⟫_ℝ| - |⟪x, v i⟫_ℝ|),
    sq_abs ⟪x, u i⟫_ℝ, sq_abs ⟪x, v i⟫_ℝ]

theorem guard_change_geom (s : Finset ℕ) {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1)
    (u v : ℕ → E) (x : E) (a b : ℕ → ℝ)
    (hu : ∀ i ∈ s, ∀ j ∈ s, |⟪u i, u j⟫_ℝ| ≤ r ^ Nat.dist i j)
    (hv : ∀ i ∈ s, ∀ j ∈ s, |⟪v i, v j⟫_ℝ| ≤ r ^ Nat.dist i j)
    (h : ∀ i ∈ s, a i - b i = -4 * ⟪x, u i⟫_ℝ * ⟪x, v i⟫_ℝ) (T : ℝ) :
    |T ^ 2 / s.card * (∑ i ∈ s, a i) - T ^ 2 / s.card * (∑ i ∈ s, b i)| ≤
      T ^ 2 / s.card * (8 * (1 - r)⁻¹) * ‖x‖ ^ 2 := by
  have he := guard_change s u v x a b (fun i hi => by
      rw [h i hi, abs_mul, abs_mul]
      norm_num) (geom_bessel s hr hr1 u hu x) (geom_bessel s hr hr1 v hv x)
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ T ^ 2 / s.card)]
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by ring)

/-- Control shots against an arbitrary signal by its first differences plus
two endpoint terms. For alternating fragments the antiderivative is locally
bounded independently of the fragment length. -/
theorem bessel_via_difference (s : Finset ℕ) {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1)
    (v : ℕ → E) (x y : E) (L : ℝ) (a : ℕ → ℝ)
    (hv : ∀ i ∈ s, ∀ j ∈ s, |⟪v i, v j⟫_ℝ| ≤ r ^ Nat.dist i j)
    (h : ∀ i ∈ s, |a i - ⟪x, v i⟫_ℝ| ≤ r ^ i * L * ‖y‖) :
    ∑ i ∈ s, a i ^ 2 ≤ 4 * (1 - r)⁻¹ * ‖x‖ ^ 2 +
      2 * (1 - r ^ 2)⁻¹ * L ^ 2 * ‖y‖ ^ 2 := by
  have hg := hasSum_geometric_of_lt_one (sq_nonneg r)
    (by nlinarith : r ^ 2 < 1)
  have hc : ∑ i ∈ s, (r ^ 2) ^ i ≤ (1 - r ^ 2)⁻¹ :=
    (hg.summable.sum_le_tsum _ (fun _ _ => by positivity)).trans_eq hg.tsum_eq
  have hsum : ∑ i ∈ s, a i ^ 2 ≤
      2 * (∑ i ∈ s, ⟪x, v i⟫_ℝ ^ 2) + 2 * (∑ i ∈ s, (r ^ 2) ^ i) * L ^ 2 * ‖y‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    have hh := pow_le_pow_left₀ (abs_nonneg _) (h i hi) 2
    rw [sq_abs, mul_pow, mul_pow, ← pow_mul, mul_comm i 2, pow_mul] at hh
    nlinarith [sq_nonneg (a i - 2 * ⟪x, v i⟫_ℝ)]
  refine hsum.trans (add_le_add ?_ ?_)
  · linarith [geom_bessel s hr hr1 v hv x]
  · gcongr

end SCSUpdate.SharpModel
