module

public import Lean_Code.Update.UpdateTargets
public import Lean_Code.PositiveBiorthogonal.BasicLp

@[expose] public section

/-!
# Uniform smoothness at a finite interior exponent

On a compact scalar ball the derivative of the norm power is uniformly
continuous. The two linear terms in the estimates at opposite increments
cancel. Homogeneity and integration give a uniform bound on the Lp sphere.
-/
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter
open scoped ENNReal Topology

namespace SCSUpdate
variable {𝕜 : Type} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

namespace Gap

theorem scalar_unit {r ε : ℝ} (hr : 1 < r) (he : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ ∀ x y : 𝕜, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      ‖x + t • y‖ ^ r + ‖x - t • y‖ ^ r ≤ 2 * ‖x‖ ^ r + ε * t := by
  let f : 𝕜 → ℝ := fun x => ‖x‖ ^ r
  let D := fderiv ℝ f
  have hc : Continuous D := (contDiff_norm_rpow hr).continuous_fderiv one_ne_zero
  have hu := (isCompact_closedBall (0 : 𝕜) 2).uniformContinuousOn_of_continuous hc.continuousOn
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp hu (ε / 2) (half_pos he)
  let t := min 1 (δ / 2)
  have ht : 0 < t := lt_min one_pos (half_pos hδ)
  have ht1 : t ≤ 1 := min_le_left _ _
  have htδ : t < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
  refine ⟨t, ht, ?_⟩
  intro x y hx hy
  have hd (z : 𝕜) (hz : z ∈ Metric.closedBall x t) : ‖D z - D x‖ ≤ ε / 2 := by
    have hz' := Metric.mem_closedBall.mp hz
    rw [← dist_eq_norm]
    refine (hclose z ?_ x ?_ (hz'.trans_lt htδ)).le
    · exact Metric.mem_closedBall.mpr ((dist_triangle z x 0).trans (by rw [dist_zero_right]; linarith))
    · rw [Metric.mem_closedBall, dist_zero_right]
      linarith
  have h (z : 𝕜) (hz : ‖z‖ ≤ t) : f (x + z) - f x - D x z ≤ ε / 2 * t := by
    have hz' : x + z ∈ Metric.closedBall x t := by
      rwa [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    have h' := (convex_closedBall x t).norm_image_sub_le_of_norm_fderiv_le'
      (f := f) (𝕜 := ℝ) (fun u _ => differentiable_norm_rpow hr u) hd
      (Metric.mem_closedBall_self ht.le) hz'
    rw [add_sub_cancel_left, Real.norm_eq_abs] at h'
    exact (le_abs_self _).trans (h'.trans (mul_le_mul_of_nonneg_left hz (half_pos he).le))
  have hs : ‖t • y‖ ≤ t := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    exact mul_le_of_le_one_right ht.le hy
  have h₁ := h _ hs
  have h₂ := h (-(t • y)) (by rwa [norm_neg])
  rw [← sub_eq_add_neg, map_neg] at h₂
  change f (x + t • y) + f (x - t • y) ≤ 2 * f x + ε * t
  linarith

theorem scalar_power {r ε : ℝ} (hr : 1 < r) (he : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ ∀ x y : 𝕜,
      ‖x + t • y‖ ^ r + ‖x - t • y‖ ^ r ≤
        2 * ‖x‖ ^ r + (ε * t) * (‖x‖ ^ r + ‖y‖ ^ r) := by
  obtain ⟨t, ht, h⟩ := scalar_unit (𝕜 := 𝕜) hr he
  refine ⟨t, ht, ?_⟩
  intro x y
  let m := max ‖x‖ ‖y‖
  have hx : ‖x‖ ≤ m := le_max_left _ _
  have hy : ‖y‖ ≤ m := le_max_right _ _
  rcases ((norm_nonneg x).trans hx).eq_or_lt with hm | hm
  · have hx0 := norm_le_zero_iff.mp (hx.trans_eq hm.symm)
    have hy0 := norm_le_zero_iff.mp (hy.trans_eq hm.symm)
    simp [hx0, hy0, Real.zero_rpow (zero_lt_one.trans hr).ne']
  have hu (z : 𝕜) (hz : ‖z‖ ≤ m) : ‖m⁻¹ • z‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hm),
      inv_mul_le_iff₀ hm, mul_one]
    exact hz
  have hscale (z : 𝕜) : m ^ r * ‖m⁻¹ • z‖ ^ r = ‖z‖ ^ r := by
    rw [← Real.mul_rpow hm.le (norm_nonneg _), ← Real.norm_of_nonneg hm.le,
      ← norm_smul, Real.norm_of_nonneg hm.le, smul_inv_smul₀ hm.ne']
  have hb := mul_le_mul_of_nonneg_left (h _ _ (hu _ hx) (hu _ hy)) (Real.rpow_nonneg hm.le r)
  rw [smul_comm t m⁻¹, ← smul_add, ← smul_sub, mul_add, mul_add, mul_left_comm _ (2 : ℝ),
    hscale, hscale, hscale, mul_comm (m ^ r)] at hb
  refine hb.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (mul_pos he ht).le))
  rcases le_total ‖x‖ ‖y‖ with hxy | hyx
  · rw [show m = ‖y‖ from max_eq_right hxy]
    exact le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _)
  · rw [show m = ‖x‖ from max_eq_left hyx]
    exact le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _)

theorem mean_le {a b r c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 1 < r) (hc : 0 ≤ c)
    (h : a ^ r + b ^ r ≤ 2 + c) : a + b ≤ 2 + c := by
  by_cases hm : 1 ≤ (1/2 : ℝ) * a + (1/2 : ℝ) * b
  · have hm' := Real.self_le_rpow_of_one_le hm hr.le
    have hconv := (convexOn_rpow hr.le).2 (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr hb)
      (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
    simp only [smul_eq_mul] at hconv
    linarith
  · linarith

end Gap

/-- The Lp norm admits a uniform symmetric difference estimate on its unit sphere. -/
theorem lp_smooth (hp : 1 < p) (hf : p < ∞) {ε : ℝ} (he : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ ∀ x y : L 𝕜 p, ‖x‖ = 1 → ‖y‖ ≤ 1 →
      ‖x + t • y‖ + ‖x - t • y‖ ≤ 2 + ε * t := by
  have hr : 1 < p.toReal := by simpa using (ENNReal.toReal_lt_toReal (by simp) hf.ne).mpr hp
  have hp0 := (zero_lt_one.trans hp).ne'
  obtain ⟨t, ht, hs⟩ := Gap.scalar_power (𝕜 := 𝕜) hr (half_pos he)
  refine ⟨t, ht, ?_⟩
  intro x y hx hy
  apply Gap.mean_le (norm_nonneg _) (norm_nonneg _) hr (mul_pos he ht).le
  have hI (z : L 𝕜 p) := (Lp.memLp z).integrable_norm_rpow hp0 hf.ne
  have h := integral_mono_ae ((hI (x + t • y)).add (hI (x - t • y)))
    (((hI x).const_mul 2).add (((hI x).add (hI y)).const_mul (ε / 2 * t))) (by
      filter_upwards [Lp.coeFn_add x (t • y), Lp.coeFn_sub x (t • y), Lp.coeFn_smul t y]
        with z hz hz' hsm
      simp only [hz, hz', hsm, Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
      exact hs _ _)
  rw [integral_add' (hI _) (hI _), integral_add' ((hI _).const_mul _)
    (((hI _).add (hI _)).const_mul _), integral_const_mul, integral_const_mul,
    integral_add' (hI x) (hI y)] at h
  simp only [← PositiveBiorthogonal.norm_rpow_eq_integral _ hp0 hf.ne, hx, Real.one_rpow] at h
  have hy' := Real.rpow_le_rpow (norm_nonneg _) hy (zero_lt_one.trans hr).le
  rw [Real.one_rpow] at hy'
  exact h.trans (by nlinarith [mul_le_of_le_one_right (mul_pos he ht).le hy'])

end SCSUpdate
