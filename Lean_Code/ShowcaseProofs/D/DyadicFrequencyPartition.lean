module

public import Mathlib

@[expose] public section

/-! The smooth annular partition used to localize the product multiplier. -/

noncomputable section
open Finset Filter Set
open scoped Topology

namespace ShowcaseProofs.D

def dyadicLowPass (u : ℝ) : ℝ := Real.smoothTransition ((4 - u ^ 2) / 3)

def dyadicAnnular (u : ℝ) : ℝ := dyadicLowPass u - dyadicLowPass (2 * u)

theorem dyadicLowPass_contDiff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) dyadicLowPass :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

theorem dyadicLowPass_eq_one {u : ℝ} (hu : |u| ≤ 1) : dyadicLowPass u = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have h := (sq_le_sq₀ (abs_nonneg u) (by norm_num : 0 ≤ (1 : ℝ))).mpr hu
  rw [sq_abs] at h
  linarith

theorem dyadicLowPass_eq_zero {u : ℝ} (hu : 2 ≤ |u|) : dyadicLowPass u = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have h := (sq_le_sq₀ (by norm_num : 0 ≤ (2 : ℝ)) (abs_nonneg u)).mpr hu
  rw [sq_abs] at h
  linarith

theorem dyadicLowPass_bounds (u : ℝ) : 0 ≤ dyadicLowPass u ∧ dyadicLowPass u ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem dyadicAnnular_contDiff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) dyadicAnnular :=
  dyadicLowPass_contDiff.sub (dyadicLowPass_contDiff.comp (contDiff_const.mul contDiff_id))

theorem dyadicAnnular_nonneg (u : ℝ) : 0 ≤ dyadicAnnular u := by
  apply sub_nonneg.mpr
  apply Real.smoothTransition.monotone
  nlinarith [sq_nonneg u]

theorem dyadicAnnular_eq_zero {u : ℝ} (h : |u| ≤ 1 / 2 ∨ 2 ≤ |u|) :
    dyadicAnnular u = 0 := by
  rcases h with a | a
  · rw [dyadicAnnular, dyadicLowPass_eq_one (a.trans (by norm_num)),
      dyadicLowPass_eq_one (show |2 * u| ≤ 1 by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        linarith), sub_self]
  · rw [dyadicAnnular, dyadicLowPass_eq_zero a, dyadicLowPass_eq_zero
      (show 2 ≤ |2 * u| by rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith),
      sub_self]

theorem dyadicAnnular_hasCompactSupport : HasCompactSupport dyadicAnnular := by
  refine (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).of_isClosed_subset isClosed_closure
    (closure_minimal ?_ isClosed_Icc)
  intro x hx
  exact abs_le.mp (le_of_not_gt fun h => hx (dyadicAnnular_eq_zero (Or.inr h.le)))

/-- The sum over indices from -N to N has only two endpoint terms. -/
theorem dyadicAnnular_sum_symmetric (N : ℕ) (u : ℝ) :
    ∑ k ∈ range (2 * N + 1), dyadicAnnular ((2 : ℝ) ^ ((N : ℤ) - k) * u) =
      dyadicLowPass ((2 : ℝ) ^ (-(N : ℤ)) * u) -
        dyadicLowPass ((2 : ℝ) ^ ((N : ℤ) + 1) * u) := by
  let F (k : ℕ) := dyadicLowPass ((2 : ℝ) ^ ((N : ℤ) + 1 - k) * u)
  calc
    _ = ∑ k ∈ range (2 * N + 1), (F (k + 1) - F k) := by
      apply sum_congr rfl
      intro k _
      unfold dyadicAnnular
      dsimp only [F]
      rw [show (N : ℤ) + 1 - ((k + 1 : ℕ) : ℤ) = (N : ℤ) - k by omega,
        show (N : ℤ) + 1 - k = 1 + ((N : ℤ) - k) by omega,
        zpow_add₀ (by norm_num), zpow_one, mul_assoc]
    _ = F (2 * N + 1) - F 0 := sum_range_sub F _
    _ = _ := by
      dsimp only [F]
      rw [show (N : ℤ) + 1 - ((2 * N + 1 : ℕ) : ℤ) = -(N : ℤ) by omega,
        Nat.cast_zero, sub_zero]

theorem dyadicAnnular_sum_bounds (N : ℕ) (u : ℝ) :
    0 ≤ (∑ k ∈ range (2 * N + 1), dyadicAnnular ((2 : ℝ) ^ ((N : ℤ) - k) * u)) ∧
      (∑ k ∈ range (2 * N + 1), dyadicAnnular ((2 : ℝ) ^ ((N : ℤ) - k) * u)) ≤ 1 := by
  refine ⟨sum_nonneg fun _ _ => dyadicAnnular_nonneg _, ?_⟩
  rw [dyadicAnnular_sum_symmetric]
  exact sub_le_iff_le_add.mpr ((dyadicLowPass_bounds _).2.trans (le_add_of_nonneg_right
    (dyadicLowPass_bounds _).1))

theorem dyadicAnnular_sum_eventually_one {u : ℝ} (hu : u ≠ 0) :
    ∀ᶠ N : ℕ in atTop,
      ∑ k ∈ range (2 * N + 1), dyadicAnnular ((2 : ℝ) ^ ((N : ℤ) - k) * u) = 1 := by
  have hpos : 0 < |u| := abs_pos.mpr hu
  obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt (max |u| (2 / |u|)) (by norm_num : (1 : ℝ) < 2)
  filter_upwards [eventually_ge_atTop L] with N hN
  have hlarge : max |u| (2 / |u|) ≤ (2 : ℝ) ^ N :=
    hL.le.trans (pow_le_pow_right₀ (by norm_num) hN)
  rw [dyadicAnnular_sum_symmetric, dyadicLowPass_eq_one, dyadicLowPass_eq_zero, sub_zero]
  · rw [abs_mul, abs_of_nonneg (by positivity), zpow_add₀ (by norm_num), zpow_natCast, zpow_one, ← pow_succ]
    apply (div_le_iff₀ hpos).mp
    exact (le_max_right _ _).trans (hlarge.trans (pow_le_pow_right₀ (by norm_num) (by omega)))
  · rw [abs_mul, abs_of_nonneg (by positivity), zpow_neg, zpow_natCast, inv_mul_eq_div]
    exact (div_le_one (by positivity)).mpr ((le_max_left _ _).trans hlarge)

end ShowcaseProofs.D
