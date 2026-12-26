module

public import Lean_Code.ShowcaseProofs.D.SmoothIndicator
public import Lean_Code.ShowcaseProofs.D.PowerVanishing
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

/-! The cutoff cosine power entering the one-position reproducing vector
(Showcase-D, lem:acxi(c)). -/

noncomputable section

open Set
open scoped Topology

namespace ShowcaseProofs.D

def cosinePower (s : ℕ) (x : ℝ) : ℝ :=
  Real.cos (Real.pi * x / 2) ^ (2 * s)

def truncatedCosinePower (s : ℕ) : ℝ → ℝ :=
  (Icc (-1 : ℝ) 1).indicator (cosinePower s)

theorem contDiff_cosinePower (s : ℕ) (r : WithTop ℕ∞) : ContDiff ℝ r (cosinePower s) := by
  unfold cosinePower
  fun_prop

private theorem cosinePower_frontier_zero {s i : ℕ} (hs : 0 < s) (hi : i ≤ s)
    (x : ℝ) (hx : x ∈ frontier (Icc (-1 : ℝ) 1)) : iteratedDeriv i (cosinePower s) x = 0 := by
  have hx' : x = -1 ∨ x = 1 := by simpa [frontier_Icc (by norm_num : (-1 : ℝ) ≤ 1)] using hx
  have hcos : Real.cos (Real.pi * x / 2) = 0 := by
    rcases hx' with rfl | rfl
    · rw [mul_neg, mul_one, neg_div, Real.cos_neg, Real.cos_pi_div_two]
    · rw [mul_one, Real.cos_pi_div_two]
  exact iteratedDeriv_pow_eq_zero_of_lt ((by fun_prop :
    ContDiff ℝ i (fun x : ℝ => Real.cos (Real.pi * x / 2))).contDiffAt)
    hcos (by omega : i < 2 * s)

theorem iteratedDeriv_truncatedCosinePower {s : ℕ} (hs : 0 < s) (i : ℕ) (hi : i ≤ s) :
    iteratedDeriv i (truncatedCosinePower s) =
      (Icc (-1 : ℝ) 1).indicator (iteratedDeriv i (cosinePower s)) :=
  iteratedDeriv_indicator_of_frontier _ (contDiff_cosinePower s _)
    (fun _ h => cosinePower_frontier_zero hs h) i hi

theorem contDiff_truncatedCosinePower {s : ℕ} (hs : 0 < s) :
    ContDiff ℝ s (truncatedCosinePower s) :=
  contDiff_indicator_of_frontier _ (contDiff_cosinePower s _)
    (fun _ h => cosinePower_frontier_zero hs h)

/-- The highest derivative of the truncated function is uniformly bounded. -/
theorem bounded_iteratedDeriv_truncatedCosinePower {s : ℕ} (hs : 0 < s) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x, ‖iteratedDeriv s (truncatedCosinePower s) x‖ ≤ D := by
  have hc := (contDiff_nat_iff_iteratedDeriv.mp (contDiff_cosinePower s s)).1 s le_rfl
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image
    (K := Icc (-1 : ℝ) 1) hc.norm.continuousOn
  refine ⟨max 0 C, le_max_left _ _, fun x => ?_⟩
  rw [iteratedDeriv_truncatedCosinePower hs s le_rfl]
  by_cases hx : x ∈ Icc (-1 : ℝ) 1
  · rw [indicator_of_mem hx]
    exact (hC ⟨x, hx, rfl⟩).trans (le_max_right _ _)
  · rw [indicator_of_notMem hx, norm_zero]
    exact le_max_left _ _

private theorem deriv_cosinePower (s : ℕ) (x : ℝ) :
    deriv (cosinePower s) x =
      ((2 * s : ℕ) : ℝ) * Real.cos (Real.pi * x / 2) ^ (2 * s - 1) *
        (-Real.sin (Real.pi * x / 2) * (Real.pi / 2)) := by
  have h₁ := ((hasDerivAt_id x).const_mul Real.pi).div_const 2
  have h₂ := (Real.hasDerivAt_cos (Real.pi * x / 2)).comp x h₁
  have h₃ := h₂.pow (2 * s)
  change deriv ((Real.cos ∘ fun y : ℝ => Real.pi * y / 2) ^ (2 * s)) x = _
  simpa only [Function.comp_apply, id_eq, mul_one] using h₃.deriv

theorem norm_deriv_truncatedCosinePower_le {s : ℕ} (hs : 0 < s) (x : ℝ) :
    ‖deriv (truncatedCosinePower s) x‖ ≤
      ((2 * s : ℕ) : ℝ) * (Real.pi / 2) ^ 2 * ‖x‖ := by
  have hD := iteratedDeriv_truncatedCosinePower hs 1 hs
  rw [iteratedDeriv_one, iteratedDeriv_one] at hD
  rw [hD]
  by_cases hx : x ∈ Icc (-1 : ℝ) 1
  · rw [indicator_of_mem hx, deriv_cosinePower, norm_mul, norm_mul, norm_mul, norm_pow,
      norm_neg, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ((2 * s : ℕ) : ℝ)),
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ Real.pi / 2)]
    have hcos : ‖Real.cos (Real.pi * x / 2)‖ ^ (2 * s - 1) ≤ 1 :=
      pow_le_one₀ (norm_nonneg _) (by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
    have hsin : ‖Real.sin (Real.pi * x / 2)‖ ≤ Real.pi / 2 * ‖x‖ := by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      simpa only [abs_div, abs_mul, abs_of_nonneg Real.pi_pos.le, Nat.abs_ofNat, mul_div_right_comm]
        using (Real.abs_sin_le_abs (x := Real.pi * x / 2))
    calc
      _ ≤ (((2 * s : ℕ) : ℝ) * 1) * ((Real.pi / 2 * ‖x‖) * (Real.pi / 2)) := by gcongr
      _ = _ := by ring
  · rw [indicator_of_notMem hx, norm_zero]
    positivity

/-- Comparing two sample points whose absolute values do not exceed |x|. -/
theorem norm_truncatedCosinePower_sub_le {s : ℕ} (hs : 0 < s) {x y : ℝ} (hy : |y| ≤ |x|) :
    ‖truncatedCosinePower s x - truncatedCosinePower s y‖ ≤
      (((2 * s : ℕ) : ℝ) * (Real.pi / 2) ^ 2 * |x|) * ‖x - y‖ := by
  let A := ((2 * s : ℕ) : ℝ) * (Real.pi / 2) ^ 2
  have hD : Differentiable ℝ (truncatedCosinePower s) :=
    (contDiff_truncatedCosinePower hs).differentiable (by exact_mod_cast hs.ne')
  have hA : 0 ≤ A := by positivity
  have hbound (z : ℝ) (hz : z ∈ Icc (-|x|) |x|) :
      ‖deriv (truncatedCosinePower s) z‖ ≤ A * |x| := by
    exact (norm_deriv_truncatedCosinePower_le hs z).trans
      (mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using abs_le.mpr hz)
        hA)
  exact Convex.norm_image_sub_le_of_norm_deriv_le (fun z _ => hD z) hbound (convex_Icc _ _)
    (abs_le.mp hy) (abs_le.mp le_rfl)

end ShowcaseProofs.D
