module

public import Lean_Code.ShowcaseProofs.D.BandGeometric

@[expose] public section

/-! Dyadic kernel scaling estimates for the signed bands in `Showcase-D.tex`, `ft:bands`. -/

open scoped BigOperators

namespace ShowcaseProofs.D

/-- The finite signed sum of dyadically scaled copies of a kernel profile. -/
noncomputable def signedBandKernel (J : Finset ℤ) (ε : ℤ → ℝ) (H : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∑ j ∈ J, (ε j : ℂ) * (((2 : ℝ) ^ j : ℝ) : ℂ) * H ((2 : ℝ) ^ j * x)

theorem hasDerivAt_signedBandKernel (J : Finset ℤ) (ε : ℤ → ℝ) {H : ℝ → ℂ}
    (hH : Differentiable ℝ H) (x : ℝ) :
    HasDerivAt (signedBandKernel J ε H)
      (∑ j ∈ J, (ε j : ℂ) * (((2 : ℝ) ^ j : ℝ) : ℂ) ^ 2 * deriv H ((2 : ℝ) ^ j * x)) x := by
  unfold signedBandKernel
  apply HasDerivAt.fun_sum
  intro j _
  let d : ℝ := (2 : ℝ) ^ j
  have hlin : HasDerivAt (fun y : ℝ => d * y) d x := by
    simpa only [mul_one, id_eq] using (hasDerivAt_id x).const_mul d
  have hcomp := (hH (d * x)).hasDerivAt.scomp x hlin
  simpa only [Function.comp_def, Complex.real_smul, pow_two, mul_assoc] using
    hcomp.const_mul ((ε j : ℂ) * (d : ℂ))

theorem differentiable_signedBandKernel (J : Finset ℤ) (ε : ℤ → ℝ) {H : ℝ → ℂ}
    (hH : Differentiable ℝ H) : Differentiable ℝ (signedBandKernel J ε H) :=
  fun x => (hasDerivAt_signedBandKernel J ε hH x).differentiableAt

private theorem norm_scaled_band_sum_le (J : Finset ℤ) (ε : ℤ → ℝ) (Q : ℝ → ℂ)
    (hε : ∀ j ∈ J, |ε j| ≤ 1) {C : ℝ} (hC : 0 ≤ C)
    (hQ : ∀ x, ‖Q x‖ ≤ C / (1 + |x|) ^ 3)
    {r : ℕ} (hr₁ : 1 ≤ r) (hr₂ : r ≤ 2) {x : ℝ} (hx : x ≠ 0) :
    ‖∑ j ∈ J, (ε j : ℂ) * (((2 : ℝ) ^ j : ℝ) : ℂ) ^ r * Q ((2 : ℝ) ^ j * x)‖ ≤
      4 * C / |x| ^ r := by
  let d (j : ℤ) : ℝ := (2 : ℝ) ^ j
  have hd (j : ℤ) : 0 < d j := zpow_pos (by norm_num) j
  have hxabs : 0 < |x| := abs_pos.mpr hx
  let w (j : ℤ) : ℝ := (d j * |x|) ^ r / (1 + d j * |x|) ^ 3
  have hterm (j : ℤ) (hj : j ∈ J) :
      ‖(ε j : ℂ) * (d j : ℂ) ^ r * Q (d j * x)‖ ≤ (C / |x| ^ r) * w j := by
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hd j)]
    have hprof : ‖Q (d j * x)‖ ≤ C / (1 + d j * |x|) ^ 3 := by
      simpa only [abs_mul, abs_of_pos (hd j)] using hQ (d j * x)
    calc
      _ = |ε j| * (d j ^ r * ‖Q (d j * x)‖) := by rw [mul_assoc]
      _ ≤ d j ^ r * ‖Q (d j * x)‖ := mul_le_of_le_one_left (by positivity) (hε j hj)
      _ ≤ d j ^ r * (C / (1 + d j * |x|) ^ 3) :=
        mul_le_mul_of_nonneg_left hprof (by positivity)
      _ = (C / |x| ^ r) * w j := by
        dsimp [w]
        rw [mul_pow]
        field_simp
  calc
    _ ≤ ∑ j ∈ J, ‖(ε j : ℂ) * (d j : ℂ) ^ r * Q (d j * x)‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ J, (C / |x| ^ r) * w j := Finset.sum_le_sum hterm
    _ = (C / |x| ^ r) * ∑ j ∈ J, w j := by rw [Finset.mul_sum]
    _ ≤ (C / |x| ^ r) * 4 :=
      mul_le_mul_of_nonneg_left (dyadic_decay_sum_le J hxabs hr₁ hr₂) (by positivity)
    _ = _ := by rw [div_mul_eq_mul_div, mul_comm C]

/-- The scaled signed kernel obeys the uniform size bound away from the origin. -/
theorem norm_signedBandKernel_le (J : Finset ℤ) (ε : ℤ → ℝ) (H : ℝ → ℂ)
    (hε : ∀ j ∈ J, |ε j| ≤ 1) {C : ℝ} (hC : 0 ≤ C)
    (hH : ∀ x, ‖H x‖ ≤ C / (1 + |x|) ^ 3) {x : ℝ} (hx : x ≠ 0) :
    ‖signedBandKernel J ε H x‖ ≤ 4 * C / |x| := by
  simpa only [signedBandKernel, pow_one] using
    norm_scaled_band_sum_le J ε H hε hC hH (r := 1) (by decide) (by decide) hx

/-- The differentiated scaled kernel obeys the uniform derivative bound away from the origin. -/
theorem norm_deriv_signedBandKernel_le (J : Finset ℤ) (ε : ℤ → ℝ) {H : ℝ → ℂ}
    (hε : ∀ j ∈ J, |ε j| ≤ 1) {C : ℝ} (hC : 0 ≤ C) (hH : Differentiable ℝ H)
    (hderiv : ∀ x, ‖deriv H x‖ ≤ C / (1 + |x|) ^ 3) {x : ℝ} (hx : x ≠ 0) :
    ‖deriv (signedBandKernel J ε H) x‖ ≤ 4 * C / |x| ^ 2 := by
  rw [(hasDerivAt_signedBandKernel J ε hH x).deriv]
  exact norm_scaled_band_sum_le J ε (deriv H) hε hC hderiv (by decide) (by decide) hx

end ShowcaseProofs.D
