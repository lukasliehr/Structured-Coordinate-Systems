module

public import Lean_Code.ShowcaseProofs.D.CyclicOperator
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

/-! The range and lower size bound of the cyclic symbol in `Showcase-D.tex`, `ft:cycsym`. -/

namespace ShowcaseProofs.D

/-- The basic damped symbol before taking a fractional power. -/
noncomputable def cyclicSymbol (N : ℕ) (v : ℝ) : ℂ :=
  1 - (cycleDamping N : ℂ) * Complex.exp ((-(2 * Real.pi * v) : ℝ) * Complex.I)

theorem cyclicSymbol_re (N : ℕ) (v : ℝ) :
    (cyclicSymbol N v).re = 1 - cycleDamping N * Real.cos (2 * Real.pi * v) := by
  rw [cyclicSymbol, Complex.sub_re, Complex.one_re, Complex.re_ofReal_mul,
    Complex.exp_ofReal_mul_I_re, Real.cos_neg]

private theorem cyclicSymbol_im (N : ℕ) (v : ℝ) :
    (cyclicSymbol N v).im = cycleDamping N * Real.sin (2 * Real.pi * v) := by
  rw [cyclicSymbol, Complex.sub_im, Complex.one_im, Complex.im_ofReal_mul,
    Complex.exp_ofReal_mul_I_im, Real.sin_neg]
  ring

/-- The symbol lies in the open right half-plane at every real frequency. -/
theorem cyclicSymbol_re_pos (N : ℕ) [NeZero N] (v : ℝ) : 0 < (cyclicSymbol N v).re := by
  rw [cyclicSymbol_re]
  have hcos := mul_le_mul_of_nonneg_left (Real.cos_le_one (2 * Real.pi * v)) (cycleDamping_pos N).le
  linarith [cycleDamping_lt_one N]

theorem cyclicSymbol_norm_sq (N : ℕ) (v : ℝ) :
    ‖cyclicSymbol N v‖ ^ 2 =
      (1 - cycleDamping N) ^ 2 + 4 * cycleDamping N * Real.sin (Real.pi * v) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, cyclicSymbol_re, cyclicSymbol_im]
  have htrig := Real.sin_sq_add_cos_sq (2 * Real.pi * v)
  have hcos : Real.cos (2 * Real.pi * v) = 1 - 2 * Real.sin (Real.pi * v) ^ 2 := by
    rw [mul_assoc, Real.cos_two_mul_eq_one_sub]
  linear_combination cycleDamping N ^ 2 * htrig - 2 * cycleDamping N * hcos

private theorem abs_mul_le_abs_sin_pi {v : ℝ} (hv : |v| ≤ 3 / 4) :
    (2 / 3 : ℝ) * |v| ≤ |Real.sin (Real.pi * v)| := by
  wlog hv₀ : 0 ≤ v
  · simpa only [abs_neg, mul_neg, Real.sin_neg] using
      this (v := -v) (by simpa only [abs_neg] using hv) (by linarith)
  rw [abs_of_nonneg hv₀] at hv ⊢
  have hπ := Real.pi_pos
  by_cases hvhalf : v ≤ 1 / 2
  · have h := Real.mul_le_sin (mul_nonneg hπ.le hv₀)
      (by nlinarith [mul_le_mul_of_nonneg_left hvhalf hπ.le] : Real.pi * v ≤ Real.pi / 2)
    have heq : 2 / Real.pi * (Real.pi * v) = 2 * v := by
      field_simp
    rw [heq] at h
    exact (show (2 / 3 : ℝ) * v ≤ 2 * v by linarith).trans (h.trans (le_abs_self _))
  · have hvπ : 0 ≤ Real.pi - Real.pi * v := by
      rw [← mul_one_sub]
      exact mul_nonneg hπ.le (by linarith)
    have hvπ' : Real.pi - Real.pi * v ≤ Real.pi / 2 := by
      nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge hvhalf) hπ.le]
    have h := Real.mul_le_sin hvπ hvπ'
    have heq : 2 / Real.pi * (Real.pi - Real.pi * v) = 2 * (1 - v) := by
      field_simp
    rw [heq, Real.sin_pi_sub] at h
    exact (show (2 / 3 : ℝ) * v ≤ 2 * (1 - v) by linarith).trans (h.trans (le_abs_self _))

/-- A uniform lower bound on the frequency window used for the smooth symbols. -/
theorem cyclicSymbol_norm_lower {N : ℕ} (hN : 2 ≤ N) {v : ℝ} (hv : |v| ≤ 3 / 4) :
    (2 / 3 : ℝ) * |v| ≤ ‖cyclicSymbol N v‖ := by
  let _ : NeZero N := ⟨by omega⟩
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hρ : (1 / 2 : ℝ) ≤ cycleDamping N := by
    have hdiv := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hN'
    linarith [(one_sub_cycleDamping_bounds N).2]
  have hsin := abs_mul_le_abs_sin_pi hv
  have h₀ : 0 ≤ (2 / 3 : ℝ) * |v| := by positivity
  apply (sq_le_sq₀ h₀ (norm_nonneg _)).mp
  rw [cyclicSymbol_norm_sq]
  calc
    _ ≤ |Real.sin (Real.pi * v)| ^ 2 := (sq_le_sq₀ h₀ (abs_nonneg _)).mpr hsin
    _ ≤ 4 * cycleDamping N * Real.sin (Real.pi * v) ^ 2 := by
      rw [sq_abs]
      exact le_mul_of_one_le_left (sq_nonneg _) (by linarith)
    _ ≤ _ := le_add_of_nonneg_left (sq_nonneg _)

theorem iteratedDeriv_complex_exp_mul_real (c : ℂ) (j : ℕ) :
    iteratedDeriv j (fun v : ℝ => Complex.exp (c * (v : ℂ))) =
      fun v : ℝ => c ^ j * Complex.exp (c * (v : ℂ)) := by
  induction j with
  | zero => simp [iteratedDeriv_zero]
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    funext v
    have h : HasDerivAt (fun z : ℂ => Complex.exp (c * z))
        (c * Complex.exp (c * (v : ℂ))) (v : ℂ) := by
      simpa only [Function.comp_def, id_eq, mul_one, mul_comm] using
        (Complex.hasDerivAt_exp (c * (v : ℂ))).comp (v : ℂ) ((hasDerivAt_id (v : ℂ)).const_mul c)
    rw [(h.comp_ofReal.const_mul (c ^ j)).deriv, pow_succ, mul_assoc]

/-- The positive-order derivatives of the damped symbol are exponential modes. -/
theorem iteratedDeriv_cyclicSymbol (N j : ℕ) (hj : 0 < j) (v : ℝ) :
    iteratedDeriv j (cyclicSymbol N) v =
      -(cycleDamping N : ℂ) * (-((2 * Real.pi : ℝ) : ℂ) * Complex.I) ^ j *
        Complex.exp ((-(2 * Real.pi * v) : ℝ) * Complex.I) := by
  let c : ℂ := -((2 * Real.pi : ℝ) : ℂ) * Complex.I
  have harg (u : ℝ) : c * (u : ℂ) = (-(2 * Real.pi * u) : ℝ) * Complex.I := by
    push_cast [c]
    ring
  have hrepr : cyclicSymbol N = fun u : ℝ => 1 - (cycleDamping N : ℂ) * Complex.exp (c * u) := by
    funext u
    rw [cyclicSymbol, harg]
  rw [hrepr, iteratedDeriv_const_sub hj, iteratedDeriv_neg, iteratedDeriv_const_mul_field,
    iteratedDeriv_complex_exp_mul_real]
  change -((cycleDamping N : ℂ) * (c ^ j * Complex.exp (c * v))) = _
  rw [harg]
  ring

/-- Every positive-order derivative is bounded independently of the cycle length. -/
theorem norm_iteratedDeriv_cyclicSymbol_le (N : ℕ) [NeZero N] (j : ℕ) (hj : 0 < j) (v : ℝ) :
    ‖iteratedDeriv j (cyclicSymbol N) v‖ ≤ (2 * Real.pi) ^ j := by
  rw [iteratedDeriv_cyclicSymbol N j hj]
  simp only [norm_mul, norm_neg, norm_pow, Complex.norm_I, Complex.norm_real,
    Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [Real.norm_of_nonneg (cycleDamping_pos N).le,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), Real.norm_of_nonneg Real.pi_pos.le]
  exact mul_le_of_le_one_left (by positivity) (cycleDamping_lt_one N).le

end ShowcaseProofs.D
