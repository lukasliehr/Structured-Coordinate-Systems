module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Order.Compact

@[expose] public section

/-! The logistic reciprocal and its derivative bounds in `Showcase-D.tex`, `ft:cycsym`. -/

namespace ShowcaseProofs.D

/-- The reciprocal used for the cyclic multiplier. -/
noncomputable def logisticReciprocal (u : ℝ) : ℝ := (1 + Real.exp u)⁻¹

theorem logisticReciprocal_mem_Icc (u : ℝ) : logisticReciprocal u ∈ Set.Icc 0 1 := by
  unfold logisticReciprocal
  exact ⟨by positivity, inv_le_one_of_one_le₀ (by linarith [Real.exp_pos u])⟩

theorem contDiff_logisticReciprocal (r : WithTop ℕ∞) : ContDiff ℝ r logisticReciprocal := by
  unfold logisticReciprocal
  exact (contDiff_const.add Real.contDiff_exp).inv (fun u => by positivity)

theorem hasDerivAt_logisticReciprocal (u : ℝ) :
    HasDerivAt logisticReciprocal (-logisticReciprocal u * (1 - logisticReciprocal u)) u := by
  have hden : 1 + Real.exp u ≠ 0 := by positivity
  have h := ((Real.hasDerivAt_exp u).const_add 1).inv hden
  have he : -(Real.exp u) / (1 + Real.exp u) ^ 2 =
      -logisticReciprocal u * (1 - logisticReciprocal u) := by
    unfold logisticReciprocal
    field_simp
    ring
  exact he ▸ h

theorem deriv_logisticReciprocal (u : ℝ) :
    deriv logisticReciprocal u = -logisticReciprocal u * (1 - logisticReciprocal u) :=
  (hasDerivAt_logisticReciprocal u).deriv

/-- The recurrence for the polynomial expressing each derivative in terms of the reciprocal itself. -/
noncomputable def logisticDerivativePolynomial : ℕ → Polynomial ℝ
  | 0 => Polynomial.X
  | r + 1 =>
      (logisticDerivativePolynomial r).derivative * (-Polynomial.X * (1 - Polynomial.X))

theorem iteratedDeriv_logisticReciprocal (r : ℕ) :
    iteratedDeriv r logisticReciprocal =
      fun u => (logisticDerivativePolynomial r).eval (logisticReciprocal u) := by
  induction r with
  | zero => simp [logisticDerivativePolynomial]
  | succ r ih =>
    rw [iteratedDeriv_succ, ih]
    funext u
    have h := (((logisticDerivativePolynomial r).hasDerivAt (logisticReciprocal u)).comp
      u (hasDerivAt_logisticReciprocal u)).deriv
    simpa only [Function.comp_def, logisticDerivativePolynomial, Polynomial.eval_mul,
      Polynomial.eval_neg, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one] using h

/-- For each derivative order there is one bound valid on the whole real line. -/
theorem exists_iteratedDeriv_logisticReciprocal_bound (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, |iteratedDeriv r logisticReciprocal u| ≤ C := by
  let P := logisticDerivativePolynomial r
  have hcompact : IsCompact ((fun x : ℝ => |P.eval x|) '' Set.Icc 0 1) :=
    isCompact_Icc.image P.continuous.abs
  obtain ⟨C, hC⟩ := hcompact.bddAbove
  refine ⟨max C 0, le_max_right _ _, fun u => ?_⟩
  rw [iteratedDeriv_logisticReciprocal]
  exact (hC ⟨logisticReciprocal u, logisticReciprocal_mem_Icc u, rfl⟩).trans (le_max_left _ _)

end ShowcaseProofs.D
