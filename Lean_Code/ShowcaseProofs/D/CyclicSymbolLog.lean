module

public import Lean_Code.ShowcaseProofs.D.CyclicSymbolSize
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

@[expose] public section

/-! The principal logarithm of the damped cycle symbol in `Showcase-D.tex`, `ft:cycsym`. -/

namespace ShowcaseProofs.D

/-- The principal logarithm of the symbol on the real frequency axis. -/
noncomputable def cyclicSymbolLog (N : ℕ) (v : ℝ) : ℂ := Complex.log (cyclicSymbol N v)

theorem contDiff_cyclicSymbol (N : ℕ) (r : WithTop ℕ∞) : ContDiff ℝ r (cyclicSymbol N) := by
  have hreal : ContDiff ℝ r (fun v : ℝ => -(2 * Real.pi * v)) :=
    (contDiff_const.mul contDiff_id).neg
  have hcomplex : ContDiff ℝ r (fun v : ℝ => ((-(2 * Real.pi * v) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hreal
  unfold cyclicSymbol
  exact contDiff_const.sub (contDiff_const.mul ((hcomplex.mul contDiff_const).cexp))

theorem cyclicSymbol_mem_slitPlane (N : ℕ) [NeZero N] (v : ℝ) :
    cyclicSymbol N v ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (cyclicSymbol_re_pos N v))

theorem cyclicSymbol_ne_zero (N : ℕ) [NeZero N] (v : ℝ) : cyclicSymbol N v ≠ 0 :=
  Complex.slitPlane_ne_zero (cyclicSymbol_mem_slitPlane N v)

theorem contDiff_cyclicSymbolLog (N : ℕ) [NeZero N] (r : WithTop ℕ∞) :
    ContDiff ℝ r (cyclicSymbolLog N) := by
  apply contDiff_iff_contDiffAt.mpr
  intro v
  exact ((Complex.contDiffAt_log (cyclicSymbol_mem_slitPlane N v)).restrict_scalars ℝ).comp
    v (contDiff_cyclicSymbol N r).contDiffAt

theorem deriv_cyclicSymbolLog (N : ℕ) [NeZero N] (v : ℝ) :
    deriv (cyclicSymbolLog N) v = deriv (cyclicSymbol N) v / cyclicSymbol N v :=
  (((contDiff_cyclicSymbol N 1).differentiable_one v).hasDerivAt.clog_real
    (cyclicSymbol_mem_slitPlane N v)).deriv

/-- The logarithmic derivative identity on the real frequency axis. -/
theorem cyclicSymbol_mul_deriv_log (N : ℕ) [NeZero N] (v : ℝ) :
    cyclicSymbol N v * deriv (cyclicSymbolLog N) v = deriv (cyclicSymbol N) v := by
  rw [deriv_cyclicSymbolLog, mul_comm, div_mul_cancel₀ _ (cyclicSymbol_ne_zero N v)]

end ShowcaseProofs.D
