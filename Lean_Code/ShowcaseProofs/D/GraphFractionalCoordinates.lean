module

public import Lean_Code.ShowcaseProofs.D.CyclicGraphReal

@[expose] public section

/-! Identify the real graph difference with the product of the original real cycle differences. -/

noncomputable section
open scoped ENNReal

namespace ShowcaseProofs.D

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {L : ℕ} [NeZero L]

theorem fractionalDifferenceComplex_ofReal (hp : 0 < p.toReal) {θ : ℝ}
    (hθ : 0 < θ) (hθ' : θ < 1) (f : FiniteLp (ZMod L) ℝ p) :
    fractionalDifferenceComplex L hp θ (finiteLpOfReal hp f) =
      finiteLpOfReal hp (fractionalDifference L hp θ f) := by
  let a (n : ℕ) := diffCoeff θ n * cycleDamping L ^ n
  have ha : Summable (fun n => ‖a n‖) := by
    apply (hasSum_abs_diffCoeff hθ hθ').summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro n
    rw [show ‖a n‖ = |diffCoeff θ n| * cycleDamping L ^ n by
      simp [a, abs_of_pos (cycleDamping_pos L)]]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (cycleDamping_pos L).le (cycleDamping_lt_one L).le)
  have hc : Summable (fun n => ‖(a n : ℂ)‖) := by simpa only [Complex.norm_real] using ha
  have hr := (finiteLpOfReal hp).hasSum
    (hasSum_cycleConvolution_apply hp (fun n : ℕ => (n : ZMod L)) a ha f)
  have hs := hasSum_cycleConvolution_apply hp (fun n : ℕ => (n : ZMod L)) (fun n => (a n : ℂ))
    hc (finiteLpOfReal hp f)
  apply hs.unique
  refine hr.congr_fun fun n => ?_
  apply lp.ext
  funext j
  change (a n : ℂ) * (f (j - n) : ℂ) = (↑(a n * f (j - n)) : ℂ)
  exact (Complex.ofReal_mul ..).symm

theorem finiteLpRestrictReal_fractionalDifference (hp : 0 < p.toReal) {θ : ℝ}
    (hθ : 0 < θ) (hθ' : θ < 1) :
    finiteLpRestrictReal hp (fractionalDifferenceComplex L hp θ) = fractionalDifference L hp θ := by
  apply ContinuousLinearMap.ext
  intro f
  apply finiteLpOfReal_injective hp
  rw [finiteLpOfReal_restrictReal hp (fractionalDifferenceComplex_preservesReal hp hθ hθ'),
    fractionalDifferenceComplex_ofReal hp hθ hθ']

def realAxisFractionalDifference (hp : 0 < p.toReal) {k : ℕ} (i : Fin (k+1)) (θ : ℝ) :
    GraphCycleSpace (k+1) L ℝ p →L[ℝ] GraphCycleSpace (k+1) L ℝ p :=
  finiteLpFiberLift hp (i.insertNthEquiv fun _ => ZMod L).symm (fractionalDifference L hp θ)

theorem graphFractionalDifference_eq_coordinateProduct (hp : 0 < p.toReal) (k : ℕ)
    {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1) :
    graphFractionalDifference (L := L) hp k θ =
      coordinateOperatorProduct (k+1) (fun i => realAxisFractionalDifference hp i θ) := by
  let T := fractionalDifferenceComplex L hp θ
  have haxis (i : Fin (k+1)) (f : GraphCycleSpace (k+1) L ℝ p) :
      finiteGridAxisLift hp i T (finiteLpOfReal hp f) =
        finiteLpOfReal hp (realAxisFractionalDifference hp i θ f) := by
    apply lp.ext
    funext x
    let e := (i.insertNthEquiv fun _ => ZMod L).symm
    have he := fractionalDifferenceComplex_ofReal hp hθ hθ' (finiteLpFiber e f (e x).2)
    exact congrArg (fun g : FiniteLp (ZMod L) ℂ p => g (e x).1) he
  have hprod (I : List (Fin (k+1))) (f : GraphCycleSpace (k+1) L ℝ p) :
      orderedOperatorProduct I (fun i => finiteGridAxisLift hp i T) (finiteLpOfReal hp f) =
      finiteLpOfReal hp (orderedOperatorProduct I (fun i => realAxisFractionalDifference hp i θ) f) := by
    induction I with
    | nil => rfl
    | cons i I ih =>
      change finiteGridAxisLift hp i T (orderedOperatorProduct I _ (finiteLpOfReal hp f)) =
        finiteLpOfReal hp (realAxisFractionalDifference hp i θ (orderedOperatorProduct I _ f))
      rw [ih, haxis]
  apply ContinuousLinearMap.ext
  intro f
  apply finiteLpOfReal_injective hp
  rw [graphFractionalDifference, finiteLpOfReal_restrictReal hp
    (graphFractionalDifferenceComplex_preservesReal hp k hθ hθ')]
  exact hprod (List.finRange _) f

end ShowcaseProofs.D
