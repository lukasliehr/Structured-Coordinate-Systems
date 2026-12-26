module

public import Lean_Code.ShowcaseProofs.D.CyclicGraphPhase
public import Lean_Code.ShowcaseProofs.D.FiniteOperatorProducts

@[expose] public section

/-! Tensor products of the active phase, inverse phase, and fractional difference. -/

noncomputable section
open Finset
open scoped ENNReal ComplexConjugate

namespace ShowcaseProofs.D

section
variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {L : ℕ} [NeZero L]

def cyclicGraphCoordinateProduct (hp : 0 < p.toReal) (k : ℕ)
    (T : FiniteLp (ZMod L) ℂ p →L[ℂ] FiniteLp (ZMod L) ℂ p) :
    FiniteLp (Fin (k+1) → ZMod L) ℂ p →L[ℂ] FiniteLp (Fin (k+1) → ZMod L) ℂ p :=
  coordinateOperatorProduct (k+1) (fun i => finiteGridAxisLift hp i T)

theorem norm_cyclicGraphCoordinateProduct_le (hp : 0 < p.toReal) (k : ℕ)
    (T : FiniteLp (ZMod L) ℂ p →L[ℂ] FiniteLp (ZMod L) ℂ p) {C : ℝ} (hC : ‖T‖ ≤ C) :
    ‖cyclicGraphCoordinateProduct hp k T‖ ≤ C ^ (k+1) :=
  coordinateOperatorProduct_norm_le _ _ ((norm_nonneg _).trans hC)
    (fun i => (norm_finiteGridAxisLift_le hp i T).trans hC)

theorem cyclicGraphCoordinateProduct_character (hp : 0 < p.toReal) (k : ℕ)
    (T : FiniteLp (ZMod L) ℂ p →L[ℂ] FiniteLp (ZMod L) ℂ p)
    (c : ZMod L → ℂ) (hT : ∀ u, T (oneCycleCharacter u) = c u • oneCycleCharacter u)
    (u : Fin (k+1) → ZMod L) :
    cyclicGraphCoordinateProduct hp k T (finiteGridCharacterBasis (k+1) L u) =
      (∏ i, c (u i)) • finiteGridCharacterBasis (k+1) L u :=
  coordinateOperatorProduct_eigen _ _ _ _ (fun i => finiteGridAxisLift_character hp i T c hT u)

private theorem cyclicGraphCoordinateProduct_preservesReal_aux (hp : 0 < p.toReal)
    {k : ℕ} (I : List (Fin (k+1))) (T : FiniteLp (ZMod L) ℂ p →L[ℂ] FiniteLp (ZMod L) ℂ p)
    (hT : FiniteLpPreservesReal hp T) :
    FiniteLpPreservesReal hp (orderedOperatorProduct I (fun i => finiteGridAxisLift hp i T)) := by
  induction I with
  | nil => exact FiniteLpPreservesReal.one hp
  | cons i I ih =>
    exact FiniteLpPreservesReal.mul hp (finiteLpFiberLift_preservesReal hp _ T hT) ih

theorem cyclicGraphCoordinateProduct_preservesReal (hp : 0 < p.toReal) (k : ℕ)
    (T : FiniteLp (ZMod L) ℂ p →L[ℂ] FiniteLp (ZMod L) ℂ p) (hT : FiniteLpPreservesReal hp T) :
    FiniteLpPreservesReal hp (cyclicGraphCoordinateProduct hp k T) :=
  cyclicGraphCoordinateProduct_preservesReal_aux hp _ T hT

theorem fractionalDifferenceComplex_preservesReal (hp : 0 < p.toReal) {θ : ℝ}
    (hθ : 0 < θ) (hθ' : θ < 1) :
    FiniteLpPreservesReal hp (fractionalDifferenceComplex L hp θ) := by
  intro f j
  have ha : Summable (fun n : ℕ => ‖(↑(diffCoeff θ n * cycleDamping L ^ n : ℝ) : ℂ)‖) := by
    apply (hasSum_abs_diffCoeff hθ hθ').summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro n
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (cycleDamping_pos L).le _)]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (cycleDamping_pos L).le (cycleDamping_lt_one L).le)
  have hs := (lp.evalCLM ℂ (fun _ : ZMod L => ℂ) p j).hasSum
    (hasSum_cycleConvolution_apply hp (fun n => (n : ZMod L)) _ ha (finiteLpOfReal hp f))
  have he := hs.tsum_eq
  change (∑' n : ℕ, (↑(diffCoeff θ n * cycleDamping L ^ n : ℝ) : ℂ) *
      (f (j - n) : ℂ)) = fractionalDifferenceComplex L hp θ (finiteLpOfReal hp f) j at he
  rw [← he, Complex.conj_tsum]
  simp only [map_mul, Complex.conj_ofReal]

theorem fractionalDifferenceComplex_oneCycleCharacter (hp : 0 < p.toReal) {θ : ℝ}
    (hθ : 0 < θ) (hθ' : θ < 1) (u : ZMod L) :
    fractionalDifferenceComplex L hp θ (oneCycleCharacter u) =
      cyclicSymbol L ((u.val : ℝ) / L) ^ (θ : ℂ) • oneCycleCharacter u := by
  rw [cyclicSymbol_sample]
  exact fractionalDifferenceComplex_character L hp hθ hθ' u

end

end ShowcaseProofs.D
