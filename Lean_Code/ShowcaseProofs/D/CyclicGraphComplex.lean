module

public import Lean_Code.ShowcaseProofs.D.CyclicGraphProducts

@[expose] public section

/-! On the product character basis the phase corrects the fractional symbol
to a positive real number, and the reciprocal solves the graph identities. -/

noncomputable section
open Finset
open scoped ENNReal ComplexConjugate

namespace ShowcaseProofs.D

abbrev GraphCycleSpace (k L : ℕ) (𝕜 : Type*) [NormedAddCommGroup 𝕜] (p : ℝ≥0∞) :=
  FiniteLp (Fin k → ZMod L) 𝕜 p

section
variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {L : ℕ} [NeZero L]

def graphPhase (hp : 0 < p.toReal) (k : ℕ) (θ : ℝ) :
    GraphCycleSpace (k+1) L ℂ p →L[ℂ] GraphCycleSpace (k+1) L ℂ p :=
  cyclicGraphCoordinateProduct hp k (oneCycleMultiplier hp (cyclicPhaseTorus L θ))

def graphInversePhase (hp : 0 < p.toReal) (k : ℕ) (θ : ℝ) :
    GraphCycleSpace (k+1) L ℂ p →L[ℂ] GraphCycleSpace (k+1) L ℂ p :=
  cyclicGraphCoordinateProduct hp k (oneCycleMultiplier hp (conjCyclicPhaseTorus L θ))

def graphFractionalDifferenceComplex (hp : 0 < p.toReal) (k : ℕ) (θ : ℝ) :
    GraphCycleSpace (k+1) L ℂ p →L[ℂ] GraphCycleSpace (k+1) L ℂ p :=
  cyclicGraphCoordinateProduct hp k (fractionalDifferenceComplex L hp θ)

def graphReciprocal (hp : 0 < p.toReal) (k : ℕ) (θ z : ℝ) :
    GraphCycleSpace k L ℂ p →L[ℂ] GraphCycleSpace k L ℂ p :=
  finiteGridMultiplier hp (cyclicReciprocalTorus k L θ z)

def graphPhaseValue {k : ℕ} (θ : ℝ) (u : Fin k → ZMod L) : ℂ :=
  ∏ i, cyclicPhase L θ ((u i).val / (L : ℝ))

def graphDiffValue {k : ℕ} (θ : ℝ) (u : Fin k → ZMod L) : ℂ :=
  ∏ i, cyclicSymbol L ((u i).val / (L : ℝ)) ^ (θ : ℂ)

private def graphMagnitudeValue {k : ℕ} (θ : ℝ) (u : Fin k → ZMod L) : ℝ :=
  ∏ i, ‖cyclicSymbol L ((u i).val / (L : ℝ))‖ ^ θ

private theorem graphPhaseValue_mul_diff {k : ℕ} (θ : ℝ) (u : Fin k → ZMod L) :
    graphPhaseValue θ u * graphDiffValue θ u = (graphMagnitudeValue θ u : ℂ) := by
  rw [graphPhaseValue, graphDiffValue, ← prod_mul_distrib]
  simp only [cyclicPhase_mul_cpow, graphMagnitudeValue, Complex.ofReal_prod]

private theorem norm_graphPhaseValue {k : ℕ} (θ : ℝ) (u : Fin k → ZMod L) :
    ‖graphPhaseValue θ u‖ = 1 := by
  simp [graphPhaseValue, norm_prod, norm_cyclicPhase]

private theorem graphReciprocal_sample {k : ℕ} (θ : ℝ) {z : ℝ} (hz : 0 < z)
    (u : Fin k → ZMod L) :
    cyclicReciprocalTorus k L θ z (finiteGridSample u) =
      (1 + (z : ℂ) * graphMagnitudeValue θ u)⁻¹ := by
  rw [finiteGridSample, cyclicReciprocalTorus_pullback k L θ hz, cyclicReciprocal]
  simp only [graphMagnitudeValue]
  push_cast
  rfl

private theorem graphReciprocal_sample_mul {k : ℕ} (θ : ℝ) {z : ℝ} (hz : 0 < z)
    (u : Fin k → ZMod L) :
    cyclicReciprocalTorus k L θ z (finiteGridSample u) *
      (1 + (z : ℂ) * graphMagnitudeValue θ u) = 1 := by
  rw [graphReciprocal_sample θ hz, inv_mul_cancel₀]
  have h : 0 ≤ graphMagnitudeValue θ u := prod_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _
  exact_mod_cast (by positivity : (1 + z * graphMagnitudeValue θ u : ℝ) ≠ 0)

theorem graphPhase_character (hp : 0 < p.toReal) (k : ℕ) (θ : ℝ) (u : Fin (k+1) → ZMod L) :
    graphPhase hp k θ (finiteGridCharacterBasis (k+1) L u) =
      graphPhaseValue θ u • finiteGridCharacterBasis (k+1) L u :=
  cyclicGraphCoordinateProduct_character hp k _ _ (fun z =>
    oneCycleMultiplier_character hp _ (cyclicPhaseTorus_smooth L θ) z) u

theorem graphInversePhase_character (hp : 0 < p.toReal) (k : ℕ) (θ : ℝ)
    (u : Fin (k+1) → ZMod L) :
    graphInversePhase hp k θ (finiteGridCharacterBasis (k+1) L u) =
      conj (graphPhaseValue θ u) • finiteGridCharacterBasis (k+1) L u := by
  rw [graphPhaseValue, map_prod]
  exact cyclicGraphCoordinateProduct_character hp k _ _ (fun z =>
    oneCycleMultiplier_character hp _ (conjCyclicPhaseTorus_smooth L θ) z) u

theorem graphFractionalDifferenceComplex_character (hp : 0 < p.toReal) (k : ℕ)
    {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1) (u : Fin (k+1) → ZMod L) :
    graphFractionalDifferenceComplex hp k θ (finiteGridCharacterBasis (k+1) L u) =
      graphDiffValue θ u • finiteGridCharacterBasis (k+1) L u :=
  cyclicGraphCoordinateProduct_character hp k _ _ (fractionalDifferenceComplex_oneCycleCharacter hp hθ hθ') u

theorem graphReciprocal_character (hp : 0 < p.toReal) (k : ℕ) (θ : ℝ) {z : ℝ} (hz : 0 < z)
    (u : Fin k → ZMod L) :
    graphReciprocal hp k θ z (finiteGridCharacterBasis k L u) =
      cyclicReciprocalTorus k L θ z (finiteGridSample u) • finiteGridCharacterBasis k L u := by
  rw [finiteGridCharacterBasis_apply u]
  exact finiteGridMultiplier_character hp _ (cyclicReciprocalTorus_smooth k L θ hz) u

theorem graphPhase_inverse_id (hp : 0 < p.toReal) (k : ℕ) (θ : ℝ) :
    graphPhase hp k θ * graphInversePhase (L := L) hp k θ = 1 ∧
      graphInversePhase hp k θ * graphPhase (L := L) hp k θ = 1 := by
  have he (u : Fin (k+1) → ZMod L) : graphPhaseValue θ u * conj (graphPhaseValue θ u) = 1 := by
    rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, norm_graphPhaseValue]
    norm_num
  constructor <;> apply finiteGridCharacterBasis_ext <;> intro u
  · change graphPhase hp k θ (graphInversePhase hp k θ (finiteGridCharacterBasis (k+1) L u)) = _
    rw [graphInversePhase_character, map_smul, graphPhase_character, smul_smul, mul_comm, he, one_smul]
    rfl
  · change graphInversePhase hp k θ (graphPhase hp k θ (finiteGridCharacterBasis (k+1) L u)) = _
    rw [graphPhase_character, map_smul, graphInversePhase_character, smul_smul, he, one_smul]
    rfl

theorem graphReciprocal_resolvent (hp : 0 < p.toReal) (k : ℕ)
    {θ z : ℝ} (hθ : 0 < θ) (hθ' : θ < 1) (hz : 0 < z) :
    let R := graphReciprocal (L := L) hp (k+1) θ z
    let S := 1 + (z : ℂ) • (graphPhase hp k θ * graphFractionalDifferenceComplex hp k θ)
    R * S = 1 ∧ S * R = 1 := by
  let R := graphReciprocal (L := L) hp (k+1) θ z
  let S := 1 + (z : ℂ) • (graphPhase (L := L) hp k θ * graphFractionalDifferenceComplex hp k θ)
  have hS (u : Fin (k+1) → ZMod L) :
      S (finiteGridCharacterBasis (k+1) L u) =
        (1 + (z : ℂ) * graphMagnitudeValue θ u) • finiteGridCharacterBasis (k+1) L u := by
    change finiteGridCharacterBasis (k+1) L u + (z : ℂ) • (graphPhase hp k θ
      (graphFractionalDifferenceComplex hp k θ (finiteGridCharacterBasis (k+1) L u))) = _
    rw [graphFractionalDifferenceComplex_character hp k hθ hθ', map_smul,
      graphPhase_character, smul_smul, smul_smul, mul_assoc,
      mul_comm (graphDiffValue θ u) (graphPhaseValue θ u), graphPhaseValue_mul_diff,
      add_smul, one_smul]
  change R * S = 1 ∧ S * R = 1
  constructor <;> apply finiteGridCharacterBasis_ext <;> intro u
  · change R (S (finiteGridCharacterBasis (k+1) L u)) = _
    rw [hS, map_smul, graphReciprocal_character hp (k+1) θ hz, smul_smul, mul_comm,
      graphReciprocal_sample_mul θ hz, one_smul]
    rfl
  · change S (R (finiteGridCharacterBasis (k+1) L u)) = _
    rw [graphReciprocal_character hp (k+1) θ hz, map_smul, hS, smul_smul,
      graphReciprocal_sample_mul θ hz, one_smul]
    rfl

theorem graphPhase_commutes (hp : 0 < p.toReal) (k : ℕ) (θ : ℝ)
    (j : Fin (k+1) → ZMod L) :
    Commute (cycleShift hp j).toContinuousLinearMap (graphPhase hp k θ) :=
  cycleShift_commutes_of_finiteGridCharacter hp j _ _ (graphPhase_character hp k θ)

theorem graphReciprocal_commutes (hp : 0 < p.toReal) (k : ℕ) (θ : ℝ) {z : ℝ} (hz : 0 < z)
    (j : Fin k → ZMod L) :
    Commute (cycleShift hp j).toContinuousLinearMap (graphReciprocal hp k θ z) :=
  cycleShift_commutes_of_finiteGridCharacter hp j _ _ (graphReciprocal_character hp k θ hz)

end

end ShowcaseProofs.D
