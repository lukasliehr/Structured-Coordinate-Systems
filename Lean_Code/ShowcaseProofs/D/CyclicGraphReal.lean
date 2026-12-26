module

public import Lean_Code.ShowcaseProofs.D.CyclicGraphComplex
public import Lean_Code.ShowcaseProofs.D.GraphProjection

@[expose] public section

/-! Uniform graph projection on the real counting space of the active coordinates. -/

noncomputable section
open scoped ENNReal

namespace ShowcaseProofs.D

section
variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {L : ℕ} [NeZero L]

def graphFractionalDifference (hp : 0 < p.toReal) (k : ℕ) (θ : ℝ) :
    GraphCycleSpace (k+1) L ℝ p →L[ℝ] GraphCycleSpace (k+1) L ℝ p :=
  finiteLpRestrictReal hp (graphFractionalDifferenceComplex hp k θ)

theorem graphPhase_preservesReal (hp : 0 < p.toReal) (k : ℕ) (θ : ℝ) :
    FiniteLpPreservesReal hp (graphPhase (L := L) hp k θ) :=
  cyclicGraphCoordinateProduct_preservesReal hp k _
    (oneCycleMultiplier_preservesReal hp _ (cyclicPhaseTorus_smooth L θ) (cyclicPhaseTorus_neg L θ))

theorem graphInversePhase_preservesReal (hp : 0 < p.toReal) (k : ℕ) (θ : ℝ) :
    FiniteLpPreservesReal hp (graphInversePhase (L := L) hp k θ) :=
  cyclicGraphCoordinateProduct_preservesReal hp k _
    (oneCycleMultiplier_preservesReal hp _ (conjCyclicPhaseTorus_smooth L θ) (conjCyclicPhaseTorus_neg L θ))

theorem graphReciprocal_preservesReal (hp : 0 < p.toReal) (k : ℕ) (θ : ℝ) {z : ℝ} (hz : 0 < z) :
    FiniteLpPreservesReal hp (graphReciprocal (L := L) hp k θ z) :=
  finiteGridMultiplier_preservesReal hp _
    (summable_norm_finiteGridKernel _ (cyclicReciprocalTorus_smooth k L θ hz))
    (cyclicReciprocalTorus_neg k L θ hz)

theorem graphFractionalDifferenceComplex_preservesReal (hp : 0 < p.toReal) (k : ℕ)
    {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1) :
    FiniteLpPreservesReal hp (graphFractionalDifferenceComplex (L := L) hp k θ) :=
  cyclicGraphCoordinateProduct_preservesReal hp k _ (fractionalDifferenceComplex_preservesReal hp hθ hθ')

theorem exists_graphReciprocal_norm_le (k : ℕ) [NeZero k] {q : ℝ≥0∞}
    (hpq : p.toReal.HolderConjugate q.toReal) (θ : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (L : ℕ) [NeZero L], 2 ≤ L → ∀ (z : ℝ), 0 < z →
      ‖graphReciprocal (L := L) hpq.pos k θ z‖ ≤ C := by
  obtain ⟨A, hA, hnorm⟩ := exists_finiteGridMultiplier_opNorm k hpq
  obtain ⟨B, hB, hb⟩ := exists_gridDerivativeBound_cyclicReciprocal k θ
  refine ⟨1 + A * B, by linarith [mul_nonneg hA hB], ?_⟩
  intro L _ hL z hz
  exact (hnorm L _ (cyclicReciprocalTorus_smooth k L θ hz) B hB (hb L hL z hz)).trans
    (by linarith)

theorem exists_graphRealProjection (k : ℕ) {q : ℝ≥0∞}
    (hpq : p.toReal.HolderConjugate q.toReal) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (L : ℕ) [NeZero L], 2 ≤ L → ∀ (z : ℝ), 0 < z →
      let X := GraphCycleSpace (k+1) L ℝ p
      let D := graphFractionalDifference (L := L) hpq.pos k θ
      ∃ P : X × X →L[ℝ] X,
        (∀ y, P (y, z • D y) = y) ∧
        (∀ f g, ‖P (f, g)‖ + z * ‖D (P (f, g))‖ ≤ C * (‖f‖ + ‖g‖)) ∧
        (∀ j f g, P (cycleShift hpq.pos j f, cycleShift hpq.pos j g) =
          cycleShift hpq.pos j (P (f, g))) := by
  obtain ⟨A, hA, hphaseNorm⟩ := exists_norm_cyclicPhaseOperators_le hpq θ
  obtain ⟨B, hB, hrecipNorm⟩ := exists_graphReciprocal_norm_le (k+1) hpq θ
  let W := A ^ (k+1)
  have hW : 1 ≤ W := one_le_pow₀ hA
  let C := (B + W * (1 + B)) * W
  have hBW : 0 ≤ B + W * (1 + B) := by positivity
  refine ⟨C, by dsimp [C]; nlinarith, ?_⟩
  intro L _ hL z hz
  let hp := hpq.pos
  let X := GraphCycleSpace (k+1) L ℝ p
  let D := graphFractionalDifference (L := L) hp k θ
  let Vc := graphPhase (L := L) hp k θ
  let Uc := graphInversePhase (L := L) hp k θ
  let Rc := graphReciprocal (L := L) hp (k+1) θ z
  let Dc := graphFractionalDifferenceComplex (L := L) hp k θ
  let V := finiteLpRestrictReal hp Vc
  let U := finiteLpRestrictReal hp Uc
  let R := finiteLpRestrictReal hp Rc
  have hVc : FiniteLpPreservesReal hp Vc := graphPhase_preservesReal hp k θ
  have hUc : FiniteLpPreservesReal hp Uc := graphInversePhase_preservesReal hp k θ
  have hRc : FiniteLpPreservesReal hp Rc := graphReciprocal_preservesReal hp (k+1) θ hz
  have hDc : FiniteLpPreservesReal hp Dc := graphFractionalDifferenceComplex_preservesReal hp k hθ hθ'
  obtain ⟨hVU, hUV⟩ := graphPhase_inverse_id (L := L) hp k θ
  have hvu : V * U = 1 := by
    rw [← finiteLpRestrictReal_mul hp hVc hUc, show Vc * Uc = 1 from hVU, finiteLpRestrictReal_one]
  have huv : U * V = 1 := by
    rw [← finiteLpRestrictReal_mul hp hUc hVc, show Uc * Vc = 1 from hUV, finiteLpRestrictReal_one]
  let E : X ≃L[ℝ] X := ContinuousLinearEquiv.equivOfInverse V U
    (fun x => DFunLike.congr_fun huv x) (fun x => DFunLike.congr_fun hvu x)
  let Sc := (1 : GraphCycleSpace (k+1) L ℂ p →L[ℂ] GraphCycleSpace (k+1) L ℂ p) +
    (z : ℂ) • (Vc * Dc)
  let S := (1 : X →L[ℝ] X) + z • (V * D)
  have hs : FiniteLpPreservesReal hp Sc :=
    FiniteLpPreservesReal.one_add_real_smul hp z (FiniteLpPreservesReal.mul hp hVc hDc)
  have hs' : finiteLpRestrictReal hp Sc = S := by
    rw [show Sc = 1 + (z : ℂ) • (Vc * Dc) from rfl,
      finiteLpRestrictReal_one_add_real_smul hp z (FiniteLpPreservesReal.mul hp hVc hDc),
      finiteLpRestrictReal_mul hp hVc hDc]
    rfl
  obtain ⟨hRS, hSR⟩ := graphReciprocal_resolvent (L := L) hp k hθ hθ' hz
  have hRS' : R * S = 1 := by
    rw [← hs', ← finiteLpRestrictReal_mul hp hRc hs, show Rc * Sc = 1 from hRS, finiteLpRestrictReal_one]
  have hSR' : S * R = 1 := by
    rw [← hs', ← finiteLpRestrictReal_mul hp hs hRc, show Sc * Rc = 1 from hSR, finiteLpRestrictReal_one]
  have hVD (f : X) : z • E (D (R f)) = f - R f := by
    have h := DFunLike.congr_fun hSR' f
    change R f + z • E (D (R f)) = f at h
    exact eq_sub_of_add_eq' h
  have hleft (y : X) : R (y + z • E (D y)) = y := DFunLike.congr_fun hRS' y
  obtain ⟨P, hP, hPn, hPf⟩ := graph_decoder_of_resolvent D R E hz hVD hleft
  have hnV : ‖V‖ ≤ W :=
    (norm_finiteLpRestrictReal_le hp hVc).trans
      (norm_cyclicGraphCoordinateProduct_le _ _ _ (hphaseNorm L hL).1)
  have hnU : ‖U‖ ≤ W :=
    (norm_finiteLpRestrictReal_le hp hUc).trans
      (norm_cyclicGraphCoordinateProduct_le _ _ _ (hphaseNorm L hL).2)
  have hnR : ‖R‖ ≤ B := (norm_finiteLpRestrictReal_le hp hRc).trans (hrecipNorm L hL z hz)
  refine ⟨P, hP, ?_, ?_⟩
  · intro f g
    refine (hPn f g).trans ?_
    change (‖R‖ + ‖U‖ * (1 + ‖R‖)) * (‖f‖ + ‖V‖ * ‖g‖) ≤ C * _
    calc
      _ ≤ (B + W * (1 + B)) * (W * (‖f‖ + ‖g‖)) := by
        refine mul_le_mul (add_le_add hnR (mul_le_mul hnU (add_le_add_right hnR 1)
          (by positivity) (zero_le_one.trans hW))) ?_ (by positivity) hBW
        rw [mul_add]
        exact add_le_add (by nlinarith [norm_nonneg f]) (mul_le_mul_of_nonneg_right hnV (norm_nonneg g))
      _ = _ := by dsimp [C]; ring
  · intro j f g
    have hVg := finiteLpRestrictReal_cycleShift hp j hVc (graphPhase_commutes hp k θ j) g
    have hRf := finiteLpRestrictReal_cycleShift hp j hRc (graphReciprocal_commutes hp _ θ hz j) (f + V g)
    rw [hPf, hPf]
    change R (cycleShift hp j f + V (cycleShift hp j g)) = cycleShift hp j (R (f + V g))
    rw [hVg, ← map_add, hRf]

end

end ShowcaseProofs.D
