module

public import Lean_Code.ShowcaseProofs.D.FiniteGridLinearOperator
public import Lean_Code.ShowcaseProofs.D.FiniteLpRealOperators
public import Lean_Code.ShowcaseProofs.D.FiniteLpFibers
public import Mathlib.MeasureTheory.Measure.Haar.Unique

@[expose] public section

/-! Conjugation-symmetric frequency symbols produce real operators. -/

noncomputable section
open MeasureTheory
open scoped ENNReal ComplexConjugate

namespace ShowcaseProofs.D

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private theorem mFourier_neg_point {k : ℕ} (j : Fin k → ℤ) (x : UnitAddTorus (Fin k)) :
    UnitAddTorus.mFourier j (-x) = conj (UnitAddTorus.mFourier j x) := by
  simp [UnitAddTorus.mFourier, fourier_neg', map_prod]

theorem conj_finiteGridKernel {k : ℕ} (m : UnitAddTorus (Fin k) → ℂ)
    (hm : ∀ t, m (-t) = conj (m t)) (j : Fin k → ℤ) :
    conj (finiteGridKernel m j) = finiteGridKernel m j := by
  have hn : MeasurePreserving (fun t : UnitAddTorus (Fin k) => -t) volume volume :=
    measurePreserving_pi (α := fun _ : Fin k => UnitAddCircle) (β := fun _ : Fin k => UnitAddCircle)
      (fun _ => (volume : Measure UnitAddCircle)) (fun _ => (volume : Measure UnitAddCircle))
      (fun _ => Measure.measurePreserving_neg (volume : Measure UnitAddCircle))
  let _ : (volume : Measure (UnitAddTorus (Fin k))).IsNegInvariant := ⟨hn.map_eq⟩
  let F := fun t => UnitAddTorus.mFourier j t * m t
  have he : finiteGridKernel m j = ∫ t, F t := by
    simp only [finiteGridKernel, UnitAddTorus.mFourierCoeff, neg_neg, smul_eq_mul]
    rfl
  rw [he, ← integral_conj]
  calc
    _ = ∫ t, F (-t) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun t => by simp only [F, mFourier_neg_point, hm, map_mul]
    _ = _ := integral_neg_eq_self F volume

theorem finiteGridMultiplier_preservesReal {k L : ℕ} [NeZero L] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 0 < p.toReal) (m : UnitAddTorus (Fin k) → ℂ)
    (hK : Summable (fun j => ‖finiteGridKernel m j‖))
    (hm : ∀ t, m (-t) = conj (m t)) : FiniteLpPreservesReal hp (finiteGridMultiplier (L := L) hp m) := by
  intro f u
  rw [finiteGridMultiplier_apply hp m hK, finiteGridCycleConvolve, Complex.conj_tsum]
  apply tsum_congr
  intro j
  dsimp only
  rw [map_mul, conj_finiteGridKernel m hm]
  simp

theorem finiteLpFiberLift_preservesReal {G H V : Type*} [Fintype G] [Fintype H] [Fintype V]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 0 < p.toReal) (e : G ≃ H × V)
    (T : FiniteLp H ℂ p →L[ℂ] FiniteLp H ℂ p)
    (hT : FiniteLpPreservesReal hp T) : FiniteLpPreservesReal hp (finiteLpFiberLift hp e T) := by
  intro f j
  simp only [finiteLpFiberLift_apply]
  exact hT (finiteLpFiber e f (e j).2) (e j).1

end ShowcaseProofs.D
