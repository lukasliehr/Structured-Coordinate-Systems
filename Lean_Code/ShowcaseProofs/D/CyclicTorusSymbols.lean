module

public import Lean_Code.ShowcaseProofs.D.FiniteGridPairing
public import Lean_Code.ShowcaseProofs.D.CyclicPhaseIdentity
public import Lean_Code.ShowcaseProofs.D.CyclicReciprocalBounds

@[expose] public section

/-! The smooth symbols and their descent to the unit torus. -/

noncomputable section
open Finset
open scoped ComplexConjugate

namespace ShowcaseProofs.D

theorem cyclicSymbol_periodic (N : ℕ) : Function.Periodic (cyclicSymbol N) 1 := by
  intro v
  have he : ((-(2 * Real.pi * (v + 1)) : ℝ) : ℂ) * Complex.I =
      ((-(2 * Real.pi * v) : ℝ) : ℂ) * Complex.I + (-1 : ℤ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [cyclicSymbol, he, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rfl

def liftUnitPeriodic {A : Type*} [TopologicalSpace A] (f : ℝ → A)
    (hf : Function.Periodic f 1) (hc : Continuous f) : C(UnitAddCircle, A) where
  toFun := hf.lift
  continuous_toFun := (isQuotientMap_quotient_mk'.continuous_iff).2 hc

@[simp] private theorem liftUnitPeriodic_apply {A : Type*} [TopologicalSpace A] (f : ℝ → A)
    (hf : Function.Periodic f 1) (hc : Continuous f) (x : ℝ) :
    liftUnitPeriodic f hf hc (x : UnitAddCircle) = f x := rfl

theorem cyclicPhase_smooth (N : ℕ) [NeZero N] (θ : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (cyclicPhase N θ) := by
  have hf := Complex.ofRealCLM.contDiff.comp
    (Complex.imCLM.contDiff.comp (contDiff_cyclicSymbolLog N ((⊤ : ℕ∞) : WithTop ℕ∞)))
  unfold cyclicPhase
  exact Complex.contDiff_exp.comp (contDiff_const.mul hf)

theorem conj_cyclicPhase_smooth (N : ℕ) [NeZero N] (θ : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun v => conj (cyclicPhase N θ v)) :=
  Complex.conjCLE.contDiff.comp (cyclicPhase_smooth N θ)

def cyclicPhaseCircle (N : ℕ) [NeZero N] (θ : ℝ) : C(UnitAddCircle, ℂ) :=
  liftUnitPeriodic (cyclicPhase N θ) (fun v => by simp only [cyclicPhase, cyclicSymbolLog, cyclicSymbol_periodic N v])
    (cyclicPhase_smooth N θ).continuous

def cyclicLogNormCircle (N : ℕ) [NeZero N] : C(UnitAddCircle, ℝ) :=
  liftUnitPeriodic (fun v => (cyclicSymbolLog N v).re)
    (fun v => by simp only [cyclicSymbolLog, cyclicSymbol_periodic N v])
    (Complex.continuous_re.comp (contDiff_cyclicSymbolLog N 0).continuous)

def cyclicPhaseTorus (N : ℕ) [NeZero N] (θ : ℝ) : C(UnitAddTorus (Fin 1), ℂ) where
  toFun t := cyclicPhaseCircle N θ (t 0)
  continuous_toFun := (cyclicPhaseCircle N θ).continuous.comp (continuous_apply 0)

def conjCyclicPhaseTorus (N : ℕ) [NeZero N] (θ : ℝ) : C(UnitAddTorus (Fin 1), ℂ) where
  toFun t := conj (cyclicPhaseTorus N θ t)
  continuous_toFun := Complex.continuous_conj.comp (cyclicPhaseTorus N θ).continuous

def cyclicReciprocalTorus (k N : ℕ) [NeZero N] (θ z : ℝ) : C(UnitAddTorus (Fin k), ℂ) where
  toFun t := logisticReciprocal (Real.log z + ∑ i, θ * cyclicLogNormCircle N (t i))
  continuous_toFun := Complex.continuous_ofReal.comp ((contDiff_logisticReciprocal 0).continuous.comp
    (continuous_const.add (continuous_finsetSum _ fun i _ =>
      continuous_const.mul ((cyclicLogNormCircle N).continuous.comp (continuous_apply i)))))

@[simp] theorem cyclicPhaseTorus_pullback (N : ℕ) [NeZero N] (θ : ℝ) (x : BandEuclidean 1) :
    cyclicPhaseTorus N θ (finiteGridTorusMap x) = cyclicPhase N θ (x 0) := rfl

@[simp] theorem conjCyclicPhaseTorus_pullback (N : ℕ) [NeZero N] (θ : ℝ) (x : BandEuclidean 1) :
    conjCyclicPhaseTorus N θ (finiteGridTorusMap x) = conj (cyclicPhase N θ (x 0)) := rfl

theorem cyclicReciprocalTorus_pullback (k N : ℕ) [NeZero N] (θ : ℝ) {z : ℝ} (hz : 0 < z)
    (x : BandEuclidean k) :
    cyclicReciprocalTorus k N θ z (finiteGridTorusMap x) = (cyclicReciprocal k N θ z x.ofLp : ℂ) := by
  rw [cyclicReciprocal_eq_logistic k N θ hz]
  rfl

theorem cyclicReciprocal_pullback_smooth (k N : ℕ) [NeZero N] (θ : ℝ) {z : ℝ} (hz : 0 < z) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : BandEuclidean k => cyclicReciprocal k N θ z x.ofLp) := by
  simp_rw [cyclicReciprocal_eq_logistic k N θ hz]
  have hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : BandEuclidean k => Real.log z + ∑ i, θ * (cyclicSymbolLog N (x i)).re) := by
    apply contDiff_const.add
    exact ContDiff.sum fun i _ => contDiff_const.mul (Complex.reCLM.contDiff.comp
      ((contDiff_cyclicSymbolLog N _).comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff))
  exact (contDiff_logisticReciprocal _).comp hs

theorem cyclicReciprocalTorus_smooth (k N : ℕ) [NeZero N] (θ : ℝ) {z : ℝ} (hz : 0 < z) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (cyclicReciprocalTorus k N θ z ∘ finiteGridTorusMap) := by
  simpa only [Function.comp_def, cyclicReciprocalTorus_pullback k N θ hz, Complex.ofRealCLM_apply] using
    Complex.ofRealCLM.contDiff.comp (cyclicReciprocal_pullback_smooth k N θ hz)

end ShowcaseProofs.D
