module

public import Lean_Code.ShowcaseProofs.D.CyclicSampledSymbols
public import Lean_Code.ShowcaseProofs.D.CyclicTorusSymbolBounds
public import Lean_Code.ShowcaseProofs.D.FiniteGridAxisOperators
public import Lean_Code.ShowcaseProofs.D.FiniteGridRealMultiplier

@[expose] public section

/-! The phase and its inverse on a single active cycle. -/

noncomputable section
open scoped ENNReal ComplexConjugate

namespace ShowcaseProofs.D

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {L : ℕ} [NeZero L]

def oneCycleReindex (hp : 0 < p.toReal) :
    FiniteLp (Fin 1 → ZMod L) ℂ p ≃ₗᵢ[ℂ] FiniteLp (ZMod L) ℂ p :=
  finiteLpReindex hp (Equiv.funUnique (Fin 1) (ZMod L))

def oneCycleMultiplier (hp : 0 < p.toReal) (m : C(UnitAddTorus (Fin 1), ℂ)) :
    FiniteLp (ZMod L) ℂ p →L[ℂ] FiniteLp (ZMod L) ℂ p :=
  let e := oneCycleReindex (L := L) hp
  e.toLinearIsometry.toContinuousLinearMap.comp
    ((finiteGridMultiplier hp m).comp e.symm.toLinearIsometry.toContinuousLinearMap)

theorem norm_oneCycleMultiplier_le (hp : 0 < p.toReal) (m : C(UnitAddTorus (Fin 1), ℂ)) :
    ‖oneCycleMultiplier (L := L) hp m‖ ≤ ‖finiteGridMultiplier (L := L) hp m‖ := by
  let e := oneCycleReindex (L := L) hp
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f => ?_
  change ‖e (finiteGridMultiplier hp m (e.symm f))‖ ≤ _
  rw [LinearIsometryEquiv.norm_map, ← e.symm.norm_map f]
  exact (finiteGridMultiplier hp m).le_opNorm _

theorem oneCycleMultiplier_character (hp : 0 < p.toReal) (m : C(UnitAddTorus (Fin 1), ℂ))
    (hm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (m ∘ finiteGridTorusMap)) (u : ZMod L) :
    oneCycleMultiplier hp m (oneCycleCharacter u) =
      m (finiteGridSample (fun _ : Fin 1 => u)) • oneCycleCharacter u := by
  let e := oneCycleReindex (L := L) hp
  change e (finiteGridMultiplier hp m (e.symm (oneCycleCharacter u))) = _
  have he : e.symm (oneCycleCharacter u) =
      finiteLpArrayEquiv.symm (finiteGridCharacter (fun _ : Fin 1 => u)) := by
    apply lp.ext
    funext v
    change ZMod.stdAddChar (u * v 0) = ∏ i : Fin 1, ZMod.stdAddChar (u * v i)
    simp
  rw [he, finiteGridMultiplier_character hp m hm, map_smul, ← he, e.apply_symm_apply]

theorem oneCycleMultiplier_preservesReal (hp : 0 < p.toReal) (m : C(UnitAddTorus (Fin 1), ℂ))
    (hm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (m ∘ finiteGridTorusMap))
    (hm' : ∀ t, m (-t) = conj (m t)) :
    FiniteLpPreservesReal hp (oneCycleMultiplier (L := L) hp m) := by
  intro f j
  let e := oneCycleReindex (L := L) hp
  let eR := finiteLpReindex (𝕜 := ℝ) hp (Equiv.funUnique (Fin 1) (ZMod L))
  change conj (e (finiteGridMultiplier hp m (e.symm (finiteLpOfReal hp f))) j) =
    e (finiteGridMultiplier hp m (e.symm (finiteLpOfReal hp f))) j
  have he : e.symm (finiteLpOfReal hp f) = finiteLpOfReal hp (eR.symm f) := rfl
  rw [he]
  exact finiteGridMultiplier_preservesReal hp m (summable_norm_finiteGridKernel m hm) hm'
    (eR.symm f) (fun _ => j)

theorem cyclicPhaseTorus_smooth (L : ℕ) [NeZero L] (θ : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (cyclicPhaseTorus L θ ∘ finiteGridTorusMap) :=
  (cyclicPhase_smooth L θ).comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff

theorem conjCyclicPhaseTorus_smooth (L : ℕ) [NeZero L] (θ : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (conjCyclicPhaseTorus L θ ∘ finiteGridTorusMap) :=
  (conj_cyclicPhase_smooth L θ).comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff

theorem exists_norm_cyclicPhaseOperators_le {q : ℝ≥0∞}
    (hpq : p.toReal.HolderConjugate q.toReal) (θ : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (L : ℕ) [NeZero L], 2 ≤ L →
      ‖oneCycleMultiplier (L := L) hpq.pos (cyclicPhaseTorus L θ)‖ ≤ C ∧
      ‖oneCycleMultiplier (L := L) hpq.pos (conjCyclicPhaseTorus L θ)‖ ≤ C := by
  obtain ⟨A, hA, hnorm⟩ := exists_finiteGridMultiplier_opNorm 1 hpq
  obtain ⟨B, hB, hp⟩ := exists_gridDerivativeBound_cyclicPhase θ
  obtain ⟨D, hD, hd⟩ := exists_gridDerivativeBound_conjCyclicPhase θ
  let C := 1 + A * B + A * D
  refine ⟨C, by dsimp [C]; linarith [mul_nonneg hA hB, mul_nonneg hA hD], ?_⟩
  intro L _ hL
  constructor
  · refine (norm_oneCycleMultiplier_le _ _).trans ((hnorm L _ (cyclicPhaseTorus_smooth L θ) B hB
      (hp L hL)).trans ?_)
    dsimp [C]
    linarith [mul_nonneg hA hD]
  · refine (norm_oneCycleMultiplier_le _ _).trans ((hnorm L _ (conjCyclicPhaseTorus_smooth L θ) D hD
      (hd L hL)).trans ?_)
    dsimp [C]
    linarith [mul_nonneg hA hB]

end ShowcaseProofs.D
