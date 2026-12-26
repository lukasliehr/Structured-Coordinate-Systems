module

public import Lean_Code.ShowcaseProofs.D.FiniteGridCycleMultiplier
public import Lean_Code.ShowcaseProofs.D.CyclicOperator

@[expose] public section

/-! Operator form of the bounded finite-grid multipliers. -/

noncomputable section
open Finset
open scoped ENNReal

namespace ShowcaseProofs.D

def finiteLpArrayEquiv {G 𝕜 : Type*} [Finite G] [NontriviallyNormedField 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] : FiniteLp G 𝕜 p ≃ₗ[𝕜] (G → 𝕜) where
  toFun f := f
  invFun f := ⟨f, Memℓp.all _⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem finiteArrayNorm_eq_norm_finiteLp {G : Type*} [Fintype G] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 0 < p.toReal) (f : FiniteLp G ℂ p) :
    finiteArrayNorm univ p.toReal (fun j => f j) = ‖f‖ := by
  rw [finiteArrayNorm, lp.norm_eq_tsum_rpow hp, tsum_fintype, one_div]

def finiteGridMultiplier {k L : ℕ} [NeZero L] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 0 < p.toReal) (m : UnitAddTorus (Fin k) → ℂ) :
    FiniteLp (Fin k → ZMod L) ℂ p →L[ℂ] FiniteLp (Fin k → ZMod L) ℂ p :=
  indexedCycleConvolution hp (finiteGridResidue L) (finiteGridKernel m)

theorem finiteGridMultiplier_apply {k L : ℕ} [NeZero L] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 0 < p.toReal) (m : UnitAddTorus (Fin k) → ℂ)
    (hm : Summable (fun j => ‖finiteGridKernel m j‖)) (f : FiniteLp (Fin k → ZMod L) ℂ p)
    (u : Fin k → ZMod L) :
    finiteGridMultiplier hp m f u = finiteGridCycleConvolve (finiteGridKernel m) (fun j => f j) u := by
  have hs := (lp.evalCLM ℂ (fun _ : Fin k → ZMod L => ℂ) p u).hasSum
    (hasSum_indexedCycleConvolution_apply hp (finiteGridResidue L) (finiteGridKernel m) hm f)
  have he := hs.tsum_eq
  change (∑' j, finiteGridKernel m j * f (u - finiteGridResidue L j)) =
    finiteGridMultiplier hp m f u at he
  rw [← he]
  exact tsum_congr fun j => mul_comm _ _

theorem exists_finiteGridMultiplier_opNorm (k : ℕ) [NeZero k] {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] (hpq : p.toReal.HolderConjugate q.toReal) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℕ) [NeZero L] (m : C(UnitAddTorus (Fin k), ℂ))
      (hm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (m ∘ finiteGridTorusMap))
      (B : ℝ), 0 ≤ B → finiteGridMixedDerivativeBound (m ∘ finiteGridTorusMap) B →
      ‖finiteGridMultiplier (L := L) hpq.pos m‖ ≤ C * B := by
  obtain ⟨C, hC, hbound⟩ := exists_finiteGridCycleMultiplierBound k hpq
  refine ⟨C, hC, ?_⟩
  intro L _ m hm B hB hb
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC hB) fun f => ?_
  rw [← finiteArrayNorm_eq_norm_finiteLp hpq.pos, ← finiteArrayNorm_eq_norm_finiteLp hpq.pos f]
  simp_rw [finiteGridMultiplier_apply hpq.pos m (summable_norm_finiteGridKernel m hm)]
  exact hbound L m hm B hB hb (fun j => f j)

theorem finiteGridMultiplier_character {k L : ℕ} [NeZero L] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 0 < p.toReal) (m : C(UnitAddTorus (Fin k), ℂ))
    (hm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (m ∘ finiteGridTorusMap))
    (u : Fin k → ZMod L) :
    finiteGridMultiplier hp m (finiteLpArrayEquiv.symm (finiteGridCharacter u)) =
      m (finiteGridSample u) •
        (finiteLpArrayEquiv.symm (finiteGridCharacter u) : FiniteLp (Fin k → ZMod L) ℂ p) := by
  apply lp.ext
  funext v
  rw [finiteGridMultiplier_apply hp m (summable_norm_finiteGridKernel m hm)]
  exact finiteGridCycleConvolve_character m hm u v

theorem finiteGridMultiplier_cycleShift {k L : ℕ} [NeZero L] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 0 < p.toReal) (m : UnitAddTorus (Fin k) → ℂ)
    (hm : Summable (fun j => ‖finiteGridKernel m j‖)) (u : Fin k → ZMod L)
    (f : FiniteLp (Fin k → ZMod L) ℂ p) :
    finiteGridMultiplier hp m (cycleShift hp u f) =
      cycleShift hp u (finiteGridMultiplier hp m f) := by
  apply lp.ext
  funext v
  rw [cycleShift_apply, finiteGridMultiplier_apply hp m hm, finiteGridMultiplier_apply hp m hm]
  unfold finiteGridCycleConvolve
  apply tsum_congr
  intro j
  have he : v - finiteGridResidue L j - u = v - u - finiteGridResidue L j := by abel
  dsimp only
  rw [cycleShift_apply, he]

end ShowcaseProofs.D
