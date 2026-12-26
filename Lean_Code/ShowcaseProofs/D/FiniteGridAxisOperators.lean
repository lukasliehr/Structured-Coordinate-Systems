module

public import Lean_Code.ShowcaseProofs.D.FiniteGridCharacterBasis
public import Lean_Code.ShowcaseProofs.D.FiniteLpFibers

@[expose] public section

/-! Lift diagonal cycle operators along a coordinate of a finite product. -/

noncomputable section
open Finset
open scoped ENNReal

namespace ShowcaseProofs.D

def finiteLpReindex {G H 𝕜 : Type*} [Finite G] [Finite H] [NontriviallyNormedField 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 0 < p.toReal) (e : G ≃ H) :
    FiniteLp G 𝕜 p ≃ₗᵢ[𝕜] FiniteLp H 𝕜 p where
  toFun f := ⟨fun h => f (e.symm h), Memℓp.all _⟩
  invFun f := ⟨fun g => f (e g), Memℓp.all _⟩
  left_inv f := lp.ext (funext fun g => congrArg f (e.symm_apply_apply g))
  right_inv f := lp.ext (funext fun h => congrArg f (e.apply_symm_apply h))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' f := by
    rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp f]
    congr 1
    exact e.symm.tsum_eq (fun g => ‖f g‖ ^ p.toReal)

def finiteGridAxisEquiv {k L : ℕ} (i : Fin (k+1)) :
    (Fin (k+1) → ZMod L) ≃ ZMod L × (Fin k → ZMod L) :=
  (i.insertNthEquiv fun _ => ZMod L).symm

def finiteGridAxisLift {k L : ℕ} [NeZero L] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 0 < p.toReal) (i : Fin (k+1))
    (T : FiniteLp (ZMod L) ℂ p →L[ℂ] FiniteLp (ZMod L) ℂ p) :
    FiniteLp (Fin (k+1) → ZMod L) ℂ p →L[ℂ] FiniteLp (Fin (k+1) → ZMod L) ℂ p :=
  finiteLpFiberLift hp (finiteGridAxisEquiv i) T

theorem norm_finiteGridAxisLift_le {k L : ℕ} [NeZero L] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 0 < p.toReal) (i : Fin (k+1))
    (T : FiniteLp (ZMod L) ℂ p →L[ℂ] FiniteLp (ZMod L) ℂ p) :
    ‖finiteGridAxisLift hp i T‖ ≤ ‖T‖ := finiteLpFiberLift_norm_le hp _ T

def oneCycleCharacter {L : ℕ} [NeZero L] {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : ZMod L) :
    FiniteLp (ZMod L) ℂ p :=
  finiteLpArrayEquiv.symm (fun v => ZMod.stdAddChar (u * v))

@[simp] theorem oneCycleCharacter_apply {L : ℕ} [NeZero L] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u v : ZMod L) : oneCycleCharacter (p := p) u v = ZMod.stdAddChar (u * v) := rfl

theorem finiteGridAxisLift_character {k L : ℕ} [NeZero L] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 0 < p.toReal) (i : Fin (k+1))
    (T : FiniteLp (ZMod L) ℂ p →L[ℂ] FiniteLp (ZMod L) ℂ p)
    (c : ZMod L → ℂ) (hT : ∀ u, T (oneCycleCharacter u) = c u • oneCycleCharacter u)
    (u : Fin (k+1) → ZMod L) :
    finiteGridAxisLift hp i T (finiteGridCharacterBasis (k+1) L u) =
      c (u i) • finiteGridCharacterBasis (k+1) L u := by
  let e := finiteGridAxisEquiv (L := L) i
  let a (y : Fin k → ZMod L) := ∏ j, ZMod.stdAddChar (u (i.succAbove j) * y j)
  let f := finiteGridCharacterBasis (p := p) (k+1) L u
  have hf (v : Fin (k+1) → ZMod L) :
      f v = ZMod.stdAddChar (u i * v i) * a (i.removeNth v) := by
    change finiteGridCharacterBasis (p := p) (k+1) L u v = _
    rw [finiteGridCharacterBasis_apply]
    change (∏ j, ZMod.stdAddChar (u j * v j)) = _
    exact Fin.prod_univ_succAbove _ i
  have hslice (y : Fin k → ZMod L) : finiteLpFiber e f y = a y • oneCycleCharacter (u i) := by
    apply lp.ext
    funext x
    change f (i.insertNth x y) = a y * ZMod.stdAddChar (u i * x)
    rw [hf, Fin.insertNth_apply_same, Fin.removeNth_insertNth, mul_comm]
  apply lp.ext
  funext v
  change finiteLpFiberLift hp e T f v = c (u i) * f v
  rw [finiteLpFiberLift_apply, hslice, map_smul, hT, hf]
  change a (i.removeNth v) * (c (u i) * ZMod.stdAddChar (u i * v i)) =
    c (u i) * (ZMod.stdAddChar (u i * v i) * a (i.removeNth v))
  ring

end ShowcaseProofs.D
