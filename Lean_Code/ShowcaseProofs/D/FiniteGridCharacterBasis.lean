module

public import Lean_Code.ShowcaseProofs.D.FiniteGridLinearOperator
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

@[expose] public section

/-! The product characters form a basis of the finite counting space. -/

noncomputable section
open Finset Module
open scoped ENNReal

namespace ShowcaseProofs.D

def finiteGridAddChar {k L : ℕ} [NeZero L] (u : Fin k → ZMod L) :
    AddChar (Fin k → ZMod L) ℂ where
  toFun := finiteGridCharacter u
  map_zero_eq_one' := by simp [finiteGridCharacter]
  map_add_eq_mul' v w := by
    simp only [finiteGridCharacter, Pi.add_apply, mul_add, AddChar.map_add_eq_mul, prod_mul_distrib]

theorem finiteGridAddChar_injective {k L : ℕ} [NeZero L] :
    Function.Injective (finiteGridAddChar (k := k) (L := L)) := by
  classical
  intro u v h
  funext i
  let a : Fin k → ZMod L := Pi.single i 1
  have he (w : Fin k → ZMod L) : finiteGridAddChar w a = ZMod.stdAddChar (w i) := by
    change (∏ j, ZMod.stdAddChar (w j * a j)) = _
    rw [prod_eq_single i]
    · simp [a]
    · intro j _ hj
      simp [a, Pi.single_eq_of_ne hj]
    · simp
  apply ZMod.injective_stdAddChar
  rw [← he, ← he, h]

def finiteGridCharacterBasis (k L : ℕ) [NeZero L] {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    Basis (Fin k → ZMod L) ℂ (FiniteLp (Fin k → ZMod L) ℂ p) :=
  (basisOfLinearIndependentOfCardEqFinrank
    ((AddChar.linearIndependent (Fin k → ZMod L) ℂ).comp
      (finiteGridAddChar (k := k) (L := L)) finiteGridAddChar_injective)
    (Module.finrank_fintype_fun_eq_card ℂ).symm).map finiteLpArrayEquiv.symm

theorem finiteGridCharacterBasis_apply {k L : ℕ} [NeZero L] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : Fin k → ZMod L) :
    finiteGridCharacterBasis k L (p := p) u = (finiteLpArrayEquiv (p := p)).symm (finiteGridCharacter u) := by
  simp only [finiteGridCharacterBasis, Basis.map_apply, coe_basisOfLinearIndependentOfCardEqFinrank]
  rfl

theorem finiteGridCharacterBasis_ext {k L : ℕ} [NeZero L] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {A B : FiniteLp (Fin k → ZMod L) ℂ p →L[ℂ] FiniteLp (Fin k → ZMod L) ℂ p}
    (h : ∀ u, A (finiteGridCharacterBasis k L u) = B (finiteGridCharacterBasis k L u)) :
    A = B := by
  apply ContinuousLinearMap.coe_injective
  exact (finiteGridCharacterBasis k L).ext h

theorem cycleShift_finiteGridCharacterBasis {k L : ℕ} [NeZero L] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 0 < p.toReal) (j u : Fin k → ZMod L) :
    cycleShift hp j (finiteGridCharacterBasis k L (p := p) u) =
      finiteGridCharacter u (-j) • finiteGridCharacterBasis k L u := by
  apply lp.ext
  funext v
  rw [cycleShift_apply, finiteGridCharacterBasis_apply]
  exact (finiteGridCharacter_sub u v j).trans (mul_comm _ _)

theorem cycleShift_commutes_of_finiteGridCharacter {k L : ℕ} [NeZero L]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 0 < p.toReal) (j : Fin k → ZMod L)
    (T : FiniteLp (Fin k → ZMod L) ℂ p →L[ℂ] FiniteLp (Fin k → ZMod L) ℂ p)
    (c : (Fin k → ZMod L) → ℂ)
    (h : ∀ u, T (finiteGridCharacterBasis k L u) = c u • finiteGridCharacterBasis k L u) :
    Commute (cycleShift hp j).toContinuousLinearMap T := by
  apply finiteGridCharacterBasis_ext
  intro u
  change cycleShift hp j (T (finiteGridCharacterBasis k L u)) =
    T (cycleShift hp j (finiteGridCharacterBasis k L u))
  rw [h, map_smul, cycleShift_finiteGridCharacterBasis, map_smul, h, smul_smul, smul_smul,
    mul_comm]

end ShowcaseProofs.D
