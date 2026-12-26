module

public import Lean_Code.ShowcaseProofs.D.FiniteGridLatticeBound
public import Lean_Code.ShowcaseProofs.D.FiniteGridKernelSummability
public import Lean_Code.ShowcaseProofs.D.FiniteGridBoundaryLimit
public import Lean_Code.ShowcaseProofs.D.FiniteGridSymbolDerivatives
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

@[expose] public section

/-! The periodized convolution acts by the sampled symbol on each finite character. -/

noncomputable section
open Finset
open scoped ComplexConjugate

namespace ShowcaseProofs.D

def finiteGridCharacter {k L : ℕ} [NeZero L] (u v : Fin k → ZMod L) : ℂ :=
  ∏ i, ZMod.stdAddChar (u i * v i)

def finiteGridSample {k L : ℕ} (u : Fin k → ZMod L) : UnitAddTorus (Fin k) :=
  finiteGridTorusMap (WithLp.toLp 2 fun i => ((u i).val : ℝ) / L)

theorem mFourier_finiteGridSample {k L : ℕ} [NeZero L] (u : Fin k → ZMod L)
    (j : Fin k → ℤ) :
    UnitAddTorus.mFourier j (finiteGridSample u) =
      finiteGridCharacter u (finiteGridResidue L j) := by
  unfold finiteGridSample finiteGridTorusMap finiteGridCharacter
  rw [unitTorusMonomial_eq]
  apply prod_congr rfl
  intro i _
  change Complex.exp (2 * ↑Real.pi * Complex.I * (j i : ℂ) * (((u i).val : ℝ) / L : ℝ)) =
    ZMod.stdAddChar (u i * (j i : ZMod L))
  have hcast : ((((u i).val : ℤ) * j i : ℤ) : ZMod L) = u i * (j i : ZMod L) := by
    rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [← hcast, ZMod.stdAddChar_coe]
  push_cast
  congr 1
  ring

theorem finiteGridCharacter_sub {k L : ℕ} [NeZero L] (u v w : Fin k → ZMod L) :
    finiteGridCharacter u (v - w) = finiteGridCharacter u v * finiteGridCharacter u (-w) := by
  simp only [finiteGridCharacter, Pi.sub_apply, Pi.neg_apply, ← prod_mul_distrib, ← AddChar.map_add_eq_mul,
    ← mul_add, sub_eq_add_neg]

set_option maxHeartbeats 700000 in
theorem finiteGridCycleConvolve_character {k L : ℕ} [NeZero L]
    (m : C(UnitAddTorus (Fin k), ℂ))
    (hm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (m ∘ finiteGridTorusMap))
    (u v : Fin k → ZMod L) :
    finiteGridCycleConvolve (finiteGridKernel m) (finiteGridCharacter u) v =
      m (finiteGridSample u) * finiteGridCharacter u v := by
  have hsum : Summable (UnitAddTorus.mFourierCoeff m) := by
    have h := (summable_norm_finiteGridKernel m hm).of_norm
    have he : Summable (fun j => finiteGridKernel m (-j)) :=
      (Equiv.neg (Fin k → ℤ)).summable_iff.mpr h
    have heq : (fun j => finiteGridKernel m (-j)) = UnitAddTorus.mFourierCoeff m :=
      funext fun j => by simp only [finiteGridKernel, neg_neg]
    exact heq ▸ he
  have hseries := (UnitAddTorus.hasSum_mFourier_series_apply_of_summable
    (f := m) hsum (finiteGridSample u)).tsum_eq
  have hseries' : (∑' j : Fin k → ℤ,
      finiteGridCharacter u (-finiteGridResidue L j) * finiteGridKernel m j) =
        m (finiteGridSample u) := by
    have he (j : Fin k → ℤ) :
        finiteGridCharacter u (-finiteGridResidue L j) =
          UnitAddTorus.mFourier (-j) (finiteGridSample u) := by
      rw [mFourier_finiteGridSample]
      congr 1
      funext i
      exact (Int.cast_neg _).symm
    simp_rw [he, finiteGridKernel]
    calc
      _ = ∑' j, UnitAddTorus.mFourier j (finiteGridSample u) * UnitAddTorus.mFourierCoeff m j :=
        (Equiv.neg (Fin k → ℤ)).tsum_eq _
      _ = _ := by simpa [smul_eq_mul, mul_comm] using hseries
  simp only [finiteGridCycleConvolve, finiteGridCharacter_sub, mul_assoc, tsum_mul_left, hseries',
    mul_comm]

theorem exists_finiteGridCycleMultiplierBound (k : ℕ) [NeZero k] {p q : ℝ}
    (hpq : p.HolderConjugate q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℕ) [NeZero L] (m : C(UnitAddTorus (Fin k), ℂ))
      (hm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (m ∘ finiteGridTorusMap))
      (B : ℝ), 0 ≤ B → finiteGridMixedDerivativeBound (m ∘ finiteGridTorusMap) B →
      ∀ y : (Fin k → ZMod L) → ℂ,
        finiteArrayNorm univ p (finiteGridCycleConvolve (finiteGridKernel m) y) ≤
          C * B * finiteArrayNorm univ p y := by
  obtain ⟨A, hA, hlat⟩ := exists_finiteGridLatticeBound k hpq
  obtain ⟨D, hD, hderiv⟩ := exists_finiteGridSymbolDerivativeBound k
  refine ⟨A * D, mul_nonneg hA hD, ?_⟩
  intro L _ m hm B hB hb y
  rw [mul_assoc A D B]
  exact finiteGridCycleBound_of_lattice hpq.lt (summable_norm_finiteGridKernel m hm)
    (hlat m hm (D * B) (mul_nonneg hD hB) (hderiv _ hm hB hb)) y

end ShowcaseProofs.D
