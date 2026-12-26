module

public import Lean_Code.ShowcaseProofs.D.FiniteGridPairing
public import Lean_Code.ShowcaseProofs.D.FiniteArrayDuality

@[expose] public section

/-! The uniform bound for finitely supported lattice inputs and arbitrary finite output sets. -/

noncomputable section
open MeasureTheory Finset
open scoped ENNReal ComplexConjugate SchwartzMap

namespace ShowcaseProofs.D

theorem norm_finiteGridEncode {k : ℕ} [NeZero k] (J : Finset (Fin k → ℤ))
    (a : (Fin k → ℤ) → ℂ) {p : ℝ} (hp : 1 < p) :
    ‖(finiteGridEncode J a).toLp (ENNReal.ofReal p) volume‖ =
      finiteArrayNorm J p a * ‖(finiteGridBumpSchwartz k).toLp (ENNReal.ofReal p) volume‖ := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp.le⟩
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have he := norm_finiteGridEncode_rpow J a (ENNReal.ofReal p)
    (ENNReal.ofReal_ne_zero_iff.mpr hp₀) ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp₀.le] at he
  have hr (s : ℝ) (hs : 0 ≤ s) : (s ^ p) ^ p⁻¹ = s := by
    rw [← Real.rpow_mul hs, mul_inv_cancel₀ hp₀.ne', Real.rpow_one]
  have hs := congrArg (fun s : ℝ => s ^ p⁻¹) he
  rw [hr _ (norm_nonneg _), Real.mul_rpow (sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
    (Real.rpow_nonneg (norm_nonneg _) _), hr _ (norm_nonneg _)] at hs
  exact hs

theorem exists_finiteGridLatticeBound (k : ℕ) [NeZero k] {p q : ℝ} (hpq : p.HolderConjugate q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : C(UnitAddTorus (Fin k), ℂ))
      (hm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (m ∘ finiteGridTorusMap))
      (B : ℝ), 0 ≤ B → bandMixedDerivativeBound (finiteGridSymbol (m ∘ finiteGridTorusMap) hm) B →
      ∀ (J S : Finset (Fin k → ℤ)) (a : (Fin k → ℤ) → ℂ),
        finiteArrayNorm S p (fun l => ∑ j ∈ J, a j * finiteGridKernel m (l - j)) ≤
          C * B * finiteArrayNorm J p a := by
  obtain ⟨M, hM, hpair⟩ := productMultiplier_fourier_pairing_bound k hpq
  let P := ENNReal.ofReal p
  let Q := ENNReal.ofReal q
  let _ : Fact (1 ≤ P) := ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hpq.lt.le⟩
  let _ : Fact (1 ≤ Q) := ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hpq.symm.lt.le⟩
  let cP := ‖(finiteGridBumpSchwartz k).toLp P volume‖
  let cQ := ‖(finiteGridBumpSchwartz k).toLp Q volume‖
  have hc : 0 ≤ M * cP * cQ :=
    mul_nonneg (mul_nonneg hM (norm_nonneg ((finiteGridBumpSchwartz k).toLp P volume)))
      (norm_nonneg ((finiteGridBumpSchwartz k).toLp Q volume))
  refine ⟨M * cP * cQ, hc, ?_⟩
  intro m hm B hB hmB J S a
  apply finiteArrayNorm_le_of_pairings S hpq _
    (mul_nonneg (mul_nonneg hc hB) (finiteArrayNorm_nonneg J p a))
  intro b
  have he (l : Fin k → ℤ) :
      (∑ j ∈ J, a j * finiteGridKernel m (l - j)) * conj (b l) =
        ∑ j ∈ J, (a j * conj (b l)) * finiteGridKernel m (l - j) := by
    rw [sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  simp_rw [he]
  rw [← integral_finiteGridEncode_pair m hm, integral_productMultiplierSchwartzCLM_pair]
  refine (hpair _ hB hmB _ _).trans_eq ?_
  have hn (r : ℝ≥0∞) (f : 𝓢(BandEuclidean k, ℂ)) :
      lpNorm f r volume = ‖f.toLp r volume‖ := by
    rw [SchwartzMap.norm_toLp, toReal_eLpNorm]
  rw [hn, hn, norm_finiteGridEncode _ _ hpq.lt, norm_finiteGridEncode _ _ hpq.symm.lt]
  change M * B * (finiteArrayNorm J p a * cP) * (finiteArrayNorm S q b * cQ) = _
  ring

end ShowcaseProofs.D
