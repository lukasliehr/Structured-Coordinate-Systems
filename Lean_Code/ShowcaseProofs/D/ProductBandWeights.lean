module

public import Mathlib.Analysis.PSeries
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

/-! Summability of the Fourier coefficient majorant in ft:prod. -/

noncomputable section
open Finset

namespace ShowcaseProofs.D

def bandDecayWeight (s : ℕ) (n : ℤ) : ℝ := ((1 + |(n : ℝ)|) ^ s)⁻¹

theorem bandDecayWeight_nonneg (s : ℕ) (n : ℤ) : 0 ≤ bandDecayWeight s n := by
  unfold bandDecayWeight
  positivity

theorem summable_bandDecayWeight {s : ℕ} (hs : 1 < s) :
    Summable (bandDecayWeight s) := by
  have h := (Real.summable_nat_pow_inv (p := s)).mpr hs
  have h' : Summable (fun n : ℕ => ((1 + (n : ℝ)) ^ s)⁻¹) := by
    simpa only [Nat.cast_add, Nat.cast_one, add_comm (1 : ℝ)] using
      (summable_nat_add_iff (f := fun n : ℕ => ((n : ℝ) ^ s)⁻¹) 1).mpr h
  rw [summable_int_iff_summable_nat_and_neg]
  have hAbs (n : ℕ) : |(n : ℝ)| = n := abs_of_nonneg (Nat.cast_nonneg n)
  constructor
  · simpa only [bandDecayWeight, Int.cast_natCast, hAbs] using h'
  · simpa only [bandDecayWeight, Int.cast_neg, Int.cast_natCast, abs_neg, hAbs] using h'


theorem summable_productBandDecayWeight (k : ℕ) {s : ℕ} (hs : 1 < s) :
    Summable (fun n : Fin k → ℤ => ∏ i, bandDecayWeight s (n i)) := by
  induction k with
  | zero =>
    exact (hasSum_fintype _).summable
  | succ k ih =>
    let e := Fin.consEquiv (fun _ : Fin (k + 1) => ℤ)
    apply e.summable_iff.mp
    have hEq (z : ℤ × (Fin k → ℤ)) : (∏ i, bandDecayWeight s (e z i)) =
        bandDecayWeight s z.1 * ∏ i, bandDecayWeight s (z.2 i) := by
      rw [Fin.prod_univ_succ]
      simp only [e, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
    simp_rw [Function.comp_def, hEq]
    have hn (z : ℤ × (Fin k → ℤ)) : 0 ≤ bandDecayWeight s z.1 *
        ∏ i, bandDecayWeight s (z.2 i) :=
      mul_nonneg (bandDecayWeight_nonneg _ _) (prod_nonneg fun _ _ => bandDecayWeight_nonneg _ _)
    apply (summable_prod_of_nonneg hn).mpr
    refine ⟨fun n : ℤ => ih.mul_left (bandDecayWeight s n), ?_⟩
    simp_rw [tsum_mul_left]
    exact (summable_bandDecayWeight hs).mul_right _

/-- Three powers of growth from the one-dimensional band estimate leave
five powers of decay from the eighth-order integration by parts. -/
theorem productBandDecayWeight_mul_growth {k : ℕ} (n : Fin k → ℤ) :
    (∏ i, bandDecayWeight 8 (n i)) * (∏ i, (1 + |(n i : ℝ)|) ^ (3 : ℕ)) =
      ∏ i, bandDecayWeight 5 (n i) := by
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  unfold bandDecayWeight
  have hn : (1 : ℝ) + |(n i : ℝ)| ≠ 0 := by positivity
  field_simp

end ShowcaseProofs.D
