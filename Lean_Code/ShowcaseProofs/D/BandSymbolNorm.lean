module

public import Lean_Code.ShowcaseProofs.D.DyadicBandOverlap
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

/-! The uniform pointwise symbol bound in `Showcase-D.tex`, `ft:bands`. -/

open scoped BigOperators

namespace ShowcaseProofs.D

/-- A finite signed sum of dyadically rescaled and modulated bands. -/
noncomputable def signedBandSymbol (P : ℝ) (n : ℤ) (J : Finset ℤ)
    (ε : ℤ → ℝ) (φ : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  ∑ j ∈ J, (ε j : ℂ) * φ ((2 : ℝ) ^ (-j) * ξ) *
    Complex.exp (((2 * Real.pi * (n : ℝ) * ((2 : ℝ) ^ (-j) * ξ) / P : ℝ) : ℂ) * Complex.I)

/-- The maximum symbol size is bounded by the band height times the dyadic overlap. -/
theorem norm_signedBandSymbol_le {a b M : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (P : ℝ) (n : ℤ) (J : Finset ℤ) (ε : ℤ → ℝ) (φ : ℝ → ℂ) (ξ : ℝ)
    (hε : ∀ j ∈ J, |ε j| ≤ 1) (hM : ∀ u, ‖φ u‖ ≤ M)
    (hvanish : ∀ u, ¬ (a ≤ |u| ∧ |u| ≤ b) → φ u = 0) :
    ‖signedBandSymbol P n J ε φ ξ‖ ≤
      ((⌊(Real.log b - Real.log a) / Real.log 2⌋₊ : ℝ) + 1) * M := by
  let active := J.filter (fun j => a ≤ |(2 : ℝ) ^ (-j) * ξ| ∧ |(2 : ℝ) ^ (-j) * ξ| ≤ b)
  let term (j : ℤ) : ℂ := (ε j : ℂ) * φ ((2 : ℝ) ^ (-j) * ξ) *
    Complex.exp (((2 * Real.pi * (n : ℝ) * ((2 : ℝ) ^ (-j) * ξ) / P : ℝ) : ℂ) * Complex.I)
  have hrestrict : signedBandSymbol P n J ε φ ξ = ∑ j ∈ active, term j := by
    symm
    change (∑ j ∈ active, term j) = ∑ j ∈ J, term j
    refine Finset.sum_subset (Finset.filter_subset _ _) (fun j hj hnot => ?_)
    have hout : ¬ (a ≤ |(2 : ℝ) ^ (-j) * ξ| ∧ |(2 : ℝ) ^ (-j) * ξ| ≤ b) :=
      fun h => hnot (Finset.mem_filter.mpr ⟨hj, h⟩)
    simp only [term, hvanish _ hout, mul_zero, zero_mul]
  have hterm (j : ℤ) (hj : j ∈ active) : ‖term j‖ ≤ M := by
    have he := hε j (Finset.mem_filter.mp hj).1
    dsimp [term]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact (mul_le_of_le_one_left (norm_nonneg _) he).trans (hM _)
  have hcard : (active.card : ℝ) ≤
      (⌊(Real.log b - Real.log a) / Real.log 2⌋₊ : ℝ) + 1 := by
    exact_mod_cast card_filter_dyadic_band_le ha hab ξ J
  rw [hrestrict]
  calc
    _ ≤ ∑ j ∈ active, ‖term j‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ active, M := Finset.sum_le_sum hterm
    _ = (active.card : ℝ) * M := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard ((norm_nonneg (φ 0)).trans (hM 0))

end ShowcaseProofs.D
