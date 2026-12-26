module

public import Lean_Code.ShowcaseProofs.D.ProductBandFourierSeries

@[expose] public section

/-! Localized Fourier expansion after the auxiliary annular cutoffs have
removed the periodic copies. -/

noncomputable section
open Finset Set
open scoped SchwartzMap

namespace ShowcaseProofs.D

def productBandCutoff (u : ℝ) : ℝ := annularBandCutoff (1 / 2) 2 u
def productBandLargerCutoff (u : ℝ) : ℝ := annularBandCutoff (1 / 4) 4 u

theorem productBandCutoff_mul_annular (u : ℝ) :
    productBandCutoff u * dyadicAnnular u = dyadicAnnular u := by
  by_cases h : (1 : ℝ) / 2 ≤ |u| ∧ |u| ≤ 2
  · rw [productBandCutoff, annularBandCutoff_eq_one (by norm_num) (by norm_num) h.1 h.2, one_mul]
  · push Not at h
    rcases lt_or_ge |u| (1 / 2) with ha | ha
    · rw [dyadicAnnular_eq_zero (Or.inl ha.le), mul_zero]
    · rw [dyadicAnnular_eq_zero (Or.inr (h ha).le), mul_zero]

theorem productBandLargerCutoff_mul_cutoff (u : ℝ) :
    productBandLargerCutoff u * productBandCutoff u = productBandCutoff u := by
  by_cases h : (1 : ℝ) / 4 ≤ |u| ∧ |u| ≤ 4
  · rw [productBandLargerCutoff, annularBandCutoff_eq_one (by norm_num) (by norm_num) h.1 h.2, one_mul]
  · push Not at h
    rcases lt_or_ge |u| (1 / 4) with ha | ha
    · rw [productBandCutoff, annularBandCutoff_eq_zero (by norm_num) (by norm_num) (Or.inl (by linarith)), mul_zero]
    · rw [productBandCutoff, annularBandCutoff_eq_zero (by norm_num) (by norm_num) (Or.inr (by linarith [h ha])),
        mul_zero]

private theorem productBandCutoff_eq_zero_of_large {u : ℝ} (hu : 4 ≤ |u|) :
    productBandCutoff u = 0 :=
  annularBandCutoff_eq_zero (by norm_num) (by norm_num) (Or.inr (by linarith))

theorem localizedBandCutoff_preserves {k : ℕ} (m : 𝓢(BandEuclidean k, ℂ)) (j : Fin k → ℤ)
    (x : BandEuclidean k) :
    (∏ i, (productBandCutoff (x i) : ℂ)) * localizedBandSchwartz m j x =
      localizedBandSchwartz m j x := by
  simp only [localizedBandSchwartz_apply, localizedBandSymbol]
  rw [mul_left_comm, ← prod_mul_distrib]
  simp_rw [← Complex.ofReal_mul, productBandCutoff_mul_annular]

def productBandAtomSymbol {k : ℕ} (P : ℝ) (n j : Fin k → ℤ)
    (φ : ℝ → ℝ) (ξ : BandEuclidean k) : ℂ :=
  ∏ i, (φ ((2 : ℝ) ^ (-j i) * ξ i) : ℂ) *
    Complex.exp (((2 * Real.pi * (n i : ℝ) * ((2 : ℝ) ^ (-j i) * ξ i) / P : ℝ) : ℂ) * Complex.I)

theorem hasSum_localizedBandExpansion {k : ℕ} {P : ℝ} (hP : 8 < P)
    (m : 𝓢(BandEuclidean k, ℂ)) {B : ℝ} (hB : 0 ≤ B) (hm : bandMixedDerivativeBound m B)
    (j : Fin k → ℤ) (ξ : BandEuclidean k) :
    HasSum (fun n : Fin k → ℤ => localizedBandFourierCoeff m j P n *
      productBandAtomSymbol P n j productBandCutoff ξ)
      ((m ξ) * ∏ i, (dyadicAnnular ((2 : ℝ) ^ (-j i) * ξ i) : ℂ)) := by
  let x := bandRectangleRescale (fun i => -j i) ξ
  have hs : bandRectangleRescale j x = ξ := (bandRectangleDilation j).apply_symm_apply ξ
  have hval : localizedBandSchwartz m j x =
      m ξ * ∏ i, (dyadicAnnular ((2 : ℝ) ^ (-j i) * ξ i) : ℂ) := by
    rw [localizedBandSchwartz_apply, localizedBandSymbol, hs]
    rfl
  rw [← hval]
  by_cases h : ∀ i, |x i| ≤ P / 2
  · have hsum := (hasSum_localizedBandFourierSeries (by linarith : 4 < P) m hB hm j x h).mul_left
      (∏ i, (productBandCutoff (x i) : ℂ))
    rw [localizedBandCutoff_preserves] at hsum
    have he : (fun n : Fin k → ℤ => localizedBandFourierCoeff m j P n *
        productBandAtomSymbol P n j productBandCutoff ξ) =
        fun n => (∏ i, (productBandCutoff (x i) : ℂ)) *
          (localizedBandFourierCoeff m j P n *
            ∏ i, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n i : ℂ) * (x i : ℂ) / (P : ℂ))) := by
      funext n
      rw [mul_left_comm, ← prod_mul_distrib]
      congr 1
      unfold productBandAtomSymbol
      apply prod_congr rfl
      intro i _
      have hx : x i = (2 : ℝ) ^ (-j i) * ξ i := rfl
      rw [hx]
      congr 2
      push_cast
      ring
    rw [he]
    exact hsum
  · push Not at h
    obtain ⟨i, hi⟩ := h
    have h4 : 4 ≤ |x i| := by linarith
    have h0 : localizedBandSchwartz m j x = 0 := by
      rw [localizedBandSchwartz_apply]
      exact localizedBandSymbol_eq_zero m j i (Or.inr (by linarith))
    rw [h0]
    have hz (n : Fin k → ℤ) : productBandAtomSymbol P n j productBandCutoff ξ = 0 := by
      unfold productBandAtomSymbol
      apply prod_eq_zero (mem_univ i)
      change (productBandCutoff (x i) : ℂ) * _ = 0
      simp [productBandCutoff_eq_zero_of_large h4]
    simp only [hz, mul_zero]
    exact hasSum_zero

end ShowcaseProofs.D
