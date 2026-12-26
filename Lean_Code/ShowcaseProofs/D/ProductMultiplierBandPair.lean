module

public import Lean_Code.ShowcaseProofs.D.EuclideanBandAtoms
public import Lean_Code.ShowcaseProofs.D.ProductBandExpansion

@[expose] public section

/-! The larger annular cutoff can be inserted on the dual test function. -/

noncomputable section
open MeasureTheory Finset
open scoped ENNReal FourierTransform SchwartzMap ComplexConjugate

namespace ShowcaseProofs.D

def productBandCutoffComplex (u : ℝ) : ℂ := productBandCutoff u
def productBandLargerCutoffComplex (u : ℝ) : ℂ := productBandLargerCutoff u

theorem productBandCutoffComplex_support :
    HasCompactSupport productBandCutoffComplex :=
  (hasCompactSupport_annularBandCutoff (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 2)).mono' (fun x hx => subset_closure
      (fun he => hx (by simp only [productBandCutoffComplex, productBandCutoff, he, Complex.ofReal_zero])))

theorem productBandLargerCutoffComplex_support :
    HasCompactSupport productBandLargerCutoffComplex :=
  (hasCompactSupport_annularBandCutoff (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num : (0 : ℝ) < 4)).mono' (fun x hx => subset_closure
      (fun he => hx (by simp only [productBandLargerCutoffComplex, productBandLargerCutoff, he, Complex.ofReal_zero])))

theorem productBandCutoffComplex_smooth :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) productBandCutoffComplex :=
  Complex.ofRealCLM.contDiff.comp (contDiff_annularBandCutoff _ _)

theorem productBandLargerCutoffComplex_smooth :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) productBandLargerCutoffComplex :=
  Complex.ofRealCLM.contDiff.comp (contDiff_annularBandCutoff _ _)

theorem productBandCutoffComplex_vanishes (x : ℝ) (hx : ¬ (1 / 4 ≤ |x| ∧ |x| ≤ 4)) :
    productBandCutoffComplex x = 0 := by
  rw [productBandCutoffComplex, productBandCutoff, annularBandCutoff_eq_zero
    (by norm_num) (by norm_num) ?_, Complex.ofReal_zero]
  push Not at hx
  by_cases h : 1 / 4 ≤ |x|
  · exact Or.inr (by linarith [hx h])
  · exact Or.inl (by linarith [lt_of_not_ge h])

theorem productBandLargerCutoffComplex_vanishes (x : ℝ) (hx : ¬ (1 / 8 ≤ |x| ∧ |x| ≤ 8)) :
    productBandLargerCutoffComplex x = 0 := by
  rw [productBandLargerCutoffComplex, productBandLargerCutoff, annularBandCutoff_eq_zero
    (by norm_num) (by norm_num) ?_, Complex.ofReal_zero]
  push Not at hx
  by_cases h : 1 / 8 ≤ |x|
  · exact Or.inr (by linarith [hx h])
  · exact Or.inl (by linarith [lt_of_not_ge h])

theorem integral_bandAtomPairingWithCutoff {k : ℕ} (P : ℝ) (n j : Fin k → ℤ)
    {f g : BandEuclidean k → ℂ} (hf : Integrable f) (hg : Integrable g)
    (hfm : Measurable f) (hgm : Measurable g) :
    (∫ x, euclideanBandAtom P n j (fun _ => productBandCutoffComplex) f x *
      conj (euclideanBandAtom P 0 j (fun _ => productBandLargerCutoffComplex) g x)) =
      ∫ ξ, productBandAtomSymbol P n j productBandCutoff ξ * (𝓕 f ξ * conj (𝓕 g ξ)) := by
  rw [integral_euclideanBandAtom_pair P n 0 j _ _
    (fun _ => productBandCutoffComplex_support) (fun _ => productBandLargerCutoffComplex_support)
    (fun _ => productBandCutoffComplex_smooth) (fun _ => productBandLargerCutoffComplex_smooth)
    hf hg hfm hgm]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun ξ => by
    simp only [productBandAtomSymbol, Pi.zero_apply, Int.cast_zero, mul_zero, zero_mul,
      zero_div, Complex.ofReal_zero, Complex.exp_zero, mul_one, map_mul, map_prod,
      productBandCutoffComplex, productBandLargerCutoffComplex, Complex.conj_ofReal]
    rw [mul_mul_mul_comm, ← prod_mul_distrib]
    have he (i : Fin k) : ((productBandCutoff ((2 : ℝ) ^ (-j i) * ξ i) : ℝ) : ℂ) *
        Complex.exp (((2 * Real.pi * (n i : ℝ) * ((2 : ℝ) ^ (-j i) * ξ i) / P : ℝ) : ℂ) * Complex.I) *
        (productBandLargerCutoff ((2 : ℝ) ^ (-j i) * ξ i) : ℂ) =
        (productBandCutoff ((2 : ℝ) ^ (-j i) * ξ i) : ℂ) *
        Complex.exp (((2 * Real.pi * (n i : ℝ) * ((2 : ℝ) ^ (-j i) * ξ i) / P : ℝ) : ℂ) * Complex.I) := by
      rw [mul_right_comm, mul_comm (↑(productBandCutoff _) : ℂ), ← Complex.ofReal_mul,
        productBandLargerCutoff_mul_cutoff]
    simp_rw [he]

end ShowcaseProofs.D
