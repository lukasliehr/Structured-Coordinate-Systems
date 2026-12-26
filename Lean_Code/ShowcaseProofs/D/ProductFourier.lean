module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

/-! Fourier transforms of separated frequency factors in ft:square. -/

noncomputable section
open MeasureTheory Finset
open scoped FourierTransform RealInnerProductSpace

namespace ShowcaseProofs.D

abbrev BandEuclidean (k : ℕ) := EuclideanSpace ℝ (Fin k)

theorem fourier_separatedFactors {k : ℕ} (f : Fin k → ℝ → ℂ) (ξ : BandEuclidean k) :
    𝓕 (fun x : BandEuclidean k => ∏ i, f i (x i)) ξ = ∏ i, 𝓕 (f i) (ξ i) := by
  rw [Real.fourier_eq']
  simp_rw [Real.fourier_real_eq_integral_exp_smul, smul_eq_mul]
  rw [← integral_fintype_prod_volume_eq_prod]
  let e := MeasurableEquiv.toLp 2 (Fin k → ℝ)
  have he : MeasurePreserving e := PiLp.volume_preserving_toLp (Fin k)
  rw [← he.integral_comp' (f := e)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    change Complex.exp ((↑(-2 * Real.pi * ⟪(WithLp.toLp 2 x : BandEuclidean k), ξ⟫) : ℂ) *
      Complex.I) * (∏ i, f i (x i)) =
      ∏ i, Complex.exp ((↑(-2 * Real.pi * x i * ξ i) : ℂ) * Complex.I) * f i (x i)
    rw [prod_mul_distrib, ← Complex.exp_sum]
    have hsum : (↑(-2 * Real.pi * ⟪(WithLp.toLp 2 x : BandEuclidean k), ξ⟫) : ℂ) * Complex.I =
        ∑ i, (↑(-2 * Real.pi * x i * ξ i) : ℂ) * Complex.I := by
      rw [← sum_mul]
      congr 1
      rw [← Complex.ofReal_sum]
      congr 1
      simp only [PiLp.inner_apply, RCLike.inner_apply', conj_trivial, mul_sum]
      apply sum_congr rfl
      intro i _
      ring
    rw [hsum]

theorem fourierInv_separatedFactors {k : ℕ} (f : Fin k → ℝ → ℂ) (ξ : BandEuclidean k) :
    𝓕⁻ (fun x : BandEuclidean k => ∏ i, f i (x i)) ξ = ∏ i, 𝓕⁻ (f i) (ξ i) := by
  rw [Real.fourierInv_eq_fourier_neg, fourier_separatedFactors]
  simp_rw [Real.fourierInv_eq_fourier_neg]
  rfl

end ShowcaseProofs.D
