module

public import Lean_Code.ShowcaseProofs.D.BandLp

@[expose] public section

/-! The adjoint of the finite-band convolution has the conjugate symbol. -/

noncomputable section
open MeasureTheory Filter Finset
open scoped FourierTransform ComplexConjugate

namespace ShowcaseProofs.D

theorem bandConvolve_adjoint (K f g : ℝ → ℂ) (hK : Continuous K) {M : ℝ}
    (hM : ∀ x, ‖K x‖ ≤ M) (hf : Integrable f) (hg : Integrable g) :
    (∫ x, conj (g x) * bandConvolve K f x) =
      ∫ y, conj (bandConvolve (fun x => conj (K (-x))) g y) * f y := by
  let I : ℝ × ℝ → ℂ := fun z => conj (g z.1) * K (z.1 - z.2) * f z.2
  have hI : Integrable I (volume.prod volume) := by
    refine ((hg.norm.const_mul M).mul_prod hf.norm).mono' ?_ (Eventually.of_forall fun z => ?_)
    · exact ((Complex.continuous_conj.comp_aestronglyMeasurable
        hg.aestronglyMeasurable).comp_fst.mul
        ((hK.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable)).mul
        hf.aestronglyMeasurable.comp_snd
    · dsimp [I]
      rw [norm_mul, norm_mul, Complex.norm_conj]
      rw [mul_comm M ‖g z.1‖]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)) (norm_nonneg _)
  calc
    _ = ∫ x, ∫ y, I (x, y) := by
      congr with x
      simp only [bandConvolve, I, ← integral_const_mul, mul_assoc]
    _ = ∫ y, ∫ x, I (x, y) := integral_integral_swap hI
    _ = _ := by
      congr with y
      simp only [bandConvolve, ← integral_conj, ← integral_mul_const, I, map_mul,
        neg_sub, starRingEnd_self_apply]
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by ring

theorem bandFourierInv_conj (h : ℝ → ℂ) (x : ℝ) :
    𝓕⁻ (fun u => conj (h u)) x = conj (𝓕⁻ h (-x)) := by
  rw [Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq_fourier_neg, neg_neg]
  simp only [Real.fourier_real_eq_integral_exp_smul, ← integral_conj, smul_eq_mul, map_mul, ← Complex.exp_conj]
  congr with u
  simp [Complex.conj_ofReal, Complex.conj_I, map_ofNat]

theorem bandMultiplierKernel_adjoint (P : ℝ) (n : ℤ) (J : Finset ℤ) (ε : ℤ → ℝ)
    (φ : ℝ → ℂ) (x : ℝ) :
    conj (bandMultiplierKernel P n J ε φ (-x)) =
      bandMultiplierKernel P (-n) J ε (fun u => conj (φ u)) x := by
  have hm : bandModulation (2 * Real.pi * ((-n : ℤ) : ℝ) / P) (fun u => conj (φ u)) =
      fun u => conj (bandModulation (2 * Real.pi * (n : ℝ) / P) φ u) := by
    funext u
    simp only [bandModulation, map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I,
      Int.cast_neg, mul_neg, neg_div, Complex.ofReal_neg, neg_mul]
  simp only [bandMultiplierKernel, signedBandKernel, map_sum, map_mul, Complex.conj_ofReal, hm,
    bandFourierInv_conj, mul_neg]

end ShowcaseProofs.D
