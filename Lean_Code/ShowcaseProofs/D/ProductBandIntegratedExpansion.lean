module

public import Lean_Code.ShowcaseProofs.D.ProductBandExpansion
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-! Integrate the absolutely convergent localized Fourier series against
the product of the Fourier test functions. -/

noncomputable section
open MeasureTheory Finset
open scoped SchwartzMap

namespace ShowcaseProofs.D

theorem norm_productBandAtomSymbol_le_one {k : ℕ} (P : ℝ) (n j : Fin k → ℤ)
    (ξ : BandEuclidean k) :
    ‖productBandAtomSymbol P n j productBandCutoff ξ‖ ≤ 1 := by
  unfold productBandAtomSymbol
  rw [norm_prod, ← prod_const_one (s := (univ : Finset (Fin k)))]
  apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro i _
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs, productBandCutoff,
    abs_of_nonneg (annularBandCutoff_bounds _ _ _).1]
  exact (annularBandCutoff_bounds _ _ _).2

theorem measurable_productBandAtomSymbol {k : ℕ} (P : ℝ) (n j : Fin k → ℤ)
    (φ : ℝ → ℝ) (hφ : Measurable φ) : Measurable (productBandAtomSymbol P n j φ) := by
  apply Finset.measurable_prod
  intro i _
  have hξ : Measurable (fun x : BandEuclidean k => x i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable
  have hscaled : Measurable (fun x : BandEuclidean k => (2 : ℝ) ^ (-j i) * x i) :=
    measurable_const.mul hξ
  have hphase : Measurable (fun x : BandEuclidean k =>
        2 * Real.pi * (n i : ℝ) * ((2 : ℝ) ^ (-j i) * x i) / P) :=
    (measurable_const.mul hscaled).div_const P
  exact (Complex.continuous_ofReal.measurable.comp (hφ.comp hscaled)).mul
    (Complex.continuous_exp.measurable.comp
      ((Complex.continuous_ofReal.measurable.comp hphase).mul_const _))

theorem hasSum_integral_localizedBandExpansion {k : ℕ} {P : ℝ} (hP : 8 < P)
    (m : 𝓢(BandEuclidean k, ℂ)) {B : ℝ} (hB : 0 ≤ B) (hm : bandMixedDerivativeBound m B)
    (j : Fin k → ℤ) {v : BandEuclidean k → ℂ} (hv : Integrable v) :
    HasSum (fun n : Fin k → ℤ => localizedBandFourierCoeff m j P n *
      ∫ x, productBandAtomSymbol P n j productBandCutoff x * v x)
      (∫ x, ((m x) * ∏ i, (dyadicAnnular ((2 : ℝ) ^ (-j i) * x i) : ℂ)) * v x) := by
  let c := localizedBandFourierCoeff m j P
  let A (n : Fin k → ℤ) := productBandAtomSymbol P n j productBandCutoff
  let w (n : Fin k → ℤ) (x : BandEuclidean k) := c n * (A n x * v x)
  have hφ : Measurable productBandCutoff := (contDiff_annularBandCutoff _ _).continuous.measurable
  have hA (n : Fin k → ℤ) : Integrable (fun x => A n x * v x) :=
    hv.bdd_mul (measurable_productBandAtomSymbol P n j _ hφ).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => norm_productBandAtomSymbol_le_one P n j x)
  have hw (n : Fin k → ℤ) : Integrable (w n) := (hA n).const_mul _
  obtain ⟨C, hC, hcoeff⟩ := localizedBandFourierCoeff_bound (by linarith : 0 < P) k
  have hmaj (n : Fin k → ℤ) :
      (∫ x, ‖w n x‖) ≤ (C * B * ∏ i, bandDecayWeight 8 (n i)) * ∫ x, ‖v x‖ := by
    rw [← integral_const_mul]
    refine integral_mono (hw n).norm (hv.norm.const_mul _) fun x => ?_
    dsimp only [w]
    rw [norm_mul, norm_mul]
    exact mul_le_mul (hcoeff m hB hm j n) (mul_le_of_le_one_left (norm_nonneg _)
      (norm_productBandAtomSymbol_le_one P n j x)) (by positivity) (mul_nonneg (mul_nonneg hC hB) (prod_nonneg fun _ _ => bandDecayWeight_nonneg _ _))
  have hsum : Summable (fun n => ∫ x, ‖w n x‖) :=
    (((summable_productBandDecayWeight k (by decide : 1 < 8)).mul_left (C * B)).mul_right
      (∫ x, ‖v x‖)).of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) hmaj
  have hpoint (x : BandEuclidean k) : (∑' n, w n x) =
      ((m x) * ∏ i, (dyadicAnnular ((2 : ℝ) ^ (-j i) * x i) : ℂ)) * v x := by
    simpa only [w, c, A, mul_assoc] using
      ((hasSum_localizedBandExpansion hP m hB hm j x).mul_right (v x)).tsum_eq
  have hj : Summable (fun n => ∫ x, w n x) := Summable.of_norm
    (hsum.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_integral_le_integral_norm _))
  have heq : (∫ x, ((m x) * ∏ i, (dyadicAnnular ((2 : ℝ) ^ (-j i) * x i) : ℂ)) * v x) =
      ∑' n, ∫ x, w n x := by
    simp_rw [← hpoint]
    exact (integral_tsum_of_summable_integral_norm hw hsum).symm
  rw [heq]
  have hf : (fun n : Fin k → ℤ => localizedBandFourierCoeff m j P n *
      ∫ x, productBandAtomSymbol P n j productBandCutoff x * v x) = fun n => ∫ x, w n x := by
    funext n
    simp only [w, c, A, integral_const_mul]
  rw [hf]
  exact hj.hasSum

end ShowcaseProofs.D
