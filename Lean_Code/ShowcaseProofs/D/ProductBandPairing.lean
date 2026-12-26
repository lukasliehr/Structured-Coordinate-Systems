module

public import Lean_Code.ShowcaseProofs.D.ProductBandWeights
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

/-! Cauchy--Schwarz across rectangles, followed by Hölder in space. -/

noncomputable section
open MeasureTheory Finset
open scoped ENNReal ComplexConjugate

namespace ShowcaseProofs.D

def finiteBandSquare {X J : Type*} [Fintype J] (u : J → X → ℂ) (x : X) : ℝ :=
  Real.sqrt (∑ j, ‖u j x‖ ^ 2)

theorem finiteBandSquare_nonneg {X J : Type*} [Fintype J] (u : J → X → ℂ) (x : X) :
    0 ≤ finiteBandSquare u x := Real.sqrt_nonneg _

theorem finiteBandPairing_pointwise {X J : Type*} [Fintype J] (u v : J → X → ℂ)
    (c : J → ℂ) {B : ℝ} (hB : 0 ≤ B) (hc : ∀ j, ‖c j‖ ≤ B) (x : X) :
    ‖∑ j, c j * (u j x * conj (v j x))‖ ≤ B * (finiteBandSquare u x * finiteBandSquare v x) := by
  refine (norm_sum_le _ _).trans ?_
  have hCS : (∑ j, ‖u j x‖ * ‖v j x‖) ≤ finiteBandSquare u x * finiteBandSquare v x := by
    apply (sq_le_sq₀ (sum_nonneg fun _ _ => by positivity)
      (mul_nonneg (finiteBandSquare_nonneg u x) (finiteBandSquare_nonneg v x))).mp
    rw [mul_pow, finiteBandSquare, finiteBandSquare, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),
      Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
    exact sum_mul_sq_le_sq_mul_sq univ (fun j => ‖u j x‖) (fun j => ‖v j x‖)
  calc
    _ ≤ ∑ j, B * (‖u j x‖ * ‖v j x‖) := by
      apply sum_le_sum
      intro j _
      rw [norm_mul, norm_mul, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_right (hc j) (by positivity)
    _ = B * ∑ j, ‖u j x‖ * ‖v j x‖ := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hCS hB

theorem finiteBandPairing_le {X J : Type*} [MeasurableSpace X] [Fintype J]
    (μ : Measure X) (u v : J → X → ℂ) (c : J → ℂ)
    (huv : ∀ j, Integrable (fun x => u j x * conj (v j x)) μ)
    {B p q : ℝ} (hB : 0 ≤ B) (hc : ∀ j, ‖c j‖ ≤ B) (hpq : p.HolderConjugate q)
    (hu : MemLp (finiteBandSquare u) (ENNReal.ofReal p) μ)
    (hv : MemLp (finiteBandSquare v) (ENNReal.ofReal q) μ) :
    ‖∑ j, c j * ∫ x, u j x * conj (v j x) ∂μ‖ ≤
      B * (lpNorm (finiteBandSquare u) (ENNReal.ofReal p) μ *
        lpNorm (finiteBandSquare v) (ENNReal.ofReal q) μ) := by
  let U := finiteBandSquare u
  let V := finiteBandSquare v
  let W (x : X) := ∑ j, c j * (u j x * conj (v j x))
  have hW : Integrable W μ := integrable_finsetSum _ fun j _ => (huv j).const_mul _
  have : ENNReal.HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal q) 1 :=
    ⟨by simpa only [inv_one] using hpq.inv_add_inv_ennreal⟩
  have huv' : Integrable (fun x => U x * V x) μ := hu.integrable_mul hv
  have hHolder : (∫ x, U x * V x ∂μ) ≤
      lpNorm U (ENNReal.ofReal p) μ * lpNorm V (ENNReal.ofReal q) μ := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_ne_zero_iff.mpr hpq.pos)
      ENNReal.ofReal_ne_top hu.aestronglyMeasurable, lpNorm_eq_integral_norm_rpow_toReal
      (ENNReal.ofReal_ne_zero_iff.mpr hpq.symm.pos) ENNReal.ofReal_ne_top hv.aestronglyMeasurable,
      ENNReal.toReal_ofReal hpq.pos.le, ENNReal.toReal_ofReal hpq.symm.pos.le]
    simpa only [Real.norm_of_nonneg (finiteBandSquare_nonneg u _),
      Real.norm_of_nonneg (finiteBandSquare_nonneg v _), one_div] using
      integral_mul_norm_le_Lp_mul_Lq hpq hu hv
  have hsum : (∫ x, W x ∂μ) = ∑ j, c j * ∫ x, u j x * conj (v j x) ∂μ := by
    rw [integral_finsetSum univ fun j _ => (huv j).const_mul _]
    simp only [integral_const_mul]
  rw [← hsum]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono hW.norm
    (huv'.const_mul B) (finiteBandPairing_pointwise u v c hB hc)).trans ?_)
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hHolder hB

end ShowcaseProofs.D
