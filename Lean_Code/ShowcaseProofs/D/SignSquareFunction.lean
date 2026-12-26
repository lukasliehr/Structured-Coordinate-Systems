module

public import Lean_Code.ShowcaseProofs.D.ProductSigns
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

@[expose] public section

/-! The randomization step of the rectangular square-function estimate in `Showcase-D.tex`. -/

open MeasureTheory
open scoped BigOperators ENNReal

namespace ShowcaseProofs.D

private theorem eLpNorm_ofReal_rpow_eq_lintegral {X E : Type*}
    [MeasurableSpace X] [NormedAddCommGroup E] (μ : Measure X)
    (f : X → E) {t : ℝ} (ht : 0 < t) (hf : AEStronglyMeasurable f μ) :
    eLpNorm f (ENNReal.ofReal t) μ ^ t = ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ t) ∂μ := by
  have ht₀ : ENNReal.ofReal t ≠ 0 := (ENNReal.ofReal_pos.mpr ht).ne'
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal ht₀ ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal ht.le, one_div, ENNReal.rpow_inv_rpow ht.ne']
  simp only [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) ht.le]

variable {X : Type*} [MeasurableSpace X] {k : ℕ} {L : Fin k → Type*}
variable [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)]

/-- A uniform bound for the product-signed sums bounds the quadratic square
function at every positive finite exponent, with the product-sign moment constant. -/
theorem eLpNorm_rectangular_squareFunction_le (μ : Measure X)
    (F : (∀ i, L i) → X → ℂ) (hF : ∀ j, Measurable (F j)) {t : ℝ} (ht : 0 < t)
    (B : ℝ≥0∞)
    (hB : ∀ ω : (∀ i, L i → Bool),
      eLpNorm (fun x => rectangularSignedSum (fun j => F j x) ω) (ENNReal.ofReal t) μ ≤ B) :
    eLpNorm (fun x => Real.sqrt (∑ j, ‖F j x‖ ^ 2)) (ENNReal.ofReal t) μ ≤
      (ENNReal.ofReal (4 * (3 : ℝ) ^ k * (2 : ℝ) ^ (t / 2))) ^ (1 / t) * B := by
  let Ω := ∀ i, L i → Bool
  let K : ℝ := 4 * (3 : ℝ) ^ k * (2 : ℝ) ^ (t / 2)
  let d : ℝ≥0∞ := Fintype.card Ω
  let S (x : X) : ℝ := Real.sqrt (∑ j, ‖F j x‖ ^ 2)
  let Z (ω : Ω) (x : X) := rectangularSignedSum (fun j => F j x) ω
  let H (ω : Ω) (x : X) := ENNReal.ofReal (‖Z ω x‖ ^ t)
  have hd : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos
  have hd₀ : d ≠ 0 := by
    dsimp [d]
    exact_mod_cast hd.ne'
  have hdtop : d ≠ ⊤ := ENNReal.natCast_ne_top _
  have hK : 0 ≤ K := by
    dsimp [K]
    positivity
  have hS : Measurable S := by
    unfold S
    exact (Finset.measurable_sum _ (fun j _ => (hF j).norm.pow_const (2:ℕ))).sqrt
  have hZ (ω : Ω) : Measurable (Z ω) := by
    unfold Z rectangularSignedSum
    exact Finset.measurable_sum _ (fun j _ => (hF j).mul measurable_const)
  have hH (ω : Ω) : Measurable (H ω) := by
    exact ENNReal.measurable_ofReal.comp ((hZ ω).norm.pow_const t)
  have hnorm (ω : Ω) : (∫⁻ x, H ω x ∂μ) ≤ B ^ t := by
    rw [← eLpNorm_ofReal_rpow_eq_lintegral μ (Z ω) ht (hZ ω).aestronglyMeasurable]
    exact ENNReal.rpow_le_rpow (hB ω) ht.le
  have hpoint (x : X) : ENNReal.ofReal (‖S x‖ ^ t) ≤
      (ENNReal.ofReal K * d⁻¹) * ∑ ω : Ω, H ω x := by
    have hsum : 0 ≤ ∑ j, ‖F j x‖ ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hreal := rectangular_product_sign_lower_moment (fun j => F j x) ht
    change (∑ j, ‖F j x‖ ^ 2) ^ (t / 2) ≤ K * (𝔼 ω : Ω, ‖Z ω x‖ ^ t) at hreal
    have hS : ‖S x‖ ^ t = (∑ j, ‖F j x‖ ^ 2) ^ (t / 2) := by
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hsum]
      congr 1
      ring
    rw [hS]
    have hcast := ENNReal.ofReal_le_ofReal hreal
    rw [Fintype.expect_eq_sum_div_card, ENNReal.ofReal_mul hK, ENNReal.ofReal_div_of_pos hd,
      ENNReal.ofReal_natCast,
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _),
      ENNReal.div_eq_inv_mul, ← mul_assoc] at hcast
    exact hcast
  change eLpNorm S (ENNReal.ofReal t) μ ≤ (ENNReal.ofReal K) ^ (1 / t) * B
  rw [← ENNReal.rpow_le_rpow_iff ht, ENNReal.mul_rpow_of_nonneg _ _ ht.le,
    one_div, ENNReal.rpow_inv_rpow ht.ne', eLpNorm_ofReal_rpow_eq_lintegral μ S ht hS.aestronglyMeasurable]
  calc
    _ ≤ ∫⁻ x, (ENNReal.ofReal K * d⁻¹) * ∑ ω : Ω, H ω x ∂μ := lintegral_mono hpoint
    _ = (ENNReal.ofReal K * d⁻¹) * ∑ ω : Ω, ∫⁻ x, H ω x ∂μ := by
      rw [lintegral_const_mul _ (Finset.measurable_sum _ (fun ω _ => hH ω)),
        lintegral_finsetSum _ (fun ω _ => hH ω)]
    _ ≤ (ENNReal.ofReal K * d⁻¹) * ∑ _ : Ω, B ^ t := by
      gcongr with ω
      exact hnorm ω
    _ = ENNReal.ofReal K * B ^ t := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change (ENNReal.ofReal K * d⁻¹) * (d * B ^ t) = _
      rw [← mul_assoc, ENNReal.inv_mul_cancel_right hd₀ hdtop]

end ShowcaseProofs.D
