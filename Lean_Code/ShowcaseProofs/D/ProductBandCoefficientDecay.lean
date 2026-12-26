module

public import Lean_Code.ShowcaseProofs.D.ProductBandIntegrationByParts
public import Lean_Code.ShowcaseProofs.D.ProductBandWeights

@[expose] public section

/-! Eighth-order integration by parts gives the product coefficient decay. -/

noncomputable section
open MeasureTheory Finset
open scoped FourierTransform SchwartzMap

namespace ShowcaseProofs.D

theorem norm_bandFourierCoeff_le {k : ℕ} (g : 𝓢(BandEuclidean k, ℂ)) {A : ℝ}
    (hA : ∀ r : Fin k → ℕ, (∀ i, r i ≤ 8) →
      (∫ x, ‖bandLineDerivatives (bandDerivativeList r) g x‖) ≤ A)
    {P : ℝ} (hP : 0 < P) (n : Fin k → ℤ) :
    ‖(𝓕 g) (WithLp.toLp 2 (fun i => (n i : ℝ) / P))‖ ≤
      ((max 1 (P / Real.pi)) ^ (8 * k) * A) * ∏ i, bandDecayWeight 8 (n i) := by
  classical
  let ξ : BandEuclidean k := WithLp.toLp 2 (fun i => (n i : ℝ) / P)
  let r (i : Fin k) : ℕ := if n i = 0 then 0 else 8
  have hr (i : Fin k) : r i ≤ 8 := by dsimp [r]; split <;> omega
  have h := (bandFourier_weighted_le_integral r g ξ).trans (hA r hr)
  let D := max 1 (P / Real.pi)
  have hD : 1 ≤ D := le_max_left _ _
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  let Y (i : Fin k) := (1 + |(n i : ℝ)|) ^ (8 : ℕ)
  let Z (i : Fin k) := (2 * Real.pi * |ξ i|) ^ r i
  have hY (i : Fin k) : 0 < Y i := by dsimp [Y]; positivity
  have hZ (i : Fin k) : 0 ≤ Z i := by dsimp [Z]; positivity
  have hcmp (i : Fin k) : Y i ≤ D ^ (8 : ℕ) * Z i := by
    by_cases hi : n i = 0
    · simpa only [Y, Z, r, hi, ite_eq_left, Int.cast_zero, abs_zero, add_zero, one_pow, pow_zero, mul_one] using
        (one_le_pow₀ hD : 1 ≤ D ^ (8 : ℕ))
    · have hni : 1 ≤ |(n i : ℝ)| := by
        have hpos : 0 < |n i| := abs_pos.mpr hi
        exact_mod_cast (show (1 : ℤ) ≤ |n i| by omega)
      have he : 2 * |(n i : ℝ)| = (P / Real.pi) * (2 * Real.pi * |ξ i|) := by
        change _ = (P / Real.pi) * (2 * Real.pi * |(n i : ℝ) / P|)
        rw [abs_div, abs_of_pos hP]
        field_simp
      have hbase : 1 + |(n i : ℝ)| ≤ D * (2 * Real.pi * |ξ i|) :=
        (by linarith : 1 + |(n i : ℝ)| ≤ 2 * |(n i : ℝ)|).trans
          (he ▸ mul_le_mul_of_nonneg_right (le_max_right 1 (P / Real.pi)) (by positivity))
      dsimp only [Y, Z, r]
      rw [ite_eq_right hi, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hbase _
  have hprod : (∏ i, Y i) ≤ D ^ (8 * k) * ∏ i, Z i := by
    calc
      _ ≤ ∏ i, D ^ (8 : ℕ) * Z i := prod_le_prod₀ (fun i _ => (hY i).le) (fun i _ => hcmp i)
      _ = _ := by simp [prod_mul_distrib, ← pow_mul]
  have hnorm : (∏ i, Y i) * ‖(𝓕 g) ξ‖ ≤ D ^ (8 * k) * A := by
    calc
      _ ≤ (D ^ (8 * k) * ∏ i, Z i) * ‖(𝓕 g) ξ‖ :=
        mul_le_mul_of_nonneg_right hprod (norm_nonneg _)
      _ = D ^ (8 * k) * ((∏ i, Z i) * ‖(𝓕 g) ξ‖) := by rw [mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left h (pow_nonneg hD₀ _)
  have hy : 0 < ∏ i, Y i := prod_pos fun i _ => hY i
  have hh : ‖(𝓕 g) ξ‖ ≤ (D ^ (8 * k) * A) / (∏ i, Y i) :=
    (le_div_iff₀ hy).mpr (by simpa only [mul_comm] using hnorm)
  change ‖(𝓕 g) ξ‖ ≤ (D ^ (8 * k) * A) * ∏ i, (Y i)⁻¹
  simpa only [div_eq_mul_inv, prod_inv_distrib] using hh

end ShowcaseProofs.D
