module

public import Lean_Code.ShowcaseProofs.D.MaskMidpoints

@[expose] public section

/-! Quantitative reproduction of the central coefficient by the midpoint
cosine vector (Showcase-D, lem:acxi(c)). -/

noncomputable section

open Finset AddMonoidAlgebra
open scoped ENNReal

namespace ShowcaseProofs.D

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The unnormalized negative midpoint cosine, with the origin omitted. -/
def midpointReproduction (m s : ℕ) : AddMonoidAlgebra ℝ ℤ :=
  1 - midpointCosineMask m s

private theorem convolutionNorm_le_of_power_le (hp : 0 < p.toReal)
    (a : AddMonoidAlgebra ℝ ℤ) {L A : ℝ} (hL : 0 ≤ L) (hA : 0 ≤ A)
    (h : convolutionNormPower p.toReal a ≤ L * A ^ p.toReal) :
    ‖convolutionToLp hp a‖ ≤ L ^ (1 / p.toReal) * A := by
  apply (Real.rpow_le_rpow_iff (norm_nonneg _) (by positivity) hp).mp
  rw [convolutionNormPower_eq hp, Real.mul_rpow (Real.rpow_nonneg hL _) hA,
    ← Real.rpow_mul hL, one_div_mul_cancel hp.ne', Real.rpow_one]
  exact h

theorem norm_cosineSampleError_le {q : ℝ} (hpq : p.toReal.HolderConjugate q)
    {m s : ℕ} (hm : 0 < m) (hs : 0 < s) :
    ‖convolutionToLp hpq.pos (cosineSampleError m s)‖ ≤
      ((3 : ℝ) ^ (1 / p.toReal) * (((2 * s : ℕ) : ℝ) * (Real.pi / 2) ^ 2 / 2)) *
        (m : ℝ) ^ (-(1 / q)) := by
  let f := cosineSampleError m s
  let D := ((2 * s : ℕ) : ℝ) * (Real.pi / 2) ^ 2
  let A := D / (2 * (m : ℝ))
  have hD : 0 ≤ D := by positivity
  have hMr : 0 < (m : ℝ) := by exact_mod_cast hm
  have hA : 0 ≤ A := by positivity
  have hsupport : f.coeff.support ⊆ Icc (-(m : ℤ)) (m : ℤ) :=
    onIntegerInterval_support m _
  have hcard : f.coeff.support.card ≤ 3 * m := by
    refine (card_le_card hsupport).trans ?_
    rw [Int.card_Icc]
    omega
  have hpow : convolutionNormPower p.toReal f ≤ (3 * (m : ℝ)) * A ^ p.toReal := calc
    _ ≤ ∑ _ ∈ f.coeff.support, A ^ p.toReal :=
      sum_le_sum fun k _ => Real.rpow_le_rpow (abs_nonneg _) (abs_cosineSampleError_coeff_le hm hs k) hpq.pos.le
    _ = (f.coeff.support.card : ℝ) * A ^ p.toReal := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Real.rpow_nonneg hA _)
  refine (convolutionNorm_le_of_power_le hpq.pos f (by positivity) hA hpow).trans_eq ?_
  have hExp : 1 / p.toReal - 1 = -(1 / q) := by
    have hsum : 1 / p.toReal + 1 / q = 1 := by simpa only [one_div] using hpq.inv_add_inv_eq_one
    linarith
  change (3 * (m : ℝ)) ^ (1 / p.toReal) * (D / (2 * (m : ℝ))) =
    (3 : ℝ) ^ (1 / p.toReal) * (D / 2) * (m : ℝ) ^ (-(1 / q))
  rw [Real.mul_rpow (by norm_num) hMr.le, ← hExp, Real.rpow_sub hMr, Real.rpow_one]
  ring

/-- The convolution error of the unnormalized vector has the two terms
in the manuscript's estimate. -/
theorem midpointReproduction_error {q : ℝ} (hpq : p.toReal.HolderConjugate q)
    {s : ℕ} (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ {M m : ℕ}, 0 < M → 0 < m → s * M ≤ m →
      ∃ e : AddMonoidAlgebra ℝ ℤ,
        convolutionMask M s * midpointReproduction m s = convolutionMask M s + e ∧
        ‖convolutionToLp hpq.pos e‖ ≤
          C * ((m : ℝ) ^ (1 / p.toReal) * ((M : ℝ) / m) ^ s + (m : ℝ) ^ (-(1 / q))) := by
  obtain ⟨D₁, hD₁, hderiv⟩ := bounded_iteratedDeriv_truncatedCosinePower hs
  let L := (4 : ℝ) ^ (1 / p.toReal) * D₁
  let K := (2 : ℝ) ^ s * ((3 : ℝ) ^ (1 / p.toReal) *
    (((2 * s : ℕ) : ℝ) * (Real.pi / 2) ^ 2 / 2))
  have hL : 0 ≤ L := by positivity
  have hK : 0 ≤ K := by positivity
  let C := max L K + 1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro M m hM hm hsm
  let a := convolutionMask M s
  let f := flatCosineMask m s
  let e₁ := cosineSampleError m s
  let F := convolutionToLp hpq.pos
  have hF : ‖F (a * f)‖ ≤ L * ((m : ℝ) ^ (1 / p.toReal) * ((M : ℝ) / m) ^ s) := by
    have hpow := convolutionNormPower_convolutionMask_sample_le hM hm s hsm hpq.pos
      _ (contDiff_truncatedCosinePower hs) hD₁ hderiv f (flatCosineMask_coeff hm s)
      (onIntegerInterval_support m _)
    refine (convolutionNorm_le_of_power_le hpq.pos (a * f) (by positivity)
      (by positivity) hpow).trans_eq ?_
    rw [Real.mul_rpow (by norm_num) (by positivity : 0 ≤ (m : ℝ))]
    dsimp only [L]
    ring
  have hE : ‖F (a * e₁)‖ ≤ K * (m : ℝ) ^ (-(1 / q)) := by
    calc
      _ ≤ convolutionL1 a * ‖F e₁‖ := norm_convolutionToLp_mul_le hpq.pos a e₁
      _ ≤ (2 : ℝ) ^ s * _ :=
        mul_le_mul (convolutionMask_L1_le hM s) (norm_cosineSampleError_le hpq hm hs)
          (norm_nonneg _) (by positivity)
      _ = _ := by dsimp [K]; ring
  have hL' : L ≤ C := le_trans (le_max_left _ _) (le_add_of_nonneg_right zero_le_one)
  have hK' : K ≤ C := le_trans (le_max_right _ _) (le_add_of_nonneg_right zero_le_one)
  refine ⟨-(a * f) + a * e₁, ?_, ?_⟩
  · change a * (1 - midpointCosineMask m s) = a + (-(a * f) + a * e₁)
    rw [mul_sub, mul_one, show e₁ = f - midpointCosineMask m s from cosineSampleError_eq m s, mul_sub]
    abel
  · change ‖F (-(a * f) + a * e₁)‖ ≤ _
    rw [map_add, map_neg]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg, mul_add]
    exact add_le_add (hF.trans (mul_le_mul_of_nonneg_right hL' (by positivity)))
      (hE.trans (mul_le_mul_of_nonneg_right hK' (by positivity)))

end ShowcaseProofs.D
