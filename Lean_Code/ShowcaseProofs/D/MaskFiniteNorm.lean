module

public import Lean_Code.ShowcaseProofs.D.ConvolutionMaskNorm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.MeanInequalities

@[expose] public section

/-! Interpolating the finite mask bounds between the counting-measure
one norm and the coefficient supremum (Showcase-D, lem:acxi(a)). -/

noncomputable section

open Finset

namespace ShowcaseProofs.D

/-- The sum of powers of the absolute convolution coefficients. -/
def convolutionNormPower (r : ℝ) (a : AddMonoidAlgebra ℝ ℤ) : ℝ :=
  a.coeff.sum (fun _ c => |c| ^ r)

theorem convolutionNormPower_nonneg (r : ℝ) (a : AddMonoidAlgebra ℝ ℤ) :
    0 ≤ convolutionNormPower r a :=
  sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _

theorem convolutionNormPower_le_of_coeff_bound {r : ℝ} (hr : 1 ≤ r)
    (a : AddMonoidAlgebra ℝ ℤ) {C M : ℝ} (hC : 0 ≤ C) (hM : 0 < M)
    (hn : convolutionL1 a ≤ C) (ha : ∀ j, |a.coeff j| ≤ C / M) :
    convolutionNormPower r a ≤ C ^ r * M ^ (1 - r) := by
  have h₁ : 0 ≤ r - 1 := sub_nonneg.mpr hr
  have h₂ : 0 ≤ C / M := div_nonneg hC hM.le
  calc
    _ ≤ ∑ j ∈ a.coeff.support, (C / M) ^ (r - 1) * |a.coeff j| := by
      apply sum_le_sum
      intro j _
      change |a.coeff j| ^ r ≤ (C / M) ^ (r - 1) * |a.coeff j|
      have he := Real.rpow_add_of_nonneg (abs_nonneg (a.coeff j)) h₁ zero_le_one
      rw [sub_add_cancel, Real.rpow_one] at he
      rw [he]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) (ha j) h₁) (abs_nonneg _)
    _ = (C / M) ^ (r - 1) * convolutionL1 a := by
      rw [← mul_sum]
      rfl
    _ ≤ (C / M) ^ (r - 1) * C := mul_le_mul_of_nonneg_left hn (Real.rpow_nonneg h₂ _)
    _ = _ := by
      have he := Real.rpow_add_of_nonneg hC h₁ zero_le_one
      rw [sub_add_cancel, Real.rpow_one] at he
      rw [Real.div_rpow hC hM.le, div_mul_eq_mul_div, ← he,
        div_eq_mul_inv, ← Real.rpow_neg hM.le]
      rw [show -(r - 1) = 1 - r by ring]

theorem convolutionNormPower_holder_root_le {p q : ℝ} (hpq : p.HolderConjugate q)
    (a : AddMonoidAlgebra ℝ ℤ) {C M : ℝ} (hC : 0 ≤ C) (hM : 0 < M)
    (hn : convolutionL1 a ≤ C) (ha : ∀ j, |a.coeff j| ≤ C / M) :
    (convolutionNormPower q a) ^ (1 / q) ≤ C * M ^ (-(1 / p)) := by
  have h := Real.rpow_le_rpow (convolutionNormPower_nonneg q a)
    (convolutionNormPower_le_of_coeff_bound hpq.symm.lt.le a hC hM hn ha)
    (one_div_nonneg.mpr hpq.symm.pos.le)
  refine h.trans_eq ?_
  rw [Real.mul_rpow (Real.rpow_nonneg hC _) (Real.rpow_nonneg hM.le _),
    ← Real.rpow_mul hC, ← Real.rpow_mul hM.le,
    mul_one_div_cancel hpq.symm.pos.ne', Real.rpow_one]
  congr 1
  rw [sub_mul, one_mul, mul_one_div_cancel hpq.symm.pos.ne']
  have hsum : 1 / p + 1 / q = 1 := by simpa only [one_div] using hpq.inv_add_inv_eq_one
  rw [show 1 / q - 1 = -(1 / p) by linarith]

theorem residualMask_normPower_le {r : ℝ} (hr : 1 ≤ r) {M : ℕ} (hM : 0 < M) (s : ℕ) :
    convolutionNormPower r (residualMask M s) ≤ (2 : ℝ) ^ (s * r) * (M : ℝ) ^ (1 - r) := by
  have he := convolutionNormPower_le_of_coeff_bound hr (residualMask M s)
    (C := (2 : ℝ) ^ s) (M := (M : ℝ)) (by positivity) (by exact_mod_cast hM)
    (residualMask_L1_le hM s) (residualMask_abs_coeff_le hM s)
  simpa only [← Real.rpow_natCast_mul (by positivity : (0 : ℝ) ≤ 2)] using he

theorem residualMask_holder_root_le {p q : ℝ} (hpq : p.HolderConjugate q)
    {M : ℕ} (hM : 0 < M) (s : ℕ) :
    (convolutionNormPower q (residualMask M s)) ^ (1 / q) ≤ (2 : ℝ) ^ s * (M : ℝ) ^ (-(1 / p)) :=
  convolutionNormPower_holder_root_le hpq _ (by positivity) (by exact_mod_cast hM)
    (residualMask_L1_le hM s) (residualMask_abs_coeff_le hM s)

end ShowcaseProofs.D
