module

public import Lean_Code.ShowcaseProofs.D.CyclicOperator
public import Lean_Code.ShowcaseProofs.D.ConvolutionCenter
public import Lean_Code.ShowcaseProofs.D.MaskFiniteNorm

@[expose] public section

/-! Young and Hölder estimates for the convolution and its center
(Showcase-D, lem:acxi(c) and lem:P). -/

noncomputable section

open Finset AddMonoidAlgebra
open scoped ENNReal

namespace ShowcaseProofs.D

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Represent a finitely supported convolution kernel in counting-measure ℓp. -/
def convolutionToLp (hp : 0 < p.toReal) : AddMonoidAlgebra ℝ ℤ →ₗ[ℝ] FiniteLp ℤ ℝ p where
  toFun a := ⟨fun k => a.coeff k, (memℓp_gen_iff hp).mpr (summable_of_ne_finset_zero (s := a.coeff.support)
    (fun k hk => by
      rw [Finsupp.notMem_support_iff.mp hk, norm_zero, Real.zero_rpow hp.ne']))⟩
  map_add' a b := lp.ext (by funext k; rfl)
  map_smul' a b := lp.ext (by funext k; rfl)

@[simp] theorem convolutionToLp_apply (hp : 0 < p.toReal) (a : AddMonoidAlgebra ℝ ℤ) (k : ℤ) :
    convolutionToLp hp a k = a.coeff k := rfl

theorem convolutionNormPower_eq (hp : 0 < p.toReal) (a : AddMonoidAlgebra ℝ ℤ) :
    ‖convolutionToLp hp a‖ ^ p.toReal = convolutionNormPower p.toReal a := by
  rw [lp.norm_rpow_eq_tsum hp]
  simp only [convolutionToLp_apply, Real.norm_eq_abs]
  rw [tsum_eq_sum (s := a.coeff.support) (fun k hk => by
    rw [Finsupp.notMem_support_iff.mp hk, abs_zero, Real.zero_rpow hp.ne'])]
  rfl

theorem norm_convolutionToLp_le_L1 (hp : 0 < p.toReal) (a : AddMonoidAlgebra ℝ ℤ) :
    ‖convolutionToLp hp a‖ ≤ convolutionL1 a := by
  let H := convolutionToLp hp
  have he : a = ∑ j ∈ a.coeff.support, single j (a.coeff j) := (sum_coeff_single a).symm
  have hc (j : ℤ) : ‖H (single j (a.coeff j))‖ = |a.coeff j| := by
    have h : ‖H (single j (a.coeff j))‖ ^ p.toReal = |a.coeff j| ^ p.toReal := by
      rw [lp.norm_rpow_eq_tsum hp]
      simp only [H, convolutionToLp_apply, coeff_single, Finsupp.single_apply, Real.norm_eq_abs]
      by_cases h0 : a.coeff j = 0
      · simp [h0, Real.zero_rpow hp.ne']
      · simp_rw [apply_ite (fun x : ℝ => |x| ^ p.toReal), abs_zero, Real.zero_rpow hp.ne']
        exact (tsum_congr (fun z => by
          by_cases h : z = j
          · subst z; rfl
          · rw [ite_eq_right h, ite_eq_right (Ne.symm h)])).trans
          (tsum_ite_eq j (fun _ => |a.coeff j| ^ p.toReal))
    exact le_antisymm ((Real.rpow_le_rpow_iff (norm_nonneg _) (abs_nonneg _) hp).mp h.le)
      ((Real.rpow_le_rpow_iff (abs_nonneg _) (norm_nonneg _) hp).mp h.ge)
  change ‖H a‖ ≤ _
  conv_lhs => rw [he]
  rw [map_sum]
  refine (norm_sum_le _ _).trans_eq ?_
  simp only [hc, convolutionL1, Finsupp.sum]

theorem norm_convolutionToLp_mul_le (hp : 0 < p.toReal) (a b : AddMonoidAlgebra ℝ ℤ) :
    ‖convolutionToLp hp (a * b)‖ ≤ convolutionL1 a * ‖convolutionToLp hp b‖ := by
  let f := convolutionToLp hp b
  have he : convolutionToLp hp (a * b) =
      ∑ i ∈ a.coeff.support, a.coeff i • cycleShift hp i f := by
    apply lp.ext
    funext k
    let E : FiniteLp ℤ ℝ p →L[ℝ] ℝ := lp.evalCLM ℝ (fun _ : ℤ => ℝ) p k
    change (a * b).coeff k = E (∑ i ∈ a.coeff.support, a.coeff i • cycleShift hp i f)
    rw [map_sum, coeff_mul_apply_left, Finsupp.sum]
    apply sum_congr rfl
    intro j _
    change a.coeff j * b.coeff (-j + k) = a.coeff j * b.coeff (k - j)
    rw [sub_eq_add_neg, add_comm k]
  rw [he]
  calc
    _ ≤ ∑ i ∈ a.coeff.support, ‖a.coeff i • cycleShift hp i f‖ := norm_sum_le _ _
    _ = convolutionL1 a * ‖f‖ := by
      simp_rw [norm_smul, LinearIsometry.norm_map, Real.norm_eq_abs, ← sum_mul]
      rfl

theorem abs_centerCoefficient_le {q : ℝ} (hpq : p.toReal.HolderConjugate q)
    {M : ℕ} (hM : 0 < M) (s : ℕ) (b : AddMonoidAlgebra ℝ ℤ) (hb : b.coeff 0 = 0) :
    |centerCoefficient M s b| ≤ (2 : ℝ) ^ s * (M : ℝ) ^ (-(1 / p.toReal)) *
      ‖convolutionToLp hpq.pos b‖ := by
  let μ := residualMask M s
  have hsum : (∑ j ∈ μ.coeff.support, |b.coeff (-j)| ^ p.toReal) ≤
      ‖convolutionToLp hpq.pos b‖ ^ p.toReal := by
    rw [lp.norm_rpow_eq_tsum hpq.pos]
    simp only [convolutionToLp_apply, Real.norm_eq_abs]
    rw [← (Equiv.neg ℤ).tsum_eq (fun j => |b.coeff j| ^ p.toReal)]
    have h := (lp.memℓp (convolutionToLp hpq.pos b)).summable hpq.pos
    have hs : Summable (fun j : ℤ => |b.coeff j| ^ p.toReal) := by
      simpa only [convolutionToLp_apply, Real.norm_eq_abs] using h
    exact ((Equiv.neg ℤ).summable_iff.mpr hs).sum_le_tsum _
      (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
  have hp : 0 < p.toReal := hpq.pos
  have hpow : (∑ j ∈ μ.coeff.support, |b.coeff (-j)| ^ p.toReal) ^ (1 / p.toReal) ≤
      ‖convolutionToLp hpq.pos b‖ := by
    refine (Real.rpow_le_rpow (sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) hsum
      (one_div_nonneg.mpr hp.le)).trans_eq ?_
    rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one]
  rw [centerCoefficient_eq_neg_residual_mul_coeff_zero M s hb, abs_neg, coeff_mul_apply_left,
    Finsupp.sum]
  simp only [add_zero]
  calc
    _ ≤ ∑ j ∈ μ.coeff.support, |μ.coeff j * b.coeff (-j)| := abs_sum_le_sum_abs _ _
    _ = ∑ j ∈ μ.coeff.support, |μ.coeff j| * |b.coeff (-j)| := by simp only [abs_mul]
    _ ≤ (convolutionNormPower q μ) ^ (1 / q) *
        (∑ j ∈ μ.coeff.support, |b.coeff (-j)| ^ p.toReal) ^ (1 / p.toReal) :=
      Real.inner_le_Lp_mul_Lq_of_nonneg _ hpq.symm (fun _ _ => abs_nonneg _) (fun _ _ => abs_nonneg _)
    _ ≤ _ := mul_le_mul (residualMask_holder_root_le hpq hM s) hpow
      (Real.rpow_nonneg (sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) _) (by positivity)

theorem norm_centeredConvolution_le {q : ℝ} (hpq : p.toReal.HolderConjugate q)
    {M : ℕ} (hM : 0 < M) (s : ℕ) (b : AddMonoidAlgebra ℝ ℤ) (hb : b.coeff 0 = 0) :
    ‖convolutionToLp hpq.pos (centeredConvolution M s b)‖ ≤
      ((2 : ℝ) ^ s + (2 : ℝ) ^ (2 * s)) * ‖convolutionToLp hpq.pos b‖ := by
  let a := convolutionMask M s
  let F := convolutionToLp hpq.pos
  have hM1 : 1 ≤ (M : ℝ) := by exact_mod_cast hM
  have hpow : (M : ℝ) ^ (-(1 / p.toReal)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hM1 (neg_nonpos.mpr (one_div_nonneg.mpr hpq.pos.le))
  have h₁ : convolutionL1 a ≤ (2 : ℝ) ^ s := convolutionMask_L1_le hM s
  have h₂ : |centerCoefficient M s b| ≤ (2 : ℝ) ^ s * ‖F b‖ :=
    (abs_centerCoefficient_le hpq hM s b hb).trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by positivity) hpow) (norm_nonneg _))
  change ‖F (a * b - centerCoefficient M s b • a)‖ ≤ _
  rw [map_sub, map_smul]
  calc
    _ ≤ ‖F (a * b)‖ + |centerCoefficient M s b| * ‖F a‖ := by
      exact (norm_sub_le _ _).trans_eq (by rw [norm_smul, Real.norm_eq_abs])
    _ ≤ (2 : ℝ) ^ s * ‖F b‖ + ((2 : ℝ) ^ s * ‖F b‖) * (2 : ℝ) ^ s :=
      add_le_add ((norm_convolutionToLp_mul_le hpq.pos a b).trans
        (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)))
        (mul_le_mul h₂ ((norm_convolutionToLp_le_L1 hpq.pos a).trans h₁)
          (norm_nonneg _) (by positivity))
    _ = _ := by rw [mul_comm 2 s, pow_mul, pow_two]; ring

end ShowcaseProofs.D
