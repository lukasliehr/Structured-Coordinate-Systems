module

public import Lean_Code.ShowcaseProofs.D.MaskConvolutionLp

@[expose] public section

/-! Normalizing the central coefficient of the reproducing vector
(Showcase-D, lem:acxi(c)). -/

noncomputable section

open AddMonoidAlgebra
open scoped ENNReal

namespace ShowcaseProofs.D

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The error after convolution of the unnormalized reproducing vector
determines one scalar which makes the central coefficient exactly one. -/
theorem exists_maskNormalization (hp : 0 < p.toReal) {M : ℕ} (hM : 0 < M) (s : ℕ)
    (c e : AddMonoidAlgebra ℝ ℤ) (he : convolutionMask M s * c = convolutionMask M s + e)
    (hsmall : ‖convolutionToLp hp e‖ ≤ 1 / 2) :
    ∃ α : ℝ, 1 / 2 ≤ α ∧ α ≤ 2 ∧
      ∃ ξ : AddMonoidAlgebra ℝ ℤ, convolutionMask M s * (α • c) = convolutionMask M s + ξ ∧
        ξ.coeff 0 = 0 ∧
        ‖convolutionToLp hp ξ‖ ≤ (2 * (2 : ℝ) ^ s + 2) * ‖convolutionToLp hp e‖ := by
  let a := convolutionMask M s
  let F := convolutionToLp hp
  let δ := e.coeff 0
  let α := (1 + δ)⁻¹
  have hp0 : p ≠ 0 := (ENNReal.toReal_pos_iff.mp hp).1.ne'
  have hδ : |δ| ≤ ‖F e‖ := by
    have hh := lp.norm_apply_le_norm hp0 (F e) 0
    simpa only [F, δ, convolutionToLp_apply, Real.norm_eq_abs] using hh
  have habs : |δ| ≤ 1 / 2 := hδ.trans hsmall
  have hpos : 0 < 1 + δ := by linarith [(abs_le.mp habs).1]
  have hα₁ : 1 / 2 ≤ α := by
    rw [one_div]
    change (2 : ℝ)⁻¹ ≤ (1 + δ)⁻¹
    exact inv_anti₀ hpos (by linarith [(abs_le.mp habs).2])
  have hα₂ : α ≤ 2 := by
    change (1 + δ)⁻¹ ≤ 2
    have hh := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2)
      (show 1 / 2 ≤ 1 + δ by linarith [(abs_le.mp habs).1])
    simpa using hh
  have hαδ : α * (1 + δ) = 1 := inv_mul_cancel₀ hpos.ne'
  have hclose : |α - 1| ≤ 2 * ‖F e‖ := by
    rw [show α - 1 = -(α * δ) by linarith, abs_neg, abs_mul,
      abs_of_nonneg (show 0 ≤ α by linarith)]
    exact mul_le_mul hα₂ hδ (abs_nonneg _) (by norm_num)
  let ξ := (α - 1) • a + α • e
  have hξ : a * (α • c) = a + ξ := by
    rw [mul_smul_comm, show a * c = a + e from he, smul_add]
    unfold ξ
    rw [sub_smul, one_smul]
    abel
  have hξ0 : ξ.coeff 0 = 0 := by
    change ((α - 1) • convolutionMask M s + α • e).coeff 0 = 0
    simp only [coeff_add, Finsupp.add_apply, coeff_smul, Finsupp.smul_apply, smul_eq_mul,
      convolutionMask_coeff_zero, mul_one]
    change α - 1 + α * δ = 0
    linarith
  have ha : ‖F a‖ ≤ (2 : ℝ) ^ s :=
    (norm_convolutionToLp_le_L1 hp a).trans (convolutionMask_L1_le hM s)
  refine ⟨α, hα₁, hα₂, ξ, hξ, hξ0, ?_⟩
  change ‖F ((α - 1) • a + α • e)‖ ≤ (2 * (2 : ℝ) ^ s + 2) * ‖F e‖
  rw [map_add, map_smul, map_smul]
  calc
    _ ≤ |α - 1| * ‖F a‖ + α * ‖F e‖ := by
      exact (norm_add_le _ _).trans_eq (by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (show 0 ≤ α by linarith)])
    _ ≤ (2 * ‖F e‖) * (2 : ℝ) ^ s + 2 * ‖F e‖ :=
      add_le_add (mul_le_mul hclose ha (norm_nonneg _) (by positivity))
        (mul_le_mul_of_nonneg_right hα₂ (norm_nonneg _))
    _ = _ := by ring

end ShowcaseProofs.D
