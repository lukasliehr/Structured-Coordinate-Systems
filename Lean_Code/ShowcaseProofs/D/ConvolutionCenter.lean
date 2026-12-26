module

public import Lean_Code.ShowcaseProofs.D.ConvolutionMask

@[expose] public section

/-! Separation of the central convolution coefficient in `Showcase-D.tex`, `lem:P`. -/

open AddMonoidAlgebra
open scoped Pointwise

namespace ShowcaseProofs.D

noncomputable section

/-- The coefficient at zero after convolution with the mask. -/
def centerCoefficient (M s : ℕ) (b : AddMonoidAlgebra ℝ ℤ) : ℝ :=
  (convolutionMask M s * b).coeff 0

/-- Convolve with the mask and subtract the central coefficient times that mask. -/
def centeredConvolution (M s : ℕ) (b : AddMonoidAlgebra ℝ ℤ) : AddMonoidAlgebra ℝ ℤ :=
  convolutionMask M s * b - centerCoefficient M s b • convolutionMask M s

theorem convolutionMask_mul_split (M s : ℕ) (b : AddMonoidAlgebra ℝ ℤ) :
    convolutionMask M s * b =
      centeredConvolution M s b + centerCoefficient M s b • convolutionMask M s := by
  simp [centeredConvolution]

@[simp] theorem centeredConvolution_coeff_zero (M s : ℕ) (b : AddMonoidAlgebra ℝ ℤ) :
    (centeredConvolution M s b).coeff 0 = 0 := by
  simp [centeredConvolution, centerCoefficient, coeff_sub, smul_eq_mul]

theorem centeredConvolution_support {M s m : ℕ} {b : AddMonoidAlgebra ℝ ℤ}
    (hb : b.coeff.support ⊆ Finset.Icc (-(m : ℤ)) m) :
    (centeredConvolution M s b).coeff.support ⊆
      (Finset.Icc (-(m : ℤ)) ((m : ℤ) + s * (M : ℤ))).erase 0 := by
  intro j hj
  have hj₀ : j ≠ 0 := by
    intro h
    subst j
    simp at hj
  refine Finset.mem_erase.mpr ⟨hj₀, ?_⟩
  by_cases hprod : j ∈ (convolutionMask M s * b).coeff.support
  · have hmul := support_coeff_mul_subset (convolutionMask M s) b hprod
    obtain ⟨a, ha, y, hy, rfl⟩ := Finset.mem_add.mp hmul
    obtain ⟨ha₀, ha₁⟩ := Finset.mem_Icc.mp (convolutionMask_support M s ha)
    obtain ⟨hy₀, hy₁⟩ := Finset.mem_Icc.mp (hb hy)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · have ha : j ∈ (convolutionMask M s).coeff.support := by
      rw [Finsupp.mem_support_iff] at hj ⊢
      have hp := Finsupp.notMem_support_iff.mp hprod
      intro h
      exact hj (by simp [centeredConvolution, coeff_sub, hp, h])
    obtain ⟨ha₀, ha₁⟩ := Finset.mem_Icc.mp (convolutionMask_support M s ha)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

theorem centerCoefficient_eq_neg_residual_mul_coeff_zero (M s : ℕ) {b : AddMonoidAlgebra ℝ ℤ}
    (hb : b.coeff 0 = 0) : centerCoefficient M s b = -(residualMask M s * b).coeff 0 := by
  have h : convolutionMask M s * b = b - residualMask M s * b := by
    simp [residualMask, sub_mul]
  simp [centerCoefficient, h, coeff_sub, hb]

end

end ShowcaseProofs.D
