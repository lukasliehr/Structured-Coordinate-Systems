module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
public import Mathlib.Algebra.MonoidAlgebra.Support
public import Mathlib.Data.Int.Interval
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-! Support and mass of the convolution masks in `Showcase-D.tex`, `lem:acxi(a)`. -/

open AddMonoidAlgebra
open scoped BigOperators Pointwise

namespace ShowcaseProofs.D

noncomputable section

/-- The uniform kernel on the integers from 1 to `M`. -/
def uniformMask (M : ℕ) : AddMonoidAlgebra ℝ ℤ :=
  ∑ j ∈ Finset.Icc (1 : ℤ) M, single j (M : ℝ)⁻¹

/-- Multiplication is integer convolution and the unit is the mass at zero. -/
def convolutionMask (M s : ℕ) : AddMonoidAlgebra ℝ ℤ := (1 - uniformMask M) ^ s

/-- The difference between the mass at zero and the convolution mask. -/
def residualMask (M s : ℕ) : AddMonoidAlgebra ℝ ℤ := 1 - convolutionMask M s

/-- The augmentation homomorphism sums all coefficients of an integer convolution kernel. -/
def convolutionMass : AddMonoidAlgebra ℝ ℤ →ₐ[ℝ] ℝ :=
  AddMonoidAlgebra.lift ℝ ℝ ℤ 1

theorem convolutionMass_eq_sum (b : AddMonoidAlgebra ℝ ℤ) :
    convolutionMass b = b.coeff.sum (fun _ c => c) := by
  simp [convolutionMass, AddMonoidAlgebra.lift_apply']

@[simp] theorem uniformMask_coeff (M : ℕ) (j : ℤ) :
    (uniformMask M).coeff j = if 1 ≤ j ∧ j ≤ (M : ℤ) then (M : ℝ)⁻¹ else 0 := by
  classical
  simp [uniformMask, Finsupp.finsetSum_apply, Finsupp.single_apply, eq_comm]

theorem uniformMask_support (M : ℕ) :
    (uniformMask M).coeff.support ⊆ Finset.Icc (1 : ℤ) M := by
  intro j hj
  rw [Finsupp.mem_support_iff, uniformMask_coeff] at hj
  exact Finset.mem_Icc.mpr (by
    by_contra h
    exact hj (ite_eq_right h))

@[simp] theorem uniformMask_mass {M : ℕ} (hM : 0 < M) : convolutionMass (uniformMask M) = 1 := by
  rw [uniformMask, map_sum]
  have hsingle (j : ℤ) : convolutionMass (single j (M : ℝ)⁻¹) = (M : ℝ)⁻¹ := by
    simp [convolutionMass_eq_sum, coeff_single]
  have hcard : (Finset.Icc (1 : ℤ) M).card = M := by simp [Int.card_Icc]
  simp only [hsingle, Finset.sum_const, nsmul_eq_mul, hcard]
  exact mul_inv_cancel₀ (by exact_mod_cast hM.ne')

private theorem one_sub_uniformMask_support (M : ℕ) :
    (1 - uniformMask M : AddMonoidAlgebra ℝ ℤ).coeff.support ⊆ Finset.Icc (0 : ℤ) M := by
  intro j hj
  by_cases h₀ : j = 0
  · subst j
    simp
  have h1 : (1 : AddMonoidAlgebra ℝ ℤ).coeff j = 0 := by simp [one_def, h₀]
  have hjπ : j ∈ (uniformMask M).coeff.support := by
    rw [Finsupp.mem_support_iff] at hj ⊢
    intro h
    exact hj (by simp [coeff_sub, h1, h])
  obtain ⟨hj₁, hjM⟩ := Finset.mem_Icc.mp (uniformMask_support M hjπ)
  exact Finset.mem_Icc.mpr ⟨by omega, hjM⟩

theorem convolutionMask_support (M s : ℕ) :
    (convolutionMask M s).coeff.support ⊆ Finset.Icc (0 : ℤ) (s * (M : ℤ)) := by
  induction s with
  | zero =>
    intro j hj
    simpa [convolutionMask, one_def, Finsupp.single_apply] using hj
  | succ s ih =>
    intro j hj
    have hm := support_coeff_mul_subset (convolutionMask M s) (1 - uniformMask M)
    have hj' : j ∈ (convolutionMask M s * (1 - uniformMask M)).coeff.support := by
      simpa only [convolutionMask, pow_succ] using hj
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp (hm hj')
    obtain ⟨hx₀, hxM⟩ := Finset.mem_Icc.mp (ih hx)
    obtain ⟨hy₀, hyM⟩ := Finset.mem_Icc.mp (one_sub_uniformMask_support M hy)
    exact Finset.mem_Icc.mpr ⟨add_nonneg hx₀ hy₀, by
      push_cast
      rw [add_mul, one_mul]
      exact add_le_add hxM hyM⟩

@[simp] theorem convolutionMask_coeff_zero (M s : ℕ) : (convolutionMask M s).coeff 0 = 1 := by
  induction s with
  | zero => simp [convolutionMask]
  | succ s ih =>
    have huniq : UniqueAdd (convolutionMask M s).coeff.support
        (1 - uniformMask M : AddMonoidAlgebra ℝ ℤ).coeff.support 0 0 := by
      intro x y hx hy hxy
      have hx₀ := (Finset.mem_Icc.mp (convolutionMask_support M s hx)).1
      have hy₀ := (Finset.mem_Icc.mp (one_sub_uniformMask_support M hy)).1
      exact ⟨by omega, by omega⟩
    have hmul := coeff_mul_add_of_uniqueAdd huniq
    rw [show convolutionMask M (s + 1) = convolutionMask M s * (1 - uniformMask M) by
      simp [convolutionMask, pow_succ]]
    simpa [ih, coeff_sub] using hmul

@[simp] theorem convolutionMask_mass {M s : ℕ} (hM : 0 < M) (hs : 0 < s) :
    convolutionMass (convolutionMask M s) = 0 := by
  simp [convolutionMask, uniformMask_mass hM, zero_pow hs.ne']

@[simp] theorem residualMask_coeff_zero (M s : ℕ) : (residualMask M s).coeff 0 = 0 := by
  simp [residualMask, coeff_sub]

theorem residualMask_support (M s : ℕ) :
    (residualMask M s).coeff.support ⊆ Finset.Icc (1 : ℤ) (s * (M : ℤ)) := by
  intro j hj
  have h₀ : j ≠ 0 := by
    intro heq
    subst j
    simp at hj
  have h1 : (1 : AddMonoidAlgebra ℝ ℤ).coeff j = 0 := by simp [one_def, h₀]
  have hja : j ∈ (convolutionMask M s).coeff.support := by
    rw [Finsupp.mem_support_iff] at hj ⊢
    intro h
    exact hj (by simp [residualMask, coeff_sub, h1, h])
  obtain ⟨hj₀, hjM⟩ := Finset.mem_Icc.mp (convolutionMask_support M s hja)
  exact Finset.mem_Icc.mpr ⟨by omega, hjM⟩

@[simp] theorem residualMask_mass {M s : ℕ} (hM : 0 < M) (hs : 0 < s) :
    convolutionMass (residualMask M s) = 1 := by
  simp [residualMask, convolutionMask_mass hM hs]

end

end ShowcaseProofs.D
