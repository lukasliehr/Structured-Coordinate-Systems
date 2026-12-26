module

public import Lean_Code.ShowcaseProofs.D.MaskFiniteDifference
public import Lean_Code.ShowcaseProofs.D.MaskFiniteNorm

@[expose] public section

/-! Linking the averaged finite difference to convolution and bounding
its sampled output (Showcase-D, lem:acxi(c)). -/

noncomputable section

open Finset AddMonoidAlgebra
open scoped Pointwise

namespace ShowcaseProofs.D

theorem convolutionMask_mul_sample {M : ℕ} (hM : 0 < M) (m : ℝ) (ψ : ℝ → ℝ)
    (f : AddMonoidAlgebra ℝ ℤ) (hf : ∀ j : ℤ, f.coeff j = ψ ((j : ℝ) / m))
    (s : ℕ) (k : ℤ) :
    (convolutionMask M s * f).coeff k = (averagedDifference M m)^[s] ψ ((k : ℝ) / m) := by
  have hMr : 0 < (M : ℝ) := by exact_mod_cast hM
  have hcard : (Finset.Icc (1 : ℤ) M).card = M := by simp [Int.card_Icc]
  induction s generalizing k with
  | zero => simpa [convolutionMask] using hf k
  | succ s ih =>
    rw [Function.iterate_succ_apply']
    have hconv : convolutionMask M (s + 1) = (1 - uniformMask M) * convolutionMask M s := by
      simp [convolutionMask, pow_succ']
    rw [hconv, mul_assoc, sub_mul, one_mul, coeff_sub, Finsupp.sub_apply,
      coeff_mul_apply_left (uniformMask M) (convolutionMask M s * f) k,
      Finsupp.sum_of_support_subset _ (uniformMask_support M)
        (fun j r => r * (convolutionMask M s * f).coeff (-j + k)) (fun _ _ => zero_mul _), ih]
    rw [averagedDifference]
    rw [sum_sub_distrib, sum_const, hcard, nsmul_eq_mul, mul_sub, ← mul_assoc,
      inv_mul_cancel₀ hMr.ne', one_mul, mul_sum]
    congr 1
    apply sum_congr rfl
    intro j hj
    rw [uniformMask_coeff, ite_eq_left (Finset.mem_Icc.mp hj), ih]
    congr 2
    push_cast
    ring

theorem convolutionMask_mul_interval_support (M s m : ℕ) (f : AddMonoidAlgebra ℝ ℤ)
    (hf : f.coeff.support ⊆ Icc (-(m : ℤ)) (m : ℤ)) :
    (convolutionMask M s * f).coeff.support ⊆
      Icc (-(m : ℤ)) ((m : ℤ) + (s : ℤ) * M) := by
  intro k hk
  obtain ⟨j, hj, t, ht, rfl⟩ := mem_add.mp (support_coeff_mul_subset _ _ hk)
  obtain ⟨hj₀, hjM⟩ := mem_Icc.mp (convolutionMask_support M s hj)
  obtain ⟨ht₀, htm⟩ := mem_Icc.mp (hf ht)
  exact mem_Icc.mpr ⟨by omega, by omega⟩

theorem convolutionNormPower_convolutionMask_sample_le
    {M m : ℕ} (hM : 0 < M) (hm : 0 < m) (s : ℕ) (hsm : s * M ≤ m)
    {r : ℝ} (hr : 0 < r)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ s ψ) {C : ℝ} (hC : 0 ≤ C)
    (hderiv : ∀ x, ‖iteratedDeriv s ψ x‖ ≤ C)
    (f : AddMonoidAlgebra ℝ ℤ)
    (hf : ∀ j : ℤ, f.coeff j = ψ ((j : ℝ) / m))
    (hfs : f.coeff.support ⊆ Icc (-(m : ℤ)) (m : ℤ)) :
    convolutionNormPower r (convolutionMask M s * f) ≤
      (4 * (m : ℝ)) * (((M : ℝ) / m) ^ s * C) ^ r := by
  let g := convolutionMask M s * f
  let A := ((M : ℝ) / m) ^ s * C
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hcoeff (k : ℤ) : |g.coeff k| ≤ A := by
    rw [← Real.norm_eq_abs]
    change ‖(convolutionMask M s * f).coeff k‖ ≤ _
    rw [convolutionMask_mul_sample hM (m : ℝ) ψ f hf s k]
    exact norm_iterate_averagedDifference_le M hM (by exact_mod_cast hm) s hψ hC hderiv _
  have hcard : g.coeff.support.card ≤ 4 * m := by
    refine (card_le_card (convolutionMask_mul_interval_support M s m f hfs)).trans ?_
    rw [Int.card_Icc]
    have hh : (s : ℤ) * M ≤ (m : ℤ) := by exact_mod_cast hsm
    omega
  calc
    _ ≤ ∑ _ ∈ g.coeff.support, A ^ r := by
      exact sum_le_sum fun k _ => Real.rpow_le_rpow (abs_nonneg _) (hcoeff k) hr.le
    _ = (g.coeff.support.card : ℝ) * A ^ r := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Real.rpow_nonneg hA _)

end ShowcaseProofs.D
