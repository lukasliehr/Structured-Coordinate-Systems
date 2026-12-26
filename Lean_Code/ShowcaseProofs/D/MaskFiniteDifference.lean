module

public import Mathlib

@[expose] public section

/-! Iterating the averaged finite difference in Showcase-D, lem:acxi(c). -/

noncomputable section

open Finset Set
open scoped Topology

namespace ShowcaseProofs.D

/-- The continuous form of convolution by the difference of the mass at
zero and the uniform kernel on 1 through M. -/
def averagedDifference (M : ℕ) (m : ℝ) (ψ : ℝ → ℝ) (x : ℝ) : ℝ :=
  (M : ℝ)⁻¹ * ∑ j ∈ Finset.Icc (1 : ℤ) M, (ψ x - ψ (x - (j : ℝ) / m))

theorem norm_averagedDifference_le (M : ℕ) (hM : 0 < M) {m : ℝ} (hm : 0 < m)
    {ψ : ℝ → ℝ} (hψ : Differentiable ℝ ψ) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x, ‖deriv ψ x‖ ≤ C) (x : ℝ) :
    ‖averagedDifference M m ψ x‖ ≤ ((M : ℝ) / m) * C := by
  have hp (j : ℤ) (hj : j ∈ Finset.Icc (1 : ℤ) M) :
      ‖ψ x - ψ (x - (j : ℝ) / m)‖ ≤ (M : ℝ) / m * C := by
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ)
      (fun y _ => hψ y) (fun y _ => hbound y) convex_univ
      (mem_univ (x - (j : ℝ) / m)) (mem_univ x)
    have hj₀ : 0 ≤ (j : ℝ) := by
      have := (Finset.mem_Icc.mp hj).1
      exact_mod_cast (show (0 : ℤ) ≤ j by omega)
    have hjM : (j : ℝ) ≤ (M : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).2
    rw [sub_sub_cancel, Real.norm_of_nonneg (div_nonneg hj₀ hm.le)] at h
    exact h.trans ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hjM hm.le) hC).trans_eq
      (mul_comm _ _))
  have hMr : 0 < (M : ℝ) := by exact_mod_cast hM
  have hcard : (Finset.Icc (1 : ℤ) M).card = M := by simp [Int.card_Icc]
  unfold averagedDifference
  rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hMr.le)]
  calc
    _ ≤ (M : ℝ)⁻¹ * ∑ j ∈ Finset.Icc (1 : ℤ) M, ‖ψ x - ψ (x - (j : ℝ) / m)‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hMr.le)
    _ ≤ (M : ℝ)⁻¹ * ∑ _j ∈ Finset.Icc (1 : ℤ) M, ((M : ℝ) / m) * C :=
      mul_le_mul_of_nonneg_left (sum_le_sum hp) (inv_nonneg.mpr hMr.le)
    _ = _ := by
      rw [sum_const, hcard, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hMr.ne', one_mul]

theorem hasDerivAt_averagedDifference (M : ℕ) (m : ℝ)
    {ψ : ℝ → ℝ} (hψ : Differentiable ℝ ψ) (x : ℝ) :
    HasDerivAt (averagedDifference M m ψ) (averagedDifference M m (deriv ψ) x) x := by
  unfold averagedDifference
  apply HasDerivAt.const_mul
  refine HasDerivAt.fun_sum fun j _ => ?_
  have h₁ := (hψ x).hasDerivAt
  have h₂ := ((hψ (x - (j : ℝ) / m)).hasDerivAt).comp x ((hasDerivAt_id x).sub_const _)
  simpa only [Function.comp_apply, Pi.sub_def, id_eq, mul_one] using h₁.sub h₂

theorem differentiable_iterate_averagedDifference (M : ℕ) (m : ℝ)
    {ψ : ℝ → ℝ} (hψ : Differentiable ℝ ψ) (s : ℕ) :
    Differentiable ℝ ((averagedDifference M m)^[s] ψ) := by
  induction s with
  | zero => exact hψ
  | succ s ih =>
      rw [Function.iterate_succ_apply']
      exact fun x => (hasDerivAt_averagedDifference M m ih x).differentiableAt

theorem deriv_iterate_averagedDifference (M : ℕ) (m : ℝ)
    {ψ : ℝ → ℝ} (hψ : Differentiable ℝ ψ) (s : ℕ) :
    deriv ((averagedDifference M m)^[s] ψ) = (averagedDifference M m)^[s] (deriv ψ) := by
  induction s with
  | zero => rfl
  | succ s ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
      funext x
      exact (hasDerivAt_averagedDifference M m
        (differentiable_iterate_averagedDifference M m hψ s) x).deriv

/-- The s-th derivative bound yields the factor (M/m)^s after s convolutions. -/
theorem norm_iterate_averagedDifference_le (M : ℕ) (hM : 0 < M) {m : ℝ} (hm : 0 < m)
    (s : ℕ) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ s ψ) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x, ‖iteratedDeriv s ψ x‖ ≤ C) (x : ℝ) :
    ‖(averagedDifference M m)^[s] ψ x‖ ≤ ((M : ℝ) / m) ^ s * C := by
  induction s generalizing ψ x with
  | zero => simpa using hbound x
  | succ s ih =>
      have hs : ContDiff ℝ ((s : WithTop ℕ∞) + 1) ψ := by exact_mod_cast hψ
      obtain ⟨hψ₁, _, hψ₂⟩ := contDiff_succ_iff_deriv.mp hs
      have hbd (y : ℝ) : ‖deriv ((averagedDifference M m)^[s] ψ) y‖ ≤ ((M : ℝ) / m) ^ s * C := by
        rw [deriv_iterate_averagedDifference M m hψ₁]
        refine ih hψ₂ (fun z => ?_) y
        rw [← iteratedDeriv_succ']
        exact hbound z
      rw [Function.iterate_succ_apply', pow_succ']
      exact (norm_averagedDifference_le M hM hm
        (differentiable_iterate_averagedDifference M m hψ₁ s) (by positivity)
        hbd x).trans_eq (by rw [mul_assoc])

end ShowcaseProofs.D
