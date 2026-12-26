module

public import Lean_Code.ShowcaseProofs.D.CyclicPhaseBounds
public import Lean_Code.ShowcaseProofs.D.LogisticDerivatives
public import Lean_Code.ShowcaseProofs.D.ProductChainRule

@[expose] public section

/-! Uniform weighted derivatives of the reciprocal in ft:cycsym. -/

noncomputable section
open Finset

namespace ShowcaseProofs.D

def cyclicReciprocal (k N : ℕ) (θ z : ℝ) (v : Fin k → ℝ) : ℝ :=
  (1 + z * ∏ i, ‖cyclicSymbol N (v i)‖ ^ θ)⁻¹

theorem cyclicReciprocal_eq_logistic (k N : ℕ) [NeZero N] (θ : ℝ) {z : ℝ} (hz : 0 < z)
    (v : Fin k → ℝ) :
    cyclicReciprocal k N θ z v =
      logisticReciprocal (Real.log z + ∑ i, θ * (cyclicSymbolLog N (v i)).re) := by
  unfold cyclicReciprocal logisticReciprocal
  rw [Real.exp_add, Real.exp_log hz, Real.exp_sum]
  congr 3
  apply prod_congr rfl
  intro i _
  rw [cyclicSymbolLog, Complex.log_re, Real.rpow_def_of_pos (norm_pos_iff.mpr (cyclicSymbol_ne_zero N _))]
  rw [mul_comm]

theorem weighted_mixedAxisDeriv_cyclicReciprocal_le (k : ℕ) (r : Fin k → ℕ) (θ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) [NeZero N], 2 ≤ N → ∀ (z : ℝ), 0 < z →
      ∀ v : Fin k → ℝ, (∀ i, |v i| ≤ 3 / 4) →
        (∏ i, |v i| ^ r i) * ‖mixedAxisDeriv k r (cyclicReciprocal k N θ z) v‖ ≤ C := by
  have hRe : ‖Complex.reCLM‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
    simpa only [Complex.reCLM_apply, Real.norm_eq_abs, one_mul] using Complex.abs_re_le_norm u
  choose B hB₀ hB using fun n => weighted_iteratedDeriv_cyclicLog_linear_le n Complex.reCLM hRe
  choose A hA₀ hA using exists_iteratedDeriv_logisticReciprocal_bound
  let C := ∑ σ : (i : Fin k) → OrderedFinpartition (r i),
    A (∑ i, (σ i).length) * ∏ i, ∏ j, |θ| * B ((σ i).partSize j - 1)
  have hC : 0 ≤ C :=
    sum_nonneg fun σ _ => mul_nonneg (hA₀ _)
      (prod_nonneg fun i _ => prod_nonneg fun j _ => mul_nonneg (abs_nonneg _) (hB₀ _))
  refine ⟨C, hC, ?_⟩
  intro N _ hN z hz v hv
  let f : ℝ → ℝ := fun u => θ * (cyclicSymbolLog N u).re
  have hf (n : ℕ) : ContDiff ℝ n f :=
    contDiff_const.mul (Complex.reCLM.contDiff.comp (contDiff_cyclicSymbolLog N n))
  have hh (i : Fin k) (n : ℕ) (hn : 0 < n) :
      |v i| ^ n * ‖iteratedDeriv n f (v i)‖ ≤ |θ| * B (n - 1) := by
    have he : n - 1 + 1 = n := by omega
    have hbound := hB (n - 1) N hN (v i) (hv i)
    rw [he] at hbound
    change |v i| ^ n * ‖iteratedDeriv n (fun u => θ * (Complex.reCLM ∘ cyclicSymbolLog N) u) (v i)‖ ≤ _
    rw [iteratedDeriv_const_mul_field, norm_mul, Real.norm_eq_abs θ, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hbound (abs_nonneg _)
  rw [show cyclicReciprocal k N θ z = (fun x => logisticReciprocal (Real.log z + ∑ i, f (x i)))
    from funext (cyclicReciprocal_eq_logistic k N θ hz)]
  exact weighted_mixedAxisDeriv_sum_comp k r logisticReciprocal
    (fun n => contDiff_logisticReciprocal n) (fun _ => f) (fun _ => hf) (Real.log z) v A
    (fun _ n => |θ| * B (n - 1)) (fun n => hA n _) hh

end ShowcaseProofs.D
