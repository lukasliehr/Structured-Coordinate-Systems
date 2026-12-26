module

public import Lean_Code.ShowcaseProofs.Basic
public import Lean_Code.Basis.Transport

@[expose] public section

/-! The inverse correction used in lem:transfer and the final step of d:limit. -/

noncomputable section

open Filter StructuredBases
open scoped Topology

namespace ShowcaseProofs.D

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Correct an approximate retraction using the inverse of its restriction. -/
theorem correctRetraction (J : X →L[ℝ] Y) (R : Y →L[ℝ] X)
    (h : ‖R.comp J - 1‖ ≤ 1 / 2) :
    ∃ Q : Y →L[ℝ] X, (∀ x, Q (J x) = x) ∧ ‖Q‖ ≤ 2 * ‖R‖ := by
  let A := R.comp J - 1
  have hA : ‖-A‖ < 1 := by rw [norm_neg]; exact h.trans_lt (by norm_num)
  let U := ContinuousLinearEquiv.ofUnit (Units.oneSub (-A) hA)
  have hU (x : X) : U x = R (J x) := by
    change (1 - -A) x = _
    rw [sub_neg_eq_add]
    change x + (R (J x) - x) = _
    abel
  have hinv : ‖(U.symm : X →L[ℝ] X)‖ ≤ 2 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro y
    let x := U.symm y
    have hx : A x = y - x := by
      change R (J x) - x = _
      rw [← hU, show U x = y from U.apply_symm_apply y]
    have herror : ‖x - y‖ ≤ 1 / 2 * ‖x‖ := by
      rw [norm_sub_rev, ← hx]
      exact (A.le_opNorm x).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
    have htriangle := norm_add_le (x - y) y
    rw [sub_add_cancel] at htriangle
    change ‖x‖ ≤ _
    linarith
  refine ⟨(U.symm : X →L[ℝ] X).comp R, fun x => ?_, ?_⟩
  · change U.symm (R (J x)) = x
    rw [← hU, U.symm_apply_apply]
  · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right hinv (norm_nonneg _))

/-- A relative synthesis error on all finite coefficient lists defines a bounded
perturbation of the reference basis. Extend it from the dense synthesis range. -/
theorem basisOfRelativeSynthesis (b : SchauderBasis ℝ X) (a : ℕ → X) {ε : ℝ}
    (hε₀ : 0 ≤ ε) (hε : ε < 1)
    (h : ∀ c : ℕ →₀ ℝ, ‖Finsupp.linearCombination ℝ (fun n => a n - b n) c‖ ≤
      ε * ‖Finsupp.linearCombination ℝ (fun n => b n) c‖) :
    ∃ b' : SchauderBasis ℝ X, ∀ n, b' n = a n := by
  let B := Finsupp.linearCombination ℝ (fun n => b n)
  let E₀ := Finsupp.linearCombination ℝ (fun n => a n - b n)
  have hd : DenseRange B := by
    classical
    intro x
    refine mem_closure_of_tendsto (tendsto_expansion b x) (Eventually.of_forall fun N => ?_)
    let c := Finsupp.onFinset (Finset.range N) (fun n => if n < N then b.coord n x else 0)
      (fun n hn => Finset.mem_range.mpr (by by_contra hn'; simp [hn'] at hn))
    refine ⟨c, ?_⟩
    rw [show B c = _ from Finsupp.linearCombination_onFinset _ _ _]
    apply Finset.sum_congr rfl
    intro n hn
    rw [ite_eq_left (Finset.mem_range.mp hn)]
  let E := E₀.extendOfNorm B
  have hE : ‖E‖ ≤ ε := LinearMap.opNorm_extendOfNorm_le hd hε₀ h
  let U := ContinuousLinearEquiv.ofUnit
    (Units.oneSub (-E) (by rw [norm_neg]; exact hE.trans_lt hε))
  refine ⟨transport b U, fun n => ?_⟩
  have hn := LinearMap.extendOfNorm_eq hd ⟨ε, h⟩ (Finsupp.single n 1)
  change E (B (Finsupp.single n 1)) = E₀ (Finsupp.single n 1) at hn
  simp only [B, E₀, Finsupp.linearCombination_single, one_smul] at hn
  change (1 - -E) (b n) = a n
  rw [sub_neg_eq_add]
  change b n + E (b n) = a n
  rw [hn]
  abel

end ShowcaseProofs.D
