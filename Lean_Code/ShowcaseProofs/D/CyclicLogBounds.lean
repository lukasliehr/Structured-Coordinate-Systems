module

public import Lean_Code.ShowcaseProofs.D.CyclicSymbolLog
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

/-! Weighted positive-order derivatives of the cyclic logarithm, uniformly in N. -/

noncomputable section
open Finset

namespace ShowcaseProofs.D

theorem weighted_iteratedDeriv_cyclicLog_le (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) [NeZero N], 2 ≤ N → ∀ v : ℝ, |v| ≤ 3 / 4 →
      |v| ^ (n + 1) * ‖iteratedDeriv (n + 1) (cyclicSymbolLog N) v‖ ≤ C := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let K (i : ℕ) : ℝ := if hi : i < n then (ih i hi).choose else 0
    have hK (i : ℕ) : 0 ≤ K i := by
      by_cases hi : i < n
      · exact (show K i = (ih i hi).choose from dite_eq_left hi) ▸ (ih i hi).choose_spec.1
      · simp [K, hi]
    have hprev (i : ℕ) (hi : i < n) (N : ℕ) [NeZero N] (hN : 2 ≤ N) (v : ℝ) (hv : |v| ≤ 3 / 4) :
        |v| ^ (i + 1) * ‖iteratedDeriv (i + 1) (cyclicSymbolLog N) v‖ ≤ K i := by
      rw [show K i = (ih i hi).choose from dite_eq_left hi]
      exact (ih i hi).choose_spec.2 N hN v hv
    let A (i : ℕ) : ℝ := (n.choose (i + 1) : ℝ) * (2 * Real.pi) ^ (i + 1) * K (n - (i + 1))
    let C := (3 / 2) * ((2 * Real.pi) ^ (n + 1) + ∑ i ∈ range n, A i)
    have hA (i : ℕ) : 0 ≤ A i := by
      dsimp [A]
      exact mul_nonneg (by positivity) (hK _)
    have hC : 0 ≤ C := mul_nonneg (by norm_num)
      (add_nonneg (by positivity) (sum_nonneg fun i _ => hA i))
    refine ⟨C, hC, ?_⟩
    intro N _ hN v hv
    let z := cyclicSymbol N
    let g := deriv (cyclicSymbolLog N)
    let T (i : ℕ) : ℂ := (n.choose (i + 1) : ℂ) *
      iteratedDeriv (i + 1) z v * iteratedDeriv (n - (i + 1)) g v
    have hprod : z * g = deriv z := funext (cyclicSymbol_mul_deriv_log N)
    have hg : ContDiff ℝ n g :=
      (contDiff_succ_iff_deriv.mp
        (contDiff_cyclicSymbolLog N ((n : WithTop ℕ∞) + 1))).2.2
    have he := iteratedDeriv_mul (n := n) (x := v)
      (contDiff_cyclicSymbol N n).contDiffAt hg.contDiffAt
    change iteratedDeriv n (z * g) v = _ at he
    rw [hprod, ← iteratedDeriv_succ', sum_range_succ'] at he
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
      iteratedDeriv_zero] at he
    have hsplit : z v * iteratedDeriv n g v = iteratedDeriv (n + 1) z v - ∑ i ∈ range n, T i := by
      apply eq_sub_of_add_eq
      rw [add_comm]
      exact he.symm
    have hunit : |v| ≤ 1 := hv.trans (by norm_num)
    have hterm (i : ℕ) (hi : i ∈ range n) : |v| ^ n * ‖T i‖ ≤ A i := by
      have hi' := mem_range.mp hi
      have hs : n - (i + 1) + 1 = n - i := by omega
      have heq : iteratedDeriv (n - (i + 1)) g v =
          iteratedDeriv (n - (i + 1) + 1) (cyclicSymbolLog N) v := by
        rw [iteratedDeriv_succ']
      have hvp : |v| ^ n ≤ |v| ^ (n - (i + 1) + 1) := by
        exact pow_le_pow_of_le_one (abs_nonneg _) hunit (by omega)
      have hderiv : ‖iteratedDeriv (i + 1) z v‖ ≤ (2 * Real.pi) ^ (i + 1) :=
        norm_iteratedDeriv_cyclicSymbol_le N (i + 1) (by omega) v
      have hh : |v| ^ n * ‖iteratedDeriv (n - (i + 1)) g v‖ ≤ K (n - (i + 1)) := by
        rw [heq]
        exact (mul_le_mul_of_nonneg_right hvp (norm_nonneg _)).trans
          (hprev _ (by omega) N hN v hv)
      dsimp only [T, A]
      rw [norm_mul, norm_mul, Complex.norm_natCast]
      calc
        _ = ((n.choose (i + 1) : ℝ) * ‖iteratedDeriv (i + 1) z v‖) *
            (|v| ^ n * ‖iteratedDeriv (n - (i + 1)) g v‖) := by ring
        _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hderiv (by positivity)) hh
          (by positivity) (by positivity)
    have hb : |v| ^ n * ‖z v * iteratedDeriv n g v‖ ≤
        (2 * Real.pi) ^ (n + 1) + ∑ i ∈ range n, A i := by
      rw [hsplit]
      calc
        _ ≤ |v| ^ n * (‖iteratedDeriv (n + 1) z v‖ + ‖∑ i ∈ range n, T i‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
        _ ≤ |v| ^ n * ‖iteratedDeriv (n + 1) z v‖ +
            ∑ i ∈ range n, |v| ^ n * ‖T i‖ := by
          rw [mul_add, ← mul_sum]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity))
        _ ≤ _ := add_le_add
          ((mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (abs_nonneg _) hunit)).trans
            (norm_iteratedDeriv_cyclicSymbol_le N (n + 1) (by omega) v))
          (sum_le_sum hterm)
    have hl := cyclicSymbol_norm_lower (N := N) hN hv
    have hf : (2 / 3 : ℝ) * (|v| ^ (n + 1) * ‖iteratedDeriv n g v‖) ≤
        |v| ^ n * ‖z v * iteratedDeriv n g v‖ := by
      rw [norm_mul, pow_succ]
      calc
        _ = |v| ^ n * (((2 / 3 : ℝ) * |v|) * ‖iteratedDeriv n g v‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hl (norm_nonneg _))
          (by positivity)
    change |v| ^ (n + 1) * ‖iteratedDeriv (n + 1) (cyclicSymbolLog N) v‖ ≤ C
    rw [iteratedDeriv_succ']
    have h := hf.trans hb
    dsimp [C]
    linarith

end ShowcaseProofs.D
