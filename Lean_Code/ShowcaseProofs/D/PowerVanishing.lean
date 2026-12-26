module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

/-! Vanishing derivatives of a power at a zero, used in `Showcase-D.tex`, `lem:acxi(c)`. -/

namespace ShowcaseProofs.D

/-- Every derivative of order below `n` of the `n`th power vanishes at a zero
of the original function, provided that the original function is smooth to the given order. -/
theorem iteratedDeriv_pow_eq_zero_of_lt {f : ℝ → ℝ} {x : ℝ} {r n : ℕ}
    (hf : ContDiffAt ℝ r f x) (hx : f x = 0) (hr : r < n) :
    iteratedDeriv r (fun y => f y ^ n) x = 0 := by
  induction n generalizing r with
  | zero => omega
  | succ n ih =>
    have hpow : (fun y => f y ^ (n + 1)) = fun y => f y * f y ^ n := by
      funext y
      exact pow_succ' (f y) n
    rw [hpow, iteratedDeriv_fun_mul hf (hf.pow n)]
    apply Finset.sum_eq_zero
    intro i hi
    by_cases hzero : i = 0
    · simp [hzero, iteratedDeriv_zero, hx]
    · have hir := Finset.mem_range.mp hi
      have hlt : r - i < n := by omega
      have hdiff : ContDiffAt ℝ (↑(r - i) : ℕ∞) f x :=
        hf.of_le (by exact_mod_cast Nat.sub_le r i)
      rw [ih hdiff hlt, mul_zero]

end ShowcaseProofs.D
