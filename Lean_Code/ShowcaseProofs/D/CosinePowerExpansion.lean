module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

/-! The finite Fourier expansion of an even cosine power in `Showcase-D.tex`, `lem:acxi(b)`. -/

open scoped BigOperators

namespace ShowcaseProofs.D

/-- The complex exponential expansion of the even power of a real cosine.
The frequency difference is an integer, so negative frequencies are included. -/
theorem cosine_even_pow_expansion (x : ℝ) (s : ℕ) :
    (Real.cos x : ℂ) ^ (2 * s) =
      (∑ j ∈ Finset.range (2 * s + 1),
        ((2 * s).choose j : ℂ) *
          Complex.exp (2 * Complex.I * (((s : ℤ) - (j : ℤ) : ℤ) : ℂ) * (x : ℂ))) /
        (4 : ℂ) ^ s := by
  have hfour : (2 : ℂ) ^ (2 * s) = (4 : ℂ) ^ s := by
    rw [pow_mul]
    norm_num
  rw [Complex.ofReal_cos, Complex.cos, add_comm, div_pow, hfour, add_pow]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hjle : j ≤ 2 * s := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hfrequency :
      (j : ℂ) * (-(x : ℂ) * Complex.I) + ((2 * s - j : ℕ) : ℂ) * ((x : ℂ) * Complex.I) =
        2 * Complex.I * (((s : ℤ) - (j : ℤ) : ℤ) : ℂ) * (x : ℂ) := by
    push_cast [Nat.cast_sub hjle]
    ring
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, hfrequency, mul_comm]

end ShowcaseProofs.D
