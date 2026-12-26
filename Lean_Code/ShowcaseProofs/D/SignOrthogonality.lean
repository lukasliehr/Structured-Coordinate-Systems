module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Basic.Complex.BigOperators

@[expose] public section

/-! Orthogonality of one finite group of signs, as used in `Showcase-D.tex`, `ft:signs`. -/

open scoped BigOperators

namespace ShowcaseProofs.D

variable {ι : Type*}

/-- Real signs represented by Boolean assignments. -/
def boolSign (ω : ι → Bool) (i : ι) : ℝ := if ω i then 1 else -1

private def flipSign [DecidableEq ι] (i : ι) : (ι → Bool) ≃ (ι → Bool) :=
  Function.Involutive.toPerm (fun ω => Function.update ω i (!ω i)) (by
    intro ω
    funext j
    by_cases h : j = i
    · subst j
      simp
    · simp [Function.update_of_ne h])

private theorem boolSign_flip_same [DecidableEq ι] (ω : ι → Bool) (i : ι) :
    boolSign (flipSign i ω) i = -boolSign ω i := by
  change boolSign (Function.update ω i (!ω i)) i = -boolSign ω i
  cases h : ω i <;> simp [boolSign, h]

private theorem boolSign_flip_other [DecidableEq ι] (ω : ι → Bool) {i j : ι} (h : j ≠ i) :
    boolSign (flipSign i ω) j = boolSign ω j := by
  change boolSign (Function.update ω i (!ω i)) j = boolSign ω j
  simp [boolSign, Function.update_of_ne h]

variable [Fintype ι] [DecidableEq ι]

/-- Flipping the first sign cancels the product average at distinct coordinates. -/
theorem expect_boolSign_mul (i j : ι) :
    (𝔼 ω : ι → Bool, boolSign ω i * boolSign ω j) = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl, ← Fintype.expect_const (ι := ι → Bool) (1 : ℝ)]
    apply Finset.expect_congr rfl
    intro ω _
    cases hx : ω i <;> simp [boolSign, hx]
  · rw [ite_eq_right h]
    let f (ω : ι → Bool) := boolSign ω i * boolSign ω j
    have hflip : (𝔼 ω, f ω) = 𝔼 ω, -f ω := by
      apply Fintype.expect_equiv (flipSign i)
      intro ω
      simp only [f, boolSign_flip_same, boolSign_flip_other ω (fun hj => h hj.symm),
        neg_mul, neg_neg]
    rw [Finset.expect_neg_distrib] at hflip
    change (𝔼 ω, f ω) = 0
    linarith only [hflip]

/-- Squaring and averaging a signed real sum preserves the squared coefficient norm. -/
theorem expect_real_signed_sum_sq (a : ι → ℝ) :
    (𝔼 ω : ι → Bool, (∑ i, boolSign ω i * a i) ^ 2) = ∑ i, a i ^ 2 := by
  calc
    _ = 𝔼 ω : ι → Bool, ∑ i, ∑ j, (a i * a j) * (boolSign ω i * boolSign ω j) := by
      apply Finset.expect_congr rfl
      intro ω _
      simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = ∑ i, ∑ j, (a i * a j) * (if i = j then (1 : ℝ) else 0) := by
      simp only [Finset.expect_sum_comm, ← Finset.mul_expect, expect_boolSign_mul]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      simp [mul_ite, pow_two]

/-- The squared norm of a signed complex sum has mean equal to the sum of the
squared coefficient norms over all Boolean sign assignments. -/
theorem expect_complex_signed_sum_norm_sq (a : ι → ℂ) :
    (𝔼 ω : ι → Bool, ‖∑ i, (boolSign ω i : ℂ) * a i‖ ^ 2) =
      ∑ i, ‖a i‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, ← pow_two,
    Complex.re_sum, Complex.im_sum, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
    Finset.expect_add_distrib, expect_real_signed_sum_sq, Finset.sum_add_distrib]

end ShowcaseProofs.D
