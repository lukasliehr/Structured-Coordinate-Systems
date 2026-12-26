module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! The scalar probability step of the product-sign moment bound in `Showcase-D.tex`. -/

open scoped BigOperators

namespace ShowcaseProofs.D

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]

/-- On a finite uniform probability space, the second and fourth moments control
the probability of exceeding half the mean square. -/
theorem finite_small_ball_probability (X : Ω → ℝ) {s C : ℝ} (hs : 0 < s) (hC : 0 < C)
    (h₂ : (𝔼 i, X i ^ 2) = s ^ 2) (h₄ : (𝔼 i, X i ^ 4) ≤ C * s ^ 4) :
    1 / (4 * C) ≤ 𝔼 i, if s ^ 2 / 2 < X i ^ 2 then (1 : ℝ) else 0 := by
  let I (i : Ω) : ℝ := if s ^ 2 / 2 < X i ^ 2 then 1 else 0
  change 1 / (4 * C) ≤ 𝔼 i, I i
  have hI : 0 ≤ 𝔼 i, I i := by
    apply Finset.expect_nonneg
    intro i _
    simp only [I]
    split <;> norm_num
  have hhalf : s ^ 2 / 2 ≤ 𝔼 i, I i * X i ^ 2 := by
    have hsplit : s ^ 2 ≤ s ^ 2 / 2 + 𝔼 i, I i * X i ^ 2 := by
      calc
        s ^ 2 = 𝔼 i, X i ^ 2 := h₂.symm
        _ ≤ 𝔼 i, (s ^ 2 / 2 + I i * X i ^ 2) := by
          apply Finset.expect_le_expect
          intro i _
          by_cases h : s ^ 2 / 2 < X i ^ 2
          · simp only [I, ite_eq_left h, one_mul]
            linarith [sq_nonneg s]
          · simpa only [I, ite_eq_right h, zero_mul, add_zero] using le_of_not_gt h
        _ = s ^ 2 / 2 + 𝔼 i, I i * X i ^ 2 := by
          rw [Finset.expect_add_distrib, Fintype.expect_const]
    linarith
  have hI₂ : (𝔼 i, I i ^ 2) = 𝔼 i, I i := by
    apply Finset.expect_congr rfl
    intro i _
    simp only [I]
    split <;> norm_num
  have hcs : (𝔼 i, I i * X i ^ 2) ^ 2 ≤ (𝔼 i, I i) * (𝔼 i, X i ^ 4) := by
    have h := Finset.expect_mul_sq_le_sq_mul_sq Finset.univ I (fun i => X i ^ 2)
    simpa only [hI₂, ← pow_mul, show (2 : ℕ) * 2 = 4 by decide] using h
  have hhalf₀ : 0 ≤ s ^ 2 / 2 := by positivity
  have hsq : (s ^ 2 / 2) ^ 2 ≤ (𝔼 i, I i) * (C * s ^ 4) := by
    calc
      (s ^ 2 / 2) ^ 2 ≤ (𝔼 i, I i * X i ^ 2) ^ 2 :=
        (sq_le_sq₀ hhalf₀ (hhalf₀.trans hhalf)).mpr hhalf
      _ ≤ (𝔼 i, I i) * (𝔼 i, X i ^ 4) := hcs
      _ ≤ (𝔼 i, I i) * (C * s ^ 4) := mul_le_mul_of_nonneg_left h₄ hI
  have hcancel : s ^ 4 * (1 / 4) ≤ s ^ 4 * ((𝔼 i, I i) * C) := by
    nlinarith only [hsq]
  apply (div_le_iff₀ (by positivity : 0 < 4 * C)).mpr
  have h := (mul_le_mul_iff_right₀ (by positivity : 0 < s ^ 4)).mp hcancel
  nlinarith only [h]

/-- A lower bound for the positive real moments of a nonnegative random variable
on a finite uniform probability space. Apply it to the absolute value of a signed sum. -/
theorem finite_lower_moment_of_second_fourth (X : Ω → ℝ) (hX : ∀ i, 0 ≤ X i)
    {s C t : ℝ} (hs : 0 ≤ s) (hC : 0 < C) (ht : 0 < t)
    (h₂ : (𝔼 i, X i ^ 2) = s ^ 2) (h₄ : (𝔼 i, X i ^ 4) ≤ C * s ^ 4) :
    s ^ t ≤ (4 * C * (2 : ℝ) ^ (t / 2)) * (𝔼 i, X i ^ t) := by
  rcases hs.eq_or_lt with rfl | hs
  · rw [Real.zero_rpow ht.ne']
    exact mul_nonneg (by positivity)
      (Finset.expect_nonneg (fun i _ => Real.rpow_nonneg (hX i) _))
  have hprob := finite_small_ball_probability X hs hC h₂ h₄
  let a : ℝ := (s ^ 2 / 2) ^ (t / 2)
  have ha : 0 ≤ a := by
    dsimp [a]
    positivity
  have hscale : ((2 : ℕ) : ℝ) * (t / 2) = t := by
    push_cast
    ring
  have hpoint (i : Ω) :
      a * (if s ^ 2 / 2 < X i ^ 2 then (1 : ℝ) else 0) ≤ X i ^ t := by
    by_cases hi : s ^ 2 / 2 < X i ^ 2
    · rw [ite_eq_left hi, mul_one]
      calc
        a ≤ (X i ^ 2) ^ (t / 2) :=
          Real.rpow_le_rpow (by positivity) hi.le (by positivity)
        _ = X i ^ t := by
          rw [← Real.rpow_natCast_mul (hX i), hscale]
    · simpa only [ite_eq_right hi, mul_zero] using Real.rpow_nonneg (hX i) t
  have hmean : a / (4 * C) ≤ 𝔼 i, X i ^ t := by
    calc
      a / (4 * C) = a * (1 / (4 * C)) := (mul_one_div _ _).symm
      _ ≤ a * (𝔼 i, if s ^ 2 / 2 < X i ^ 2 then (1 : ℝ) else 0) :=
        mul_le_mul_of_nonneg_left hprob ha
      _ ≤ 𝔼 i, X i ^ t := by
        rw [Finset.mul_expect Finset.univ _ a]
        exact Finset.expect_le_expect (fun i _ => hpoint i)
  have ha' : a = s ^ t / (2 : ℝ) ^ (t / 2) := by
    dsimp [a]
    rw [Real.div_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast_mul hs.le, hscale]
  rw [ha', div_div] at hmean
  have hbound := (div_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ (t / 2) * (4 * C))).mp hmean
  simpa only [mul_comm ((2 : ℝ) ^ (t / 2)) (4 * C), mul_comm (𝔼 i, X i ^ t)] using hbound

end ShowcaseProofs.D
