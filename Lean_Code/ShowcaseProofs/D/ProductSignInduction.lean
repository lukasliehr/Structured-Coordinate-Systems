module

public import Lean_Code.ShowcaseProofs.D.SignFourthMoment

@[expose] public section

/-! The fourth moment step that adds one sign group in `Showcase-D.tex`, `ft:signs`. -/

open scoped BigOperators

namespace ShowcaseProofs.D

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι]

private theorem expect_sum_sq_le_of_coordinate_sq (X : ι → Ω → ℝ) (s : ι → ℝ) {C : ℝ}
    (hX : ∀ i ω, 0 ≤ X i ω) (hs : ∀ i, 0 ≤ s i) (hC : 0 ≤ C)
    (hmoment : ∀ i, (𝔼 ω, X i ω ^ 2) ≤ C * s i ^ 2) :
    (𝔼 ω, (∑ i, X i ω) ^ 2) ≤ C * (∑ i, s i) ^ 2 := by
  have hcross (i j : ι) : (𝔼 ω, X i ω * X j ω) ≤ C * s i * s j := by
    have hcross₀ : 0 ≤ 𝔼 ω, X i ω * X j ω :=
      Finset.expect_nonneg (fun ω _ => mul_nonneg (hX i ω) (hX j ω))
    have hbound₀ : 0 ≤ C * s i * s j := mul_nonneg (mul_nonneg hC (hs i)) (hs j)
    apply (sq_le_sq₀ hcross₀ hbound₀).mp
    calc
      _ ≤ (𝔼 ω, X i ω ^ 2) * (𝔼 ω, X j ω ^ 2) :=
        Finset.expect_mul_sq_le_sq_mul_sq Finset.univ (X i) (X j)
      _ ≤ (C * s i ^ 2) * (C * s j ^ 2) :=
        mul_le_mul (hmoment i) (hmoment j)
          (Finset.expect_nonneg (fun _ _ => sq_nonneg _)) (by positivity)
      _ = (C * s i * s j) ^ 2 := by ring
  calc
    _ = ∑ i, ∑ j, 𝔼 ω, X i ω * X j ω := by
      simp only [pow_two, Finset.mul_sum, Finset.expect_sum_comm, mul_comm]
    _ ≤ ∑ i, ∑ j, C * s i * s j :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hcross i j))
    _ = _ := by
      simp only [← Finset.mul_sum, ← Finset.sum_mul, pow_two, mul_assoc]

/-- Averaging over a new sign group multiplies the fourth moment bound by three.
The original probability space and the Boolean assignments are averaged independently. -/
theorem expect_product_signed_sum_norm_fourth_le [DecidableEq ι]
    (Z : ι → Ω → ℂ) (s : ι → ℝ) {C : ℝ} (hs : ∀ i, 0 ≤ s i) (hC : 0 ≤ C)
    (hmoment : ∀ i, (𝔼 ω, ‖Z i ω‖ ^ 4) ≤ C * s i ^ 2) :
    (𝔼 x : Ω × (ι → Bool), ‖∑ i, (boolSign x.2 i : ℂ) * Z i x.1‖ ^ 4) ≤
      3 * C * (∑ i, s i) ^ 2 := by
  have hsum : (𝔼 ω, (∑ i, ‖Z i ω‖ ^ 2) ^ 2) ≤ C * (∑ i, s i) ^ 2 := by
    apply expect_sum_sq_le_of_coordinate_sq (fun i ω => ‖Z i ω‖ ^ 2) s
      (fun _ _ => sq_nonneg _) hs hC
    intro i
    have hpow : (𝔼 ω, (‖Z i ω‖ ^ 2) ^ 2) = 𝔼 ω, ‖Z i ω‖ ^ 4 := by
      apply Finset.expect_congr rfl
      intro ω _
      ring
    exact hpow ▸ hmoment i
  calc
    _ = 𝔼 ω : Ω, 𝔼 ε : ι → Bool, ‖∑ i, (boolSign ε i : ℂ) * Z i ω‖ ^ 4 := by
      simpa only [Finset.univ_product_univ] using
        Finset.expect_product' Finset.univ Finset.univ
          (fun (ω : Ω) (ε : ι → Bool) => ‖∑ i, (boolSign ε i : ℂ) * Z i ω‖ ^ 4)
    _ ≤ 𝔼 ω : Ω, 3 * (∑ i, ‖Z i ω‖ ^ 2) ^ 2 :=
      Finset.expect_le_expect (fun ω _ => expect_complex_signed_sum_norm_fourth_le (fun i => Z i ω))
    _ = 3 * (𝔼 ω, (∑ i, ‖Z i ω‖ ^ 2) ^ 2) := by
      rw [Finset.mul_expect]
    _ ≤ 3 * C * (∑ i, s i) ^ 2 := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hsum (by norm_num)

end ShowcaseProofs.D
