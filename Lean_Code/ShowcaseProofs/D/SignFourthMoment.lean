module

public import Lean_Code.ShowcaseProofs.D.SignOrthogonality
public import Mathlib.Logic.Equiv.Bool

@[expose] public section

/-! The fourth moment of one sign group in `Showcase-D.tex`, `ft:signs`. -/

open scoped BigOperators

namespace ShowcaseProofs.D

variable {ι : Type*} [DecidableEq ι]

private def flipCoordinate (i : ι) : (ι → Bool) ≃ (ι → Bool) :=
  Equiv.piCongrRight fun j => if j = i then Equiv.boolNot else Equiv.refl Bool

private theorem boolSign_flipCoordinate (ω : ι → Bool) (i j : ι) :
    boolSign (flipCoordinate i ω) j = if j = i then -boolSign ω j else boolSign ω j := by
  by_cases h : j = i
  · subst j
    cases hx : ω i <;> simp [boolSign, flipCoordinate, hx, Equiv.boolNot,
      Equiv.piCongrRight_apply]
  · simp [boolSign, flipCoordinate, h, Equiv.piCongrRight_apply]

variable [Fintype ι]

private theorem expect_eq_zero_of_flip (i : ι) (f : (ι → Bool) → ℝ)
    (h : ∀ ω, f (flipCoordinate i ω) = -f ω) : (𝔼 ω, f ω) = 0 := by
  have heq : (𝔼 ω, f ω) = 𝔼 ω, -f ω :=
    Fintype.expect_equiv (flipCoordinate i) f (fun ω => -f ω) (fun ω => by rw [h, neg_neg])
  rw [Finset.expect_neg_distrib] at heq
  linarith only [heq]

private theorem expect_partial_real_signed_sum_sq (s : Finset ι) (a : ι → ℝ) :
    (𝔼 ω : ι → Bool, (∑ i ∈ s, boolSign ω i * a i) ^ 2) = ∑ i ∈ s, a i ^ 2 := by
  let b i := if i ∈ s then a i else 0
  have hfilter : Finset.univ.filter (fun i => i ∈ s) = s := by
    ext i
    simp
  have hsum (ω : ι → Bool) : (∑ i, boolSign ω i * b i) = ∑ i ∈ s, boolSign ω i * a i := by
    rw [← hfilter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ s <;> simp [b, hi]
  have hsq : (∑ i, b i ^ 2) = ∑ i ∈ s, a i ^ 2 := by
    rw [← hfilter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ s <;> simp [b, hi]
  simpa only [hsum, hsq] using expect_real_signed_sum_sq b

private theorem expect_partial_real_signed_sum_fourth_le (a : ι → ℝ) (s : Finset ι) :
    (𝔼 ω : ι → Bool, (∑ i ∈ s, boolSign ω i * a i) ^ 4) ≤ 3 * (∑ i ∈ s, a i ^ 2) ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    let U (ω : ι → Bool) := boolSign ω i * a i
    let V (ω : ι → Bool) := ∑ j ∈ s, boolSign ω j * a j
    have hU (ω : ι → Bool) : U (flipCoordinate i ω) = -U ω := by
      simp [U, boolSign_flipCoordinate]
    have hV (ω : ι → Bool) : V (flipCoordinate i ω) = V ω := by
      apply Finset.sum_congr rfl
      intro j hj
      have hji : j ≠ i := fun h => hi (h ▸ hj)
      simp [boolSign_flipCoordinate, hji]
    have hU₂ (ω : ι → Bool) : U ω ^ 2 = a i ^ 2 := by
      cases h : ω i <;> simp [U, boolSign, h]
    have hU₄ (ω : ι → Bool) : U ω ^ 4 = a i ^ 4 := by
      calc
        U ω ^ 4 = (U ω ^ 2) ^ 2 := by ring
        _ = (a i ^ 2) ^ 2 := by rw [hU₂]
        _ = a i ^ 4 := by ring
    have hodd₁ : (𝔼 ω, U ω * V ω ^ 3) = 0 :=
      expect_eq_zero_of_flip i _ (fun ω => by simp [hU, hV])
    have hodd₃ : (𝔼 ω, U ω ^ 3 * V ω) = 0 :=
      expect_eq_zero_of_flip i _ (fun ω => by
        rw [hU, hV]
        ring)
    have hV₂ : (𝔼 ω, V ω ^ 2) = ∑ j ∈ s, a j ^ 2 :=
      expect_partial_real_signed_sum_sq s a
    have hmoment :
        (𝔼 ω, (U ω + V ω) ^ 4) =
          (𝔼 ω, V ω ^ 4) + (6 * a i ^ 2) * (∑ j ∈ s, a j ^ 2) + a i ^ 4 := by
      calc
        _ = 𝔼 ω, (V ω ^ 4 + 4 * (U ω * V ω ^ 3) +
            (6 * a i ^ 2) * V ω ^ 2 + 4 * (U ω ^ 3 * V ω) + a i ^ 4) := by
          apply Finset.expect_congr rfl
          intro ω _
          calc
            _ = V ω ^ 4 + 4 * (U ω * V ω ^ 3) +
                (6 * U ω ^ 2) * V ω ^ 2 + 4 * (U ω ^ 3 * V ω) + U ω ^ 4 := by ring
            _ = _ := by rw [hU₂, hU₄]
        _ = _ := by
          simp only [Finset.expect_add_distrib, ← Finset.mul_expect, Fintype.expect_const,
            hodd₁, hodd₃, hV₂, mul_zero, add_zero]
    simp only [Finset.sum_insert hi]
    change (𝔼 ω, (U ω + V ω) ^ 4) ≤ 3 * (a i ^ 2 + ∑ j ∈ s, a j ^ 2) ^ 2
    rw [hmoment]
    change (𝔼 ω, V ω ^ 4) ≤ 3 * (∑ j ∈ s, a j ^ 2) ^ 2 at ih
    nlinarith only [ih, sq_nonneg (a i ^ 2)]

/-- The real fourth moment in one finite sign group is at most three times
the square of the second moment. The signs are uniform Boolean assignments. -/
theorem expect_real_signed_sum_fourth_le (a : ι → ℝ) :
    (𝔼 ω : ι → Bool, (∑ i, boolSign ω i * a i) ^ 4) ≤ 3 * (∑ i, a i ^ 2) ^ 2 :=
  expect_partial_real_signed_sum_fourth_le a Finset.univ

/-- Cauchy–Schwarz on the mixed real and imaginary term preserves the constant three. -/
theorem expect_complex_signed_sum_norm_fourth_le (a : ι → ℂ) :
    (𝔼 ω : ι → Bool, ‖∑ i, (boolSign ω i : ℂ) * a i‖ ^ 4) ≤
      3 * (∑ i, ‖a i‖ ^ 2) ^ 2 := by
  let Z (ω : ι → Bool) := ∑ i, (boolSign ω i : ℂ) * a i
  let X (ω : ι → Bool) := (Z ω).re
  let Y (ω : ι → Bool) := (Z ω).im
  let A := ∑ i, (a i).re ^ 2
  let B := ∑ i, (a i).im ^ 2
  have hA : 0 ≤ A := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hB : 0 ≤ B := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hX : (𝔼 ω, X ω ^ 4) ≤ 3 * A ^ 2 := by
    simpa only [X, Z, A, Complex.re_sum, Complex.re_ofReal_mul] using
      expect_real_signed_sum_fourth_le (fun i => (a i).re)
  have hY : (𝔼 ω, Y ω ^ 4) ≤ 3 * B ^ 2 := by
    simpa only [Y, Z, B, Complex.im_sum, Complex.im_ofReal_mul] using
      expect_real_signed_sum_fourth_le (fun i => (a i).im)
  have hmix : (𝔼 ω, X ω ^ 2 * Y ω ^ 2) ≤ 3 * A * B := by
    have hpow (f : (ι → Bool) → ℝ) : (𝔼 ω, (f ω ^ 2) ^ 2) = 𝔼 ω, f ω ^ 4 := by
      apply Finset.expect_congr rfl
      intro ω _
      ring
    have hcs : (𝔼 ω, X ω ^ 2 * Y ω ^ 2) ^ 2 ≤ (𝔼 ω, X ω ^ 4) * (𝔼 ω, Y ω ^ 4) := by
      rw [← hpow X, ← hpow Y]
      exact Finset.expect_mul_sq_le_sq_mul_sq Finset.univ (fun ω => X ω ^ 2) (fun ω => Y ω ^ 2)
    have hnonneg : 0 ≤ 𝔼 ω, X ω ^ 2 * Y ω ^ 2 :=
      Finset.expect_nonneg (fun _ _ => by positivity)
    apply (sq_le_sq₀ hnonneg (by positivity : 0 ≤ 3 * A * B)).mp
    calc
      _ ≤ (𝔼 ω, X ω ^ 4) * (𝔼 ω, Y ω ^ 4) := hcs
      _ ≤ (3 * A ^ 2) * (3 * B ^ 2) :=
        mul_le_mul hX hY (Finset.expect_nonneg (fun _ _ => by positivity)) (by positivity)
      _ = (3 * A * B) ^ 2 := by ring
  have hcoeff : (∑ i, ‖a i‖ ^ 2) = A + B := by
    simp only [A, B, Complex.sq_norm, Complex.normSq_apply, ← pow_two, Finset.sum_add_distrib]
  change (𝔼 ω, ‖Z ω‖ ^ 4) ≤ 3 * (∑ i, ‖a i‖ ^ 2) ^ 2
  rw [hcoeff]
  calc
    _ = 𝔼 ω, (X ω ^ 4 + 2 * (X ω ^ 2 * Y ω ^ 2) + Y ω ^ 4) := by
      apply Finset.expect_congr rfl
      intro ω _
      calc
        ‖Z ω‖ ^ 4 = (‖Z ω‖ ^ 2) ^ 2 := by ring
        _ = _ := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          dsimp [X, Y]
          ring
    _ = (𝔼 ω, X ω ^ 4) + 2 * (𝔼 ω, X ω ^ 2 * Y ω ^ 2) + (𝔼 ω, Y ω ^ 4) := by
      simp only [Finset.expect_add_distrib, ← Finset.mul_expect]
    _ ≤ 3 * (A + B) ^ 2 := by nlinarith only [hX, hY, hmix]

end ShowcaseProofs.D
