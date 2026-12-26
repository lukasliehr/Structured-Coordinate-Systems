module

public import Lean_Code.ShowcaseProofs.D.ProductSignInduction
public import Lean_Code.ShowcaseProofs.D.ProductSignMoment
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-! Lower moments of rectangular product signs in `Showcase-D.tex`, `ft:signs`. -/

open scoped BigOperators

namespace ShowcaseProofs.D

variable {k : ℕ} {L : Fin k → Type*}

/-- A rectangular signed sum with one Boolean sign group for each axis. -/
def rectangularSignedSum [∀ i, Fintype (L i)]
    (a : (∀ i, L i) → ℂ) (ω : ∀ i, L i → Bool) : ℂ :=
  ∑ j, a j * ∏ i, (boolSign (ω i) (j i) : ℂ)

private theorem sum_rectangle_cons {L : Fin (k + 1) → Type*} [∀ i, Fintype (L i)]
    {M : Type*} [AddCommMonoid M] (f : (∀ i, L i) → M) :
    (∑ j, f j) = ∑ l : L 0, ∑ j : (∀ i : Fin k, L i.succ), f (Fin.cons l j) := by
  rw [← (Fin.consEquiv L).sum_comp f, Fintype.sum_prod_type]
  rfl

private theorem rectangularSignedSum_cons {L : Fin (k + 1) → Type*} [∀ i, Fintype (L i)]
    (a : (∀ i, L i) → ℂ) (ε : L 0 → Bool) (ω : ∀ i : Fin k, L i.succ → Bool) :
    rectangularSignedSum a (Fin.cons ε ω) =
      ∑ l : L 0, (boolSign ε l : ℂ) * rectangularSignedSum (fun j => a (Fin.cons l j)) ω := by
  rw [rectangularSignedSum, sum_rectangle_cons]
  apply Finset.sum_congr rfl
  intro l _
  rw [rectangularSignedSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  ring

private theorem expect_rectangularSignedSum_cons {L : Fin (k + 1) → Type*}
    [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)] (a : (∀ i, L i) → ℂ) (m : ℕ) :
    (𝔼 ω : (∀ i, L i → Bool), ‖rectangularSignedSum a ω‖ ^ m) =
      𝔼 x : (∀ i : Fin k, L i.succ → Bool) × (L 0 → Bool),
        ‖∑ l : L 0, (boolSign x.2 l : ℂ) *
          rectangularSignedSum (fun j => a (Fin.cons l j)) x.1‖ ^ m := by
  symm
  apply Fintype.expect_equiv ((Equiv.prodComm _ _).trans (Fin.consEquiv (fun i => L i → Bool)))
  intro x
  change _ = ‖rectangularSignedSum a (Fin.cons x.2 x.1)‖ ^ m
  rw [rectangularSignedSum_cons]

private theorem expect_product_signed_sum_norm_sq {Ω ι : Type*}
    [Fintype Ω] [Fintype ι] [DecidableEq ι] (Z : ι → Ω → ℂ) :
    (𝔼 x : Ω × (ι → Bool), ‖∑ i, (boolSign x.2 i : ℂ) * Z i x.1‖ ^ 2) =
      ∑ i, 𝔼 ω, ‖Z i ω‖ ^ 2 := by
  calc
    _ = 𝔼 ω : Ω, 𝔼 ε : ι → Bool, ‖∑ i, (boolSign ε i : ℂ) * Z i ω‖ ^ 2 := by
      simpa only [Finset.univ_product_univ] using
        Finset.expect_product' Finset.univ Finset.univ
          (fun (ω : Ω) (ε : ι → Bool) => ‖∑ i, (boolSign ε i : ℂ) * Z i ω‖ ^ 2)
    _ = 𝔼 ω : Ω, ∑ i, ‖Z i ω‖ ^ 2 := by
      apply Finset.expect_congr rfl
      intro ω _
      exact expect_complex_signed_sum_norm_sq (fun i => Z i ω)
    _ = _ := Finset.expect_sum_comm _ _ _

/-- The second and fourth moment bounds on a heterogeneous finite rectangle. -/
theorem rectangular_signed_sum_second_fourth (L : Fin k → Type*)
    [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)] (a : (∀ i, L i) → ℂ) :
    ((𝔼 ω : (∀ i, L i → Bool), ‖rectangularSignedSum a ω‖ ^ 2) = ∑ j, ‖a j‖ ^ 2) ∧
    ((𝔼 ω : (∀ i, L i → Bool), ‖rectangularSignedSum a ω‖ ^ 4) ≤
      (3 : ℝ) ^ k * (∑ j, ‖a j‖ ^ 2) ^ 2) := by
  induction k with
  | zero =>
    let j₀ : ∀ i, L i := fun i => i.elim0
    have ha (j : ∀ i, L i) : a j = a j₀ := congrArg a (Subsingleton.elim _ _)
    have hsum (ω : ∀ i, L i → Bool) : rectangularSignedSum a ω = a j₀ := by
      simp [rectangularSignedSum, ha]
    simp only [hsum, Fintype.expect_const, ha, Finset.sum_const, Finset.card_univ,
      Fintype.card_unique, one_nsmul, pow_zero, one_mul]
    constructor
    · trivial
    · ring_nf
      exact le_rfl
  | succ k ih =>
    let Z (l : L 0) (ω : ∀ i : Fin k, L i.succ → Bool) :=
      rectangularSignedSum (fun j => a (Fin.cons l j)) ω
    let s (l : L 0) : ℝ := ∑ j : (∀ i : Fin k, L i.succ), ‖a (Fin.cons l j)‖ ^ 2
    have hsplit : (∑ j, ‖a j‖ ^ 2) = ∑ l, s l := sum_rectangle_cons _
    constructor
    · rw [expect_rectangularSignedSum_cons, hsplit]
      change (𝔼 x : (∀ i : Fin k, L i.succ → Bool) × (L 0 → Bool),
        ‖∑ l, (boolSign x.2 l : ℂ) * Z l x.1‖ ^ 2) = ∑ l, s l
      rw [expect_product_signed_sum_norm_sq]
      apply Finset.sum_congr rfl
      intro l _
      exact (ih (fun i => L i.succ) (fun j => a (Fin.cons l j))).1
    · rw [expect_rectangularSignedSum_cons, hsplit]
      change (𝔼 x : (∀ i : Fin k, L i.succ → Bool) × (L 0 → Bool),
        ‖∑ l, (boolSign x.2 l : ℂ) * Z l x.1‖ ^ 4) ≤ (3 : ℝ) ^ (k + 1) * (∑ l, s l) ^ 2
      rw [pow_succ']
      exact expect_product_signed_sum_norm_fourth_le Z s
        (fun _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)
        (fun l => (ih (fun i => L i.succ) (fun j => a (Fin.cons l j))).2)

/-- For every positive exponent, the lower moment bound for product signs holds
with the explicit constant `4 * 3^k * 2^(t/2)`. -/
theorem rectangular_product_sign_lower_moment [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)]
    (a : (∀ i, L i) → ℂ) {t : ℝ} (ht : 0 < t) :
    (∑ j, ‖a j‖ ^ 2) ^ (t / 2) ≤ (4 * (3 : ℝ) ^ k * (2 : ℝ) ^ (t / 2)) *
      (𝔼 ω : (∀ i, L i → Bool), ‖rectangularSignedSum a ω‖ ^ t) := by
  let S := ∑ j, ‖a j‖ ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hsq : (Real.sqrt S) ^ 2 = S := Real.sq_sqrt hS
  have hfour : (Real.sqrt S) ^ 4 = S ^ 2 := by
    calc
      _ = ((Real.sqrt S) ^ 2) ^ 2 := by ring
      _ = _ := by rw [hsq]
  obtain ⟨h₂, h₄⟩ := rectangular_signed_sum_second_fourth L a
  have h := finite_lower_moment_of_second_fourth
    (fun ω => ‖rectangularSignedSum a ω‖) (fun _ => norm_nonneg _)
    (Real.sqrt_nonneg S) (show 0 < (3 : ℝ) ^ k by positivity) ht
    (hsq.symm ▸ h₂) (hfour.symm ▸ h₄)
  have hrpow : (Real.sqrt S) ^ t = S ^ (t / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hS]
    congr 1
    ring
  rwa [hrpow] at h

end ShowcaseProofs.D
