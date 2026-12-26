module

public import Lean_Code.ShowcaseProofs.D.WeightedChainRule
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

/-! Mixed differentiation of a smooth function of a sum of one-coordinate
functions, as used for the reciprocal symbol in ft:cycsym. -/

noncomputable section
open Finset

namespace ShowcaseProofs.D

/-- Iterate the real derivative along the successive coordinates. -/
def mixedAxisDeriv : (k : ℕ) → (Fin k → ℕ) →
    ((Fin k → ℝ) → ℝ) → (Fin k → ℝ) → ℝ
  | 0, _, F, v => F v
  | k + 1, r, F, v => iteratedDeriv (r 0)
      (fun u => mixedAxisDeriv k (fun i => r i.succ) (fun w => F (Fin.cons u w))
        (fun i => v i.succ)) (v 0)

private theorem contDiff_iteratedDeriv_of_all {g : ℝ → ℝ} (hg : ∀ n : ℕ, ContDiff ℝ n g)
    (m n : ℕ) : ContDiff ℝ n (iteratedDeriv m g) := by
  induction m generalizing g with
  | zero => exact hg n
  | succ m ih =>
    rw [iteratedDeriv_succ']
    apply ih
    intro j
    have h : ContDiff ℝ ((j : WithTop ℕ∞) + 1) g := by exact_mod_cast hg (j + 1)
    exact (contDiff_succ_iff_deriv.mp h).2.2

private theorem iteratedDeriv_iterated (m n : ℕ) (g : ℝ → ℝ) :
    iteratedDeriv m (iteratedDeriv n g) = iteratedDeriv (m + n) g := by
  simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]

/-- The mixed chain rule separates the derivative factors for each
coordinate. The derivative of the outer map has the total number of parts. -/
theorem mixedAxisDeriv_sum_comp (k : ℕ) (r : Fin k → ℕ) (g : ℝ → ℝ)
    (hg : ∀ n : ℕ, ContDiff ℝ n g) (f : Fin k → ℝ → ℝ)
    (hf : ∀ i (n : ℕ), ContDiff ℝ n (f i)) (a : ℝ) (v : Fin k → ℝ) :
    mixedAxisDeriv k r (fun x => g (a + ∑ i, f i (x i))) v =
      ∑ σ : (i : Fin k) → OrderedFinpartition (r i),
        iteratedDeriv (∑ i, (σ i).length) g (a + ∑ i, f i (v i)) *
          ∏ i, ∏ j, iteratedDeriv ((σ i).partSize j) (f i) (v i) := by
  classical
  induction k generalizing a with
  | zero => simp [mixedAxisDeriv, iteratedDeriv_zero]
  | succ k ih =>
    let Part := (i : Fin k) → OrderedFinpartition (r i.succ)
    let m (σ : Part) := ∑ i, (σ i).length
    let Q (σ : Part) := ∏ i, ∏ j, iteratedDeriv ((σ i).partSize j) (f i.succ) (v i.succ)
    let b := a + ∑ i : Fin k, f i.succ (v i.succ)
    let G (σ : Part) (u : ℝ) := iteratedDeriv (m σ) g (b + f 0 u) * Q σ
    have he (u : ℝ) :
        mixedAxisDeriv k (fun i => r i.succ)
            (fun w : Fin k → ℝ => g (a + ∑ i, f i (Fin.cons (α := fun _ => ℝ) u w i))) (fun i => v i.succ) =
          ∑ σ, G σ u := by
      have hi := ih (fun i => r i.succ) (fun i => f i.succ) (fun i => hf i.succ)
        (a + f 0 u) (fun i => v i.succ)
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, ← add_assoc]
      rw [hi]
      apply sum_congr rfl
      intro σ _
      dsimp only [G, b, Q, m]
      rw [add_right_comm a (f 0 u)]
    change iteratedDeriv (r 0) _ (v 0) = _
    rw [show (fun u : ℝ => mixedAxisDeriv k (fun i => r i.succ)
        (fun w : Fin k → ℝ => g (a + ∑ i, f i (Fin.cons (α := fun _ => ℝ) u w i))) (fun i => v i.succ)) =
        (fun u => ∑ σ, G σ u) from funext he]
    have hG (σ : Part) : ContDiff ℝ (r 0) (G σ) := by
      have hh : ContDiff ℝ (r 0) (fun u => b + f 0 u) := contDiff_const.add (hf 0 (r 0))
      exact ((contDiff_iteratedDeriv_of_all hg (m σ) (r 0)).comp hh).mul contDiff_const
    rw [iteratedDeriv_fun_sum (fun σ _ => (hG σ).contDiffAt)]
    have hentry (σ : Part) :
        iteratedDeriv (r 0) (G σ) (v 0) =
          ∑ τ : OrderedFinpartition (r 0),
            iteratedDeriv (τ.length + m σ) g (b + f 0 (v 0)) *
              ((∏ j, iteratedDeriv (τ.partSize j) (f 0) (v 0)) * Q σ) := by
      let U (y : ℝ) := iteratedDeriv (m σ) g (b + y)
      change iteratedDeriv (r 0) (fun u => (U ∘ f 0) u * Q σ) (v 0) = _
      rw [iteratedDeriv_mul_const_field]
      have hU : ContDiff ℝ (r 0) U :=
        (contDiff_iteratedDeriv_of_all hg (m σ) (r 0)).comp (contDiff_const.add contDiff_id)
      rw [iteratedDeriv_comp_eq_sum_orderedFinpartition hU.contDiffAt (hf 0 (r 0)).contDiffAt
          (by exact le_rfl), sum_mul]
      apply sum_congr rfl
      intro τ _
      dsimp only [U]
      rw [iteratedDeriv_comp_const_add, iteratedDeriv_iterated]
      ring
    simp_rw [hentry]
    rw [sum_comm, ← (Fin.consEquiv (fun i : Fin (k + 1) => OrderedFinpartition (r i))).sum_comp,
      Fintype.sum_prod_type]
    apply sum_congr rfl
    intro τ _
    apply sum_congr rfl
    intro σ _
    simp only [Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
    dsimp only [b, m, Q]
    rw [show a + (f 0 (v 0) + ∑ i : Fin k, f i.succ (v i.succ)) =
      a + (∑ i : Fin k, f i.succ (v i.succ)) + f 0 (v 0) by ring]
    rfl

/-- Weighting by the powers of the coordinates distributes over the chain
rule terms because the sizes of the parts add to the derivative order. -/
theorem weighted_mixedAxisDeriv_sum_comp (k : ℕ) (r : Fin k → ℕ) (g : ℝ → ℝ)
    (hg : ∀ n : ℕ, ContDiff ℝ n g) (f : Fin k → ℝ → ℝ)
    (hf : ∀ i (n : ℕ), ContDiff ℝ n (f i)) (a : ℝ) (v : Fin k → ℝ)
    (A : ℕ → ℝ) (B : Fin k → ℕ → ℝ)
    (hA : ∀ n, ‖iteratedDeriv n g (a + ∑ i, f i (v i))‖ ≤ A n)
    (hB : ∀ i n, 0 < n → |v i| ^ n * ‖iteratedDeriv n (f i) (v i)‖ ≤ B i n) :
    (∏ i, |v i| ^ r i) * ‖mixedAxisDeriv k r (fun x => g (a + ∑ i, f i (x i))) v‖ ≤
      ∑ σ : (i : Fin k) → OrderedFinpartition (r i),
        A (∑ i, (σ i).length) * ∏ i, ∏ j, B i ((σ i).partSize j) := by
  rw [mixedAxisDeriv_sum_comp k r g hg f hf a v]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (prod_nonneg fun _ _ => by positivity)).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun σ _ => ?_
  simp only [norm_mul, norm_prod]
  have hweight (i : Fin k) : (∏ j, |v i| ^ (σ i).partSize j) = |v i| ^ r i := by
    simpa only [prod_const, card_univ, Fintype.card_fin] using
      (σ i).prod_sigma_eq_prod (fun _ => |v i|)
  calc
    _ = ‖iteratedDeriv (∑ i, (σ i).length) g (a + ∑ i, f i (v i))‖ *
        (∏ i, ∏ j, |v i| ^ (σ i).partSize j * ‖iteratedDeriv ((σ i).partSize j) (f i) (v i)‖) := by
      simp only [prod_mul_distrib, hweight]
      ring
    _ ≤ _ := by
      refine mul_le_mul (hA _) ?_ (prod_nonneg fun _ _ => prod_nonneg fun _ _ => by positivity)
        ((norm_nonneg _).trans (hA _))
      exact prod_le_prod₀ (fun _ _ => prod_nonneg fun _ _ => by positivity) (fun i _ =>
        prod_le_prod₀ (fun _ _ => by positivity) (fun j _ => hB i _ ((σ i).partSize_pos j)))

end ShowcaseProofs.D
