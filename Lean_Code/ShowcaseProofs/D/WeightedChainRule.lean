module

public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno

@[expose] public section

/-! Weighted one-variable chain rule for the smooth multiplier symbols. -/

noncomputable section
open Finset

namespace ShowcaseProofs.D

theorem weighted_iteratedDeriv_comp_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) {f : ℝ → ℝ} {g : ℝ → E} {x a : ℝ} (ha : 0 ≤ a)
    (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g (f x))
    (A B : ℕ → ℝ) (hA : ∀ j ≤ n, ‖iteratedDeriv j g (f x)‖ ≤ A j)
    (hB : ∀ j, 0 < j → j ≤ n → a ^ j * ‖iteratedDeriv j f x‖ ≤ B j) :
    a ^ n * ‖iteratedDeriv n (g ∘ f) x‖ ≤
      ∑ c : OrderedFinpartition n, A c.length * ∏ j, B (c.partSize j) := by
  rw [iteratedDeriv_scomp_eq_sum_orderedFinpartition hg hf (by rfl)]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg ha _)).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun c _ => ?_
  rw [norm_smul, norm_prod]
  have hprod : (∏ j : Fin c.length, a ^ c.partSize j) = a ^ n := by
    simpa only [prod_const, card_univ, Fintype.card_fin] using c.prod_sigma_eq_prod (fun _ => a)
  rw [← hprod]
  calc
    _ = ‖iteratedDeriv c.length g (f x)‖ *
        (∏ j, a ^ c.partSize j * ‖iteratedDeriv (c.partSize j) f x‖) := by
      rw [prod_mul_distrib]
      ring
    _ ≤ _ := by
      refine mul_le_mul (hA _ c.length_le) ?_ (prod_nonneg fun _ _ => by positivity)
        ((norm_nonneg _).trans (hA _ c.length_le))
      exact prod_le_prod₀ (fun _ _ => by positivity)
        (fun j _ => hB _ (c.partSize_pos j) (c.partSize_le j))

end ShowcaseProofs.D
