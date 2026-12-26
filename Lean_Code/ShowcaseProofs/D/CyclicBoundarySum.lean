module

public import Lean_Code.ShowcaseProofs.D.CyclicBoundaryMatrix

@[expose] public section

/-! The exponentially summable bounds for the cyclic wraparound matrices. -/

noncomputable section

open Finset
open scoped ENNReal

namespace ShowcaseProofs.D

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {N : ℕ} [NeZero N]

/-- The absolute matrix of a wraparound block, applied to the absolute
values of the input coordinates. -/
def cyclicBoundaryAbs (θ : ℝ) (b : ℤ) (m t : ℕ) (v : FiniteLp (ZMod N) ℝ p) :
    FiniteLp (ZMod N) ℝ p :=
  ⟨fun x => ∑ y, |cyclicBoundaryEntry θ b m t x y * v y|, Memℓp.all _⟩

/-- A wraparound block acting on the coefficient vector. -/
def cyclicBoundaryApply (θ : ℝ) (b : ℤ) (m t : ℕ) (v : FiniteLp (ZMod N) ℝ p) :
    FiniteLp (ZMod N) ℝ p :=
  ⟨fun x => ∑ y, cyclicBoundaryEntry θ b m t x y * v y, Memℓp.all _⟩

theorem norm_cyclicBoundaryApply_le (hp : 0 < p.toReal) (θ : ℝ) (b : ℤ) (m t : ℕ)
    (v : FiniteLp (ZMod N) ℝ p) :
    ‖cyclicBoundaryApply θ b m t v‖ ≤ ‖cyclicBoundaryAbs θ b m t v‖ := by
  refine lp.norm_mono (p := p) (fun hz => hp.ne' (by rw [hz, ENNReal.toReal_zero])) ?_
  intro x
  change ‖∑ y, cyclicBoundaryEntry θ b m t x y * v y‖ ≤
    ‖∑ y, |cyclicBoundaryEntry θ b m t x y * v y|‖
  have hnonneg : 0 ≤ ∑ y, |cyclicBoundaryEntry θ b m t x y * v y| :=
    sum_nonneg fun _ _ => abs_nonneg _
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hnonneg]
  exact abs_sum_le_sum_abs _ _

theorem cyclicBoundaryAbs_bound {q θ : ℝ} (hpq : p.toReal.HolderConjugate q)
    (hθ : 0 < θ) (hθp : θ < 1 / p.toReal) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) [NeZero N] (b : ℤ) (m t : ℕ)
      (v : FiniteLp (ZMod N) ℝ p),
      ‖cyclicBoundaryAbs θ b m t v‖ ≤ C * Real.exp (1 - (m : ℝ)) * ‖v‖ := by
  obtain ⟨K, hK, hk⟩ := cyclicBoundary_rpow_bound hpq hθ hθp
  let C := K ^ (1 / p.toReal)
  have hC : 0 ≤ C := Real.rpow_nonneg hK _
  refine ⟨C, hC, ?_⟩
  intro N _ b m t v
  refine (Real.rpow_le_rpow_iff (norm_nonneg _) (by positivity) hpq.pos).mp ?_
  rw [Real.mul_rpow (by positivity) (norm_nonneg _),
    Real.mul_rpow hC (Real.exp_nonneg _)]
  have he : C ^ p.toReal = K := by
    dsimp [C]
    rw [← Real.rpow_mul hK, one_div_mul_cancel hpq.pos.ne', Real.rpow_one]
  rw [he, lp.norm_rpow_eq_tsum hpq.pos, lp.norm_rpow_eq_tsum hpq.pos,
    tsum_fintype, tsum_fintype]
  have hcoord (x : ZMod N) :
      ‖cyclicBoundaryAbs θ b m t v x‖ = ∑ y, |cyclicBoundaryEntry θ b m t x y * v y| := by
    change ‖∑ y, |cyclicBoundaryEntry θ b m t x y * v y|‖ = _
    exact Real.norm_of_nonneg (sum_nonneg fun _ _ => abs_nonneg _)
  simp only [hcoord, Real.norm_eq_abs]
  exact hk N b m t v

theorem summable_wraparound_weights :
    Summable (fun m : ℕ => ((m : ℝ) + 1) * Real.exp (1 - (m : ℝ))) := by
  have he : ‖Real.exp (-1)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _), Real.exp_lt_one_iff]
    norm_num
  have hs := (summable_choose_mul_geometric_of_norm_lt_one 1 he).mul_left (Real.exp 1)
  apply hs.congr
  intro n
  rw [Nat.choose_one_right, Nat.cast_add, Nat.cast_one, ← Real.exp_nat_mul, mul_left_comm,
    ← Real.exp_add, show 1 + (n : ℝ) * (-1) = 1 - (n : ℝ) by ring]

/-- The signed sum of all admissible copies of one boundary has a
uniform operator bound. -/
theorem cyclicBoundarySeries_bound {q θ : ℝ} (hpq : p.toReal.HolderConjugate q)
    (hθ : 0 < θ) (hθp : θ < 1 / p.toReal) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) [NeZero N] (b : ℤ)
      (v : FiniteLp (ZMod N) ℝ p),
      Summable (fun m => ‖∑ t ∈ range (m + 1), cyclicBoundaryApply θ b m t v‖) ∧
      ‖∑' m, ∑ t ∈ range (m + 1), cyclicBoundaryApply θ b m t v‖ ≤ C * ‖v‖ := by
  obtain ⟨C₀, hC₀, hbound⟩ := cyclicBoundaryAbs_bound hpq hθ hθp
  let w (m : ℕ) := ((m : ℝ) + 1) * Real.exp (1 - (m : ℝ))
  have hs : Summable w := summable_wraparound_weights
  have hw (m : ℕ) : 0 ≤ w m := by dsimp [w]; positivity
  refine ⟨C₀ * ∑' m, w m, mul_nonneg hC₀ (tsum_nonneg hw), ?_⟩
  intro N _ b v
  have hm (m : ℕ) : ‖∑ t ∈ range (m + 1), cyclicBoundaryApply θ b m t v‖ ≤
      C₀ * w m * ‖v‖ := by
    calc
      _ ≤ ∑ t ∈ range (m + 1), ‖cyclicBoundaryApply θ b m t v‖ := norm_sum_le _ _
      _ ≤ ∑ _t ∈ range (m + 1), C₀ * Real.exp (1 - (m : ℝ)) * ‖v‖ :=
        sum_le_sum fun t _ => (norm_cyclicBoundaryApply_le hpq.pos θ b m t v).trans
          (hbound N b m t v)
      _ = _ := by
        simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, w]
        ring
  have hs' : Summable (fun m => C₀ * w m * ‖v‖) := (hs.mul_left C₀).mul_right _
  have hf := hs'.of_nonneg_of_le (fun m => norm_nonneg _) hm
  refine ⟨hf, (norm_tsum_le_tsum_norm hf).trans ?_⟩
  exact (hf.tsum_le_tsum hm hs').trans_eq (by rw [tsum_mul_right, tsum_mul_left])

end ShowcaseProofs.D
