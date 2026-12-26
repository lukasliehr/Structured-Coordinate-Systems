module

public import Lean_Code.ShowcaseProofs.D.TupleFactorEstimate

@[expose] public section

/-! Counting norms of finite arrays and tensor estimates in their norm form. -/

noncomputable section
open Finset Matrix
open scoped ENNReal

namespace ShowcaseProofs.D

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

def countingArray {K : Type*} [Finite K] (v : K → ℝ) : FiniteLp K ℝ p :=
  ⟨v, Memℓp.all _⟩

theorem countingArray_norm_power (hp : 0 < p.toReal) {K : Type*} [Fintype K] (v : K → ℝ) :
    ‖countingArray (p := p) v‖ ^ p.toReal = ∑ k, |v k| ^ p.toReal := by
  rw [lp.norm_rpow_eq_tsum hp, tsum_fintype]
  rfl

theorem countingArray_tensor_norm (hp : 0 < p.toReal) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : ι → Type*} [∀ i, Fintype (K i)] (v : ∀ i, K i → ℝ) :
    ‖countingArray (p := p) (fun x : ∀ i,K i => ∏ i, v i (x i))‖ = ∏ i, ‖countingArray (p := p) (v i)‖ := by
  apply (Real.strictMonoOn_rpow_Ici_of_exponent_pos hp).injOn (norm_nonneg _) (prod_nonneg fun _ _ => norm_nonneg _)
  dsimp only
  rw [countingArray_norm_power hp, ← Real.finsetProd_rpow _ _ (fun _ _ => norm_nonneg _) _]
  simp only [countingArray_norm_power hp, Fintype.prod_sum, abs_prod]
  apply sum_congr rfl
  intro x _
  exact (Real.finsetProd_rpow _ _ (fun _ _ => abs_nonneg _) _).symm

theorem tupleFactor_norm_replace (hp : 0 < p.toReal) (r : ℕ) {K J H : Fin r → Type*}
    [∀ i, Fintype (K i)] [∀ i, Fintype (J i)] [∀ i, Fintype (H i)]
    (A : ∀ i, Matrix (J i) (K i) ℝ) (B : ∀ i, Matrix (H i) (K i) ℝ)
    (C : Fin r → ℝ) (hC : ∀ i, 0 ≤ C i)
    (h : ∀ i (v : K i → ℝ), ‖countingArray (p := p) ((A i).mulVec v)‖ ≤
      C i * ‖countingArray (p := p) ((B i).mulVec v)‖)
    (b : (∀ i,K i) → ℝ) :
    ‖countingArray (p := p) ((tupleFactorMatrix A).mulVec b)‖ ≤
      (∏ i, C i) * ‖countingArray (p := p) ((tupleFactorMatrix B).mulVec b)‖ := by
  have hprod : 0 ≤ ∏ i, C i := prod_nonneg fun i _ => hC i
  apply (Real.rpow_le_rpow_iff (norm_nonneg _) (mul_nonneg hprod (norm_nonneg _)) hp).mp
  rw [Real.mul_rpow hprod (norm_nonneg _), countingArray_norm_power hp, countingArray_norm_power hp,
    ← Real.finsetProd_rpow _ _ (fun i _ => hC i) _]
  apply tupleFactor_power_replace r _ _ _ _ (fun i => Real.rpow_nonneg (hC i) _)
  intro i v
  have hb := Real.rpow_le_rpow (norm_nonneg _) (h i v) hp.le
  simpa only [Real.mul_rpow (hC i) (norm_nonneg _), countingArray_norm_power hp] using hb

end ShowcaseProofs.D
