module

public import Lean_Code.ShowcaseProofs.D.TupleFactorMatrix
public import Lean_Code.ShowcaseProofs.D.CyclicOperator

@[expose] public section

/-! Iterated finite-fiber replacement for the different output spaces of the tuple guards. -/

noncomputable section
open Finset Matrix
open scoped ENNReal

namespace ShowcaseProofs.D

private theorem sum_cons_tuples {n : ℕ} {K : Fin (n+1) → Type*} [∀ i, Fintype (K i)]
    (F : (∀ i, K i) → ℝ) :
    ∑ x, F x = ∑ h : K 0, ∑ t : ∀ j : Fin n, K j.succ, F (Fin.cons h t) := by
  rw [← (Fin.consEquiv K).sum_comp F, Fintype.sum_prod_type]
  rfl

private theorem tuple_mulVec_head {n : ℕ} {K J : Fin (n+1) → Type*} [∀ i, Fintype (K i)]
    (A : ∀ i, Matrix (J i) (K i) ℝ) (b : (∀ i,K i) → ℝ) (h : J 0) (t : ∀ j : Fin n, J j.succ) :
    (tupleFactorMatrix A).mulVec b (Fin.cons h t) =
      (A 0).mulVec (fun k => (tupleFactorMatrix fun j : Fin n => A j.succ).mulVec
        (fun v => b (Fin.cons k v)) t) h := by
  change (∑ x : ∀ i,K i, (∏ i, A i (Fin.cons h t i) (x i)) * b x) = _
  rw [sum_cons_tuples]
  change _ = ∑ k : K 0, A 0 h k * ∑ v : ∀ j : Fin n, K j.succ, (∏ j, A j.succ (t j) (v j)) * b (Fin.cons k v)
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_assoc, mul_sum]

private theorem tuple_mulVec_tail {n : ℕ} {K J : Fin (n+1) → Type*} [∀ i, Fintype (K i)]
    (A : ∀ i, Matrix (J i) (K i) ℝ) (b : (∀ i,K i) → ℝ) (h : J 0) (t : ∀ j : Fin n,J j.succ) :
    (tupleFactorMatrix A).mulVec b (Fin.cons h t) =
      (tupleFactorMatrix fun j : Fin n => A j.succ).mulVec
        (fun v => (A 0).mulVec (fun k => b (Fin.cons k v)) h) t := by
  rw [tuple_mulVec_head]
  change (∑ k : K 0, A 0 h k * ∑ v : ∀ j : Fin n,K j.succ, (∏ j, A j.succ (t j) (v j)) *
    b (Fin.cons k v)) = ∑ v, (∏ j, A j.succ (t j) (v j)) * ∑ k, A 0 h k * b (Fin.cons k v)
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro k _
  ring

theorem tupleFactor_power_replace (r : ℕ) {K J H : Fin r → Type*}
    [∀ i, Fintype (K i)] [∀ i, Fintype (J i)] [∀ i, Fintype (H i)]
    (e : ℝ) (A : ∀ i, Matrix (J i) (K i) ℝ) (B : ∀ i, Matrix (H i) (K i) ℝ)
    (C : Fin r → ℝ) (hC : ∀ i, 0 ≤ C i)
    (h : ∀ i (v : K i → ℝ), ∑ j, |(A i).mulVec v j| ^ e ≤ C i * ∑ j, |(B i).mulVec v j| ^ e)
    (b : (∀ i,K i) → ℝ) :
    ∑ x, |(tupleFactorMatrix A).mulVec b x| ^ e ≤ (∏ i, C i) * ∑ x, |(tupleFactorMatrix B).mulVec b x| ^ e := by
  induction r with
  | zero =>
    simp [Matrix.mulVec, dotProduct, tupleFactorMatrix]
  | succ r ih =>
    rw [sum_cons_tuples, sum_cons_tuples, sum_comm, Fin.prod_univ_succ]
    simp_rw [tuple_mulVec_head A]
    let T (t : ∀ j : Fin r, J j.succ) (k : K 0) :=
      (tupleFactorMatrix fun j : Fin r => A j.succ).mulVec (fun v => b (Fin.cons k v)) t
    have hhead := sum_le_sum (s := (univ : Finset (∀ j : Fin r,J j.succ))) (fun t _ => h 0 (T t))
    apply hhead.trans
    rw [← mul_sum, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (hC 0)
    rw [sum_comm, mul_sum]
    apply sum_le_sum
    intro h₀ _
    let f (v : ∀ j : Fin r,K j.succ) := (B 0).mulVec (fun k => b (Fin.cons k v)) h₀
    have hswap (t : ∀ j : Fin r, J j.succ) : (B 0).mulVec (T t) h₀ =
        (tupleFactorMatrix (fun j : Fin r => A j.succ)).mulVec f t := by
      change (∑ k : K 0, B 0 h₀ k * ∑ v : ∀ j : Fin r,K j.succ, (∏ j, A j.succ (t j) (v j)) *
        b (Fin.cons k v)) = ∑ v, (∏ j, A j.succ (t j) (v j)) * ∑ k, B 0 h₀ k * b (Fin.cons k v)
      simp_rw [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..
    simp only [hswap, tuple_mulVec_tail B]
    exact ih (fun j => A j.succ) (fun j => B j.succ) (fun j => C j.succ)
      (fun j => hC j.succ) (fun j => h j.succ) f

end ShowcaseProofs.D
