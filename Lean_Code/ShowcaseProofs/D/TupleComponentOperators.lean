module

public import Lean_Code.ShowcaseProofs.D.TupleComponentNorm
public import Lean_Code.ShowcaseProofs.D.TupleCountingNorm

@[expose] public section

/-! Operators which act separately on the scalar and ordinary slots are block diagonal by subset. -/

noncomputable section
open Finset Matrix
open scoped ENNReal

namespace ShowcaseProofs.D

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Fintype K] [DecidableEq K]

def slotBlockMatrix (D : Matrix K K ℝ) (w : ℝ) : Matrix (Option K) (Option K) ℝ
  | none, none => w
  | some k, some j => D k j
  | _, _ => 0

theorem tupleSlotBlock_same (D : ι → Matrix K K ℝ) (w : ι → ℝ) (I : Finset ι) (x y : I → K) :
    tupleFactorMatrix (fun i => slotBlockMatrix (D i) (w i)) (tupleSlots I x) (tupleSlots I y) =
      (∏ i ∈ Iᶜ, w i) * tupleFactorMatrix (fun i : I => D i.val) x y := by
  let F i := slotBlockMatrix (D i) (w i) (tupleSlots I x i) (tupleSlots I y i)
  change (∏ i, F i) = _ * ∏ i : I, D i.val (x i) (y i)
  rw [← prod_mul_prod_compl I F, mul_comm]
  congr 1
  · exact prod_congr rfl fun i hi => by simp [F,tupleSlots,mem_compl.mp hi,slotBlockMatrix]
  · rw [← prod_coe_sort I F]
    exact prod_congr rfl fun i _ => by simp [F,tupleSlots,i.prop,slotBlockMatrix]

theorem tupleSlotBlock_off (D : ι → Matrix K K ℝ) (w : ι → ℝ) {I J : Finset ι} (hIJ : I ≠ J)
    (x : I → K) (y : J → K) :
    tupleFactorMatrix (fun i => slotBlockMatrix (D i) (w i)) (tupleSlots I x) (tupleSlots J y) = 0 := by
  have h : ∃ i, ¬ (i ∈ I ↔ i ∈ J) := by
    by_contra! hn
    exact hIJ (Finset.ext hn)
  obtain ⟨i,hi⟩ := h
  apply prod_eq_zero (mem_univ i)
  by_cases hx : i ∈ I <;> by_cases hy : i ∈ J <;> simp_all [tupleSlots,slotBlockMatrix]

theorem tupleSlotBlock_mulVec (D : ι → Matrix K K ℝ) (w : ι → ℝ)
    (v : (ι → Option K) → ℝ) (I : Finset ι) (x : I → K) :
    (tupleFactorMatrix (fun i => slotBlockMatrix (D i) (w i))).mulVec v (tupleSlots I x) =
      (∏ i ∈ Iᶜ, w i) * (tupleFactorMatrix (fun i : I => D i.val)).mulVec (fun y => v (tupleSlots I y)) x := by
  change (∑ z : ι → Option K, tupleFactorMatrix _ (tupleSlots I x) z * v z) = _
  rw [← tupleSlotEquiv.sum_comp, Fintype.sum_sigma, sum_eq_single I]
  · change (∑ y : I → K, tupleFactorMatrix _ (tupleSlots I x) (tupleSlots I y) * v (tupleSlots I y)) = _
    simp only [tupleSlotBlock_same, mul_assoc, ← mul_sum]
    rfl
  · intro J _ hJ
    apply sum_eq_zero
    intro y _
    change tupleFactorMatrix _ (tupleSlots I x) (tupleSlots J y) * _ = 0
    rw [tupleSlotBlock_off D w hJ.symm, zero_mul]
  · simp

theorem tupleSlotBlock_norm_power {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 0 < p.toReal)
    (D : ι → Matrix K K ℝ) (w : ι → ℝ) (v : (ι → Option K) → ℝ) :
    ‖countingArray (p := p) ((tupleFactorMatrix (fun i => slotBlockMatrix (D i) (w i))).mulVec v)‖ ^ p.toReal =
      ∑ I : Finset ι, |∏ i ∈ Iᶜ, w i| ^ p.toReal *
        ‖countingArray (p := p) ((tupleFactorMatrix (fun i : I => D i.val)).mulVec
          (fun y => v (tupleSlots I y)))‖ ^ p.toReal := by
  rw [countingArray_norm_power hp, ← tupleSlotEquiv.sum_comp, Fintype.sum_sigma]
  apply sum_congr rfl
  intro I _
  rw [countingArray_norm_power hp, mul_sum]
  apply sum_congr rfl
  intro x _
  change |(tupleFactorMatrix _).mulVec v (tupleSlots I x)| ^ _ = _
  rw [tupleSlotBlock_mulVec, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]

end ShowcaseProofs.D
