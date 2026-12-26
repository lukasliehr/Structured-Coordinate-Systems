module

public import Lean_Code.ShowcaseProofs.D.TupleComponents

@[expose] public section

/-! Exact counting norm of the first map of a tuple, formula (Xr). -/

noncomputable section
open Finset Matrix
open scoped ENNReal

namespace ShowcaseProofs.D

variable {ι K : Type*} [Fintype ι] [DecidableEq ι]

def tupleSlotMask (x : ι → Option K) : Finset ι := univ.filter fun i => (x i).isSome

def tupleSlots (I : Finset ι) (v : I → K) (i : ι) : Option K :=
  if hi : i ∈ I then some (v ⟨i,hi⟩) else none

@[simp] theorem tupleSlotMask_slots (I : Finset ι) (v : I → K) : tupleSlotMask (tupleSlots I v) = I := by
  ext i
  by_cases hi : i ∈ I <;> simp [tupleSlotMask, tupleSlots, hi]

def tupleSlotEquiv : (Σ I : Finset ι, I → K) ≃ (ι → Option K) :=
  Equiv.ofBijective (fun v => tupleSlots v.1 v.2) (by
    constructor
    · rintro ⟨I,v⟩ ⟨J,u⟩ h
      have hIJ := congrArg tupleSlotMask h
      simp only [tupleSlotMask_slots] at hIJ
      subst J
      congr 1
      funext i
      simpa [tupleSlots, i.prop] using congrFun h i.val
    · intro x
      let I := tupleSlotMask x
      let v (i : I) := (x i.val).get (mem_filter.mp i.prop).2
      refine ⟨⟨I,v⟩, funext fun i => ?_⟩
      change tupleSlots I v i = x i
      by_cases hi : i ∈ I
      · simp [tupleSlots, hi, v]
      · have hn : x i = none := by
          cases hx : x i with
          | none => rfl
          | some k => exact (hi (by simp [I, tupleSlotMask, hx])).elim
        simp [tupleSlots, hi, hn])

variable [Fintype K] [DecidableEq K]

def weightedPositionAnalysis (c : K → ℝ) (w : ℝ) : Matrix (Option K) K ℝ :=
  .of fun z k => z.elim w (fun _ => 1) * positionAnalysisMatrix c z k

theorem tupleWeightedAnalysis_slots (c : K → ℝ) (w : ℝ) (b : (ι → K) → ℝ)
    (I : Finset ι) (v : I → K) :
    (tupleFactorMatrix fun _ : ι => weightedPositionAnalysis c w).mulVec b (tupleSlots I v) =
      w ^ (Fintype.card ι - I.card) * tupleComponents c b (tupleSlots I v) := by
  have hw (i : ι) : (tupleSlots I v i).elim w (fun _ => 1) = if i ∈ I then 1 else w := by
    by_cases h : i ∈ I <;> simp [tupleSlots, h]
  have hprod : (∏ i, (tupleSlots I v i).elim w (fun _ => 1)) = w ^ (Fintype.card ι - I.card) := by
    simp only [hw, Finset.prod_ite, prod_const_one, one_mul, prod_const]
    congr 2
    rw [← card_compl]
    congr 1
    ext i
    simp
  change (∑ y : ι → K, (∏ i, (tupleSlots I v i).elim w (fun _ => 1) *
      positionAnalysisMatrix c (tupleSlots I v i) (y i)) * b y) = _ * ∑ y : ι → K, _ * b y
  simp only [prod_mul_distrib, hprod, mul_assoc, mul_sum]
  rfl

theorem tupleWeightedAnalysis_norm_rpow {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 0 < p.toReal)
    (c : K → ℝ) (w : ℝ) (hw : 0 ≤ w) (b : (ι → K) → ℝ) :
    let X : FiniteLp (ι → Option K) ℝ p :=
      ⟨(tupleFactorMatrix fun _ : ι => weightedPositionAnalysis c w).mulVec b, Memℓp.all _⟩
    let v (I : Finset ι) : FiniteLp (I → K) ℝ p :=
      ⟨fun z => tupleComponents c b (tupleSlots I z), Memℓp.all _⟩
    ‖X‖ ^ p.toReal = ∑ I : Finset ι, (w ^ (Fintype.card ι - I.card))^p.toReal * ‖v I‖ ^ p.toReal := by
  dsimp only
  rw [lp.norm_rpow_eq_tsum hp, tsum_fintype, ← tupleSlotEquiv.sum_comp, Fintype.sum_sigma]
  apply sum_congr rfl
  intro I _
  rw [lp.norm_rpow_eq_tsum hp, tsum_fintype, mul_sum]
  apply sum_congr rfl
  intro z _
  change ‖(tupleFactorMatrix fun _ : ι => weightedPositionAnalysis c w).mulVec b (tupleSlots I z)‖ ^ _ =
    _ * ‖tupleComponents c b (tupleSlots I z)‖ ^ _
  rw [tupleWeightedAnalysis_slots, norm_mul, Real.norm_of_nonneg (pow_nonneg hw _),
    Real.mul_rpow (pow_nonneg hw _) (norm_nonneg _)]

end ShowcaseProofs.D
