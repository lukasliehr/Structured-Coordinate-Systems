module

public import Lean_Code.ShowcaseProofs.D.TupleGuardFactors
public import Lean_Code.ShowcaseProofs.D.TupleComponentOperators

@[expose] public section

/-! Tuple guards, their residual/scalar splitting, and exact diagonal action on components. -/

noncomputable section
open Finset Matrix
open scoped ENNReal

namespace ShowcaseProofs.D

variable {K : Type*} [Fintype K] [DecidableEq K] {p : ℝ≥0∞} [Fact (1 ≤ p)]

def tupleGuardFactor {r : ℕ} (D : Matrix K K ℝ) (c : K → ℝ) (B w : ℝ) (t i : Fin r) :
    Matrix (Option K) K ℝ :=
  if i < t then guardDifferenceFactor D else if i=t then guardScalarFactor c B else weightedPositionAnalysis c w

def splitGuardFactor {r : ℕ} (D : Matrix K K ℝ) (c : K → ℝ) (B w v : ℝ) (t i : Fin r) :
    Matrix (Option K) K ℝ :=
  if i < t then guardSplitFactor D c v else if i=t then guardScalarFactor c B else weightedPositionAnalysis c w

def tupleGuard {r : ℕ} (D : Matrix K K ℝ) (c : K → ℝ) (B w : ℝ) (t : Fin r) (b : (Fin r → K) → ℝ) :
    FiniteLp (Fin r → Option K) ℝ p :=
  countingArray ((tupleFactorMatrix (tupleGuardFactor D c B w t)).mulVec b)

def tupleReferenceNorm {r : ℕ} (D : Matrix K K ℝ) (c : K → ℝ) (B w : ℝ) (b : (Fin r → K) → ℝ) : ℝ :=
  ‖countingArray (p := p) ((tupleFactorMatrix (fun _ : Fin r => weightedPositionAnalysis c w)).mulVec b)‖ +
    ∑ t, ‖tupleGuard (p := p) D c B w t b‖

theorem tupleGuard_split_bounds (hp : 0 < p.toReal) {r : ℕ} (D : Matrix K K ℝ) (c : K → ℝ)
    (B w : ℝ) {A : ℝ} (hA : 0 ≤ A)
    (hscalar : ∀ b : K → ℝ, |(∑ k,b k)/∑ k,c k| * ‖countingArray (p := p) (D.mulVec c)‖ ≤
      A * ‖countingArray (p := p) (D.mulVec b)‖)
    (hres : ∀ b : K → ℝ, ‖countingArray (p := p) (D.mulVec ((residualFactor c).mulVec b))‖ ≤
      (1+A)*‖countingArray (p := p) (D.mulVec b)‖) (t : Fin r) (b : (Fin r → K) → ℝ) :
    let v := ‖countingArray (p := p) (D.mulVec c)‖
    let Y := countingArray (p := p) ((tupleFactorMatrix (splitGuardFactor D c B w v t)).mulVec b)
    ‖Y‖ ≤ (1+2*A)^r * ‖tupleGuard (p := p) D c B w t b‖ ∧
    ‖tupleGuard (p := p) D c B w t b‖ ≤ 2^r * ‖Y‖ := by
  let v := ‖countingArray (p := p) (D.mulVec c)‖
  have h₁ (i : Fin r) (f : K → ℝ) :
      ‖countingArray (p := p) ((splitGuardFactor D c B w v t i).mulVec f)‖ ≤
      (1+2*A)*‖countingArray (p := p) ((tupleGuardFactor D c B w t i).mulVec f)‖ := by
    by_cases hi : i < t
    · simpa only [splitGuardFactor,tupleGuardFactor,ite_eq_left hi] using (guardFactor_comparison hp D c hscalar hres f).1
    · simp only [splitGuardFactor,tupleGuardFactor,ite_eq_right hi]
      exact le_mul_of_one_le_left (norm_nonneg _) (by linarith)
  have h₂ (i : Fin r) (f : K → ℝ) :
      ‖countingArray (p := p) ((tupleGuardFactor D c B w t i).mulVec f)‖ ≤
      2*‖countingArray (p := p) ((splitGuardFactor D c B w v t i).mulVec f)‖ := by
    by_cases hi : i < t
    · simpa only [splitGuardFactor,tupleGuardFactor,ite_eq_left hi] using (guardFactor_comparison hp D c hscalar hres f).2
    · simp only [splitGuardFactor,tupleGuardFactor,ite_eq_right hi]
      exact le_mul_of_one_le_left (norm_nonneg _) (by norm_num)
  constructor
  · simpa only [tupleGuard,v,prod_const,card_univ,Fintype.card_fin] using tupleFactor_norm_replace hp r _ _ _ (fun _ => by positivity) h₁ b
  · simpa only [tupleGuard,v,prod_const,card_univ,Fintype.card_fin] using tupleFactor_norm_replace hp r _ _ _ (fun _ => by norm_num) h₂ b

def guardComponentMatrix {r : ℕ} (D : Matrix K K ℝ) (t i : Fin r) : Matrix K K ℝ :=
  if i < t then D else if i=t then 0 else 1

def guardComponentWeight {r : ℕ} (B w v : ℝ) (t i : Fin r) : ℝ :=
  if i < t then v else if i=t then B else w

theorem splitGuardFactor_eq {r : ℕ} (D : Matrix K K ℝ) (c : K → ℝ) (B w v : ℝ) (t i : Fin r) :
    splitGuardFactor D c B w v t i =
      slotBlockMatrix (guardComponentMatrix D t i) (guardComponentWeight B w v t i) * positionAnalysisMatrix c := by
  ext z j
  rw [Matrix.mul_apply, Fintype.sum_option]
  by_cases hi : i < t
  · cases z <;> simp [hi, splitGuardFactor,guardComponentMatrix,guardComponentWeight,slotBlockMatrix,
      guardSplitFactor, residualFactor,positionAnalysisMatrix, Matrix.mul_apply]
  · by_cases he : i=t
    · subst i
      cases z <;> simp [splitGuardFactor,guardComponentMatrix,guardComponentWeight,slotBlockMatrix,
        guardScalarFactor,positionAnalysisMatrix]
    · cases z <;> simp [hi, he,splitGuardFactor,guardComponentMatrix,guardComponentWeight,slotBlockMatrix,
        weightedPositionAnalysis,positionAnalysisMatrix,Matrix.one_apply,ite_mul]

theorem splitGuard_norm_components (hp : 0 < p.toReal) {r : ℕ} (D : Matrix K K ℝ)
    (c : K → ℝ) (B w v : ℝ) (t : Fin r) (b : (Fin r → K) → ℝ) :
    ‖countingArray (p := p) ((tupleFactorMatrix (splitGuardFactor D c B w v t)).mulVec b)‖ ^ p.toReal =
      ∑ I : Finset (Fin r), |∏ i ∈ Iᶜ, guardComponentWeight B w v t i|^p.toReal *
        ‖countingArray (p := p) ((tupleFactorMatrix (fun i : I => guardComponentMatrix D t i.val)).mulVec
          (fun y => tupleComponents c b (tupleSlots I y)))‖^p.toReal := by
  unfold tupleComponents
  simp_rw [show splitGuardFactor D c B w v t = fun i => _ from funext (splitGuardFactor_eq D c B w v t)]
  rw [← tupleFactorMatrix_mulVec_comp,tupleSlotBlock_norm_power hp]

end ShowcaseProofs.D
