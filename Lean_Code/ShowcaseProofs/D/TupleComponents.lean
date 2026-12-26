module

public import Lean_Code.ShowcaseProofs.D.TupleFactorMatrix
public import Lean_Code.ShowcaseProofs.D.OnePosition

@[expose] public section

/-! Scalar and residual components of a tuple, indexed by the positions carrying an ordinary entry. -/

noncomputable section
open Finset Matrix
open scoped ENNReal

namespace ShowcaseProofs.D

variable {K ι : Type*} [Fintype K] [DecidableEq K] [Fintype ι] [DecidableEq ι]

/-- One scalar row and one residual row at each position. -/
def positionAnalysisMatrix (c : K → ℝ) : Matrix (Option K) K ℝ :=
  .of fun x j => x.elim (∑ i, c i)⁻¹ fun k => (if k = j then 1 else 0) - c k * (∑ i, c i)⁻¹

def positionSynthesisMatrix (c : K → ℝ) : Matrix K (Option K) ℝ :=
  .of fun k x => x.elim (c k) fun j => if k = j then 1 else 0

theorem positionAnalysisMatrix_none (c b : K → ℝ) :
    (positionAnalysisMatrix c).mulVec b none = (∑ j, b j) / ∑ j, c j := by
  change (∑ j, (∑ i, c i)⁻¹ * b j) = _
  rw [← mul_sum, div_eq_inv_mul]

theorem positionAnalysisMatrix_some (c b : K → ℝ) (k : K) :
    (positionAnalysisMatrix c).mulVec b (some k) =
      b k - ((∑ j, b j) / ∑ j, c j) * c k := by
  change (∑ j, ((if k = j then 1 else 0) - c k * (∑ i, c i)⁻¹) * b j) = _
  simp_rw [sub_mul, ite_mul, one_mul, zero_mul]
  rw [sum_sub_distrib, ← mul_sum]
  simp [div_eq_mul_inv, mul_comm, mul_left_comm]

theorem positionSynthesisMatrix_mul_analysis (c : K → ℝ) :
    positionSynthesisMatrix c * positionAnalysisMatrix c = 1 := by
  ext k j
  rw [Matrix.mul_apply, Fintype.sum_option]
  change c k * (∑ i, c i)⁻¹ +
    (∑ t, (if k=t then 1 else 0) * ((if t=j then 1 else 0) - c t * (∑ i, c i)⁻¹)) = _
  simp [ite_mul, Matrix.one_apply]

/-- Unweighted tuple coefficients; the non-scalar slots specify the subset I. -/
def tupleComponents (c : K → ℝ) (b : (ι → K) → ℝ) : (ι → Option K) → ℝ :=
  (tupleFactorMatrix (fun _ : ι => positionAnalysisMatrix c)).mulVec b

def tupleReconstruct (c : K → ℝ) (v : (ι → Option K) → ℝ) : (ι → K) → ℝ :=
  (tupleFactorMatrix (fun _ : ι => positionSynthesisMatrix c)).mulVec v

theorem tupleReconstruct_components (c : K → ℝ) (b : (ι → K) → ℝ) :
    tupleReconstruct c (tupleComponents c b) = b := by
  unfold tupleReconstruct tupleComponents
  rw [tupleFactorMatrix_mulVec_comp]
  simp_rw [positionSynthesisMatrix_mul_analysis, tupleFactorMatrix_one, Matrix.one_mulVec]

theorem tupleComponents_injective (c : K → ℝ) : Function.Injective (tupleComponents (ι := ι) c) :=
  Function.LeftInverse.injective (tupleReconstruct_components c)

theorem tupleComponents_reproduction (c : K → ℝ) (hc : (∑ j, c j) ≠ 0) (x : ι → Option K) :
    tupleComponents c (fun y => ∏ i, c (y i)) x = if ∀ i, x i = none then 1 else 0 := by
  rw [tupleComponents, tupleFactorMatrix_mulVec_pure]
  have h (z : Option K) : (positionAnalysisMatrix c).mulVec c z = if z = none then 1 else 0 := by
    cases z with
    | none => simp [positionAnalysisMatrix_none, hc]
    | some k => simp [positionAnalysisMatrix_some, hc]
  simp only [h, Fintype.prod_boole]

end ShowcaseProofs.D
