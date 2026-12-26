module

public import Lean_Code.ShowcaseProofs.D.TupleCountingNorm
public import Lean_Code.ShowcaseProofs.D.TupleComponentNorm
public import Lean_Code.ShowcaseProofs.D.StageFractionalResidual

@[expose] public section

/-! Matrices and one-position comparisons for splitting a tuple guard before its scalar slot. -/

noncomputable section
open Finset Matrix
open scoped ENNReal

namespace ShowcaseProofs.D

variable {K : Type*} [Fintype K] [DecidableEq K] {p : ℝ≥0∞} [Fact (1 ≤ p)]

def optionArray (t : ℝ) (f : K → ℝ) : FiniteLp (Option K) ℝ p := countingArray (fun z => z.elim t f)

theorem optionArray_norm_power (hp : 0 < p.toReal) (t : ℝ) (f : K → ℝ) :
    ‖optionArray (p := p) t f‖^p.toReal = |t|^p.toReal + ‖countingArray (p := p) f‖^p.toReal := by
  rw [optionArray, countingArray_norm_power hp, Fintype.sum_option, countingArray_norm_power hp]
  rfl

theorem norm_optionArray_zero (hp : 0 < p.toReal) (f : K → ℝ) :
    ‖optionArray (p := p) 0 f‖ = ‖countingArray (p := p) f‖ := by
  apply (Real.strictMonoOn_rpow_Ici_of_exponent_pos hp).injOn (norm_nonneg _) (norm_nonneg _)
  dsimp only
  rw [optionArray_norm_power hp, abs_zero, Real.zero_rpow hp.ne', zero_add]

theorem optionArray_norm_bounds (hp : 0 < p.toReal) (t : ℝ) (f : K → ℝ) :
    |t| ≤ ‖optionArray (p := p) t f‖ ∧ ‖countingArray (p := p) f‖ ≤ ‖optionArray (p := p) t f‖ ∧
    ‖optionArray (p := p) t f‖ ≤ |t| + ‖countingArray (p := p) f‖ := by
  have ht : |t| ≤ ‖optionArray (p := p) t f‖ := lp.norm_apply_le_norm (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' (optionArray (p := p) t f) none
  have h₀ : ‖countingArray (p := p) f‖ ≤ ‖optionArray (p := p) t f‖ := by
    apply (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hp).mp
    rw [optionArray_norm_power hp]
    exact le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) _)
  have he : optionArray (p := p) t f = lp.single p none t + optionArray 0 f := by
    apply lp.ext
    funext z
    change z.elim t f = (lp.single p none t : FiniteLp (Option K) ℝ p) z + z.elim 0 f
    cases z <;> simp [lp.single_apply, Pi.single_apply, Option.elim]
  refine ⟨ht,h₀,?_⟩
  rw [he]
  exact (norm_add_le _ _).trans_eq (by rw [lp.norm_single (zero_lt_one.trans_le (Fact.out : 1 ≤ p)), Real.norm_eq_abs, norm_optionArray_zero hp])

def residualFactor (c : K → ℝ) : Matrix K K ℝ :=
  .of fun i j => positionAnalysisMatrix c (some i) j

def guardDifferenceFactor (D : Matrix K K ℝ) : Matrix (Option K) K ℝ :=
  .of fun z j => z.elim 0 (fun i => D i j)

def guardSplitFactor (D : Matrix K K ℝ) (c : K → ℝ) (v : ℝ) : Matrix (Option K) K ℝ :=
  .of fun z j => z.elim (v * (∑ k, c k)⁻¹) (fun i => (D * residualFactor c) i j)

def guardScalarFactor (c : K → ℝ) (B : ℝ) : Matrix (Option K) K ℝ :=
  .of fun z _ => z.elim (B * (∑ k, c k)⁻¹) (fun _ => 0)

theorem guardDifferenceFactor_apply (D : Matrix K K ℝ) (b : K → ℝ) :
    countingArray (p := p) ((guardDifferenceFactor D).mulVec b) = optionArray 0 (D.mulVec b) := by
  apply lp.ext
  funext z
  cases z with
  | none => change (∑ j, 0 * b j) = 0; simp
  | some k => rfl

theorem guardSplitFactor_apply (D : Matrix K K ℝ) (c b : K → ℝ) (v : ℝ) :
    countingArray (p := p) ((guardSplitFactor D c v).mulVec b) =
      optionArray (v*((∑ k, b k)/∑ k, c k)) (D.mulVec ((residualFactor c).mulVec b)) := by
  apply lp.ext
  funext z
  cases z with
  | none =>
    change (∑ j, (v*(∑ k, c k)⁻¹)*b j) = _
    rw [← mul_sum]
    change _ = v*((∑ k,b k)/∑ k,c k)
    ring
  | some k => exact congrFun (Matrix.mulVec_mulVec b D (residualFactor c)).symm k

theorem guardFactor_comparison (hp : 0 < p.toReal) (D : Matrix K K ℝ) (c : K → ℝ)
    {A : ℝ} (hscalar : ∀ b : K → ℝ, |(∑ k,b k)/∑ k,c k| * ‖countingArray (p := p) (D.mulVec c)‖ ≤
      A * ‖countingArray (p := p) (D.mulVec b)‖)
    (hres : ∀ b : K → ℝ, ‖countingArray (p := p) (D.mulVec ((residualFactor c).mulVec b))‖ ≤
      (1+A)*‖countingArray (p := p) (D.mulVec b)‖) (b : K → ℝ) :
    let v := ‖countingArray (p := p) (D.mulVec c)‖
    let X := countingArray (p := p) ((guardDifferenceFactor D).mulVec b)
    let Y := countingArray (p := p) ((guardSplitFactor D c v).mulVec b)
    ‖Y‖ ≤ (1+2*A)*‖X‖ ∧ ‖X‖ ≤ 2*‖Y‖ := by
  let v := ‖countingArray (p := p) (D.mulVec c)‖
  let t := (∑ k,b k)/∑ k,c k
  let r := (residualFactor c).mulVec b
  have hrec : r + t • c = b := by
    funext k
    change (positionAnalysisMatrix c).mulVec b (some k) + t*c k = b k
    rw [positionAnalysisMatrix_some]
    ring
  have hlin : countingArray (p := p) (D.mulVec b) = countingArray (D.mulVec r) + t • countingArray (D.mulVec c) := by
    conv_lhs => rw [← hrec, Matrix.mulVec_add, Matrix.mulVec_smul]
    rfl
  dsimp only
  rw [guardDifferenceFactor_apply, norm_optionArray_zero hp, guardSplitFactor_apply]
  obtain ⟨hu,hr,hy⟩ := optionArray_norm_bounds hp (v*t) (D.mulVec r)
  have hab : |v*t| = |t| * v := by rw [abs_mul, abs_of_nonneg (norm_nonneg _), mul_comm]
  rw [hab] at hu hy
  constructor
  · exact hy.trans ((add_le_add (hscalar b) (hres b)).trans_eq (by ring))
  · have hd : ‖countingArray (p := p) (D.mulVec b)‖ ≤ ‖countingArray (p := p) (D.mulVec r)‖ + |t| * v := by
      conv_lhs => rw [hlin]
      exact (norm_add_le _ _).trans_eq (by rw [norm_smul,Real.norm_eq_abs])
    exact hd.trans ((add_le_add hr hu).trans_eq (by ring))

end ShowcaseProofs.D
