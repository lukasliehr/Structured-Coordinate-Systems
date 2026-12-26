module

public import Lean_Code.ShowcaseProofs.C.ReferenceBasis
public import Lean_Code.ShowcaseProofs.C.RunDensity
public import Lean_Code.Basis.Transport

@[expose] public section

/-! The signed reference Schauder basis obtained from the chronological vectors. -/

noncomputable section

open Filter Finset MeasureTheory
open scoped ENNReal Topology
open StructuredBases
open StructuredBases.PositiveTranslates.Forest

namespace ShowcaseProofs.SignedRun

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] (R : SignedRun p (1 / 512))

local notation "LpC" => LebesgueLp ℂ p

private theorem unscaledCoord_finset_synthesis (hpf : p ≠ ∞) (hr : 0 < p.toReal)
    (s : Finset ℕ) (a : ℕ → ℂ) (i : ℕ) (hi : i ∈ s) :
    R.unscaledCoord hpf i (∑ j ∈ s, a j • R.unscaledVec j) = a i := by
  simp only [map_sum, map_smul, R.unscaledCoord_unscaledVec hpf hr, smul_eq_mul]
  rw [sum_eq_single_of_mem i hi]
  · simp
  · intro j _ hj
    simp [hj.symm]

/-- The prefix, coefficient, and birth data concern the same rescaled basis. -/
theorem exists_signedReference (hp0 : p ≠ 0) (hpf : p ≠ ∞) (hr : 2 ≤ p.toReal)
    (hprefix : ∀ (F : LpC) m,
      ‖∑ l ∈ range m, R.unscaledCoord hpf l F • R.unscaledVec l‖ ≤ 16 * ‖F‖)
    (hpower : ∀ (F : LpC) (s : Finset ℕ),
      ∑ i ∈ s, ‖R.unscaledCoord hpf i F‖ ^ p.toReal ≤ (12 * ‖F‖) ^ p.toReal) :
    Nonempty (SignedReference p) := by
  have hr0 : 0 < p.toReal := by linarith
  have hne (i : ℕ) : R.unscaledVec i ≠ 0 := by
    intro he
    have h := R.unscaledCoord_unscaledVec hpf hr0 i i
    simp [he] at h
  obtain ⟨b, hb, hbpre⟩ := exists_schauderBasis_of_prefix_bound' R.unscaledVec hne
    (R.dense_unscaledVec hr hpf) (C := 16) (fun n m a hnm => by
      let F := ∑ j ∈ range m, a j • R.unscaledVec j
      have he (i : ℕ) (hi : i ∈ range n) : R.unscaledCoord hpf i F = a i :=
        R.unscaledCoord_finset_synthesis hpf hr0 _ _ i
          (Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le hnm))
      exact (congrArg norm (sum_congr rfl (fun i hi => by rw [he i hi]))).symm.le.trans (hprefix F n))
  let d (i : ℕ) : ℂ := (R.blockScale (R.packetAddress i).1 : ℂ)
  have hd (i : ℕ) : 1 / 2 ≤ ‖d i‖ := by
    have h := (R.norm_blockScale_bounds (R.packetAddress i).1).1
    change 1 / 2 ≤ ‖(R.blockScale (R.packetAddress i).1 : ℂ)‖
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ R.blockScale (R.packetAddress i).1 by linarith)]
    exact h
  have hdne (i : ℕ) : d i ≠ 0 := by
    intro he
    have h := hd i
    rw [he, norm_zero] at h
    norm_num at h
  let B := rescale b d hdne
  have hB (i : ℕ) : B i = R.referenceVec i := by
    change d i • b i = R.blockScale (R.packetAddress i).1 • R.unscaledVec i
    rw [congrFun hb i]
    exact ofReal_smul_Lp _ _
  let blocks := R.greedyBlockData hp0 hpf B hB
  have hcoef (s : Finset ℕ) (a : ℕ → ℂ) :
      (∑ i ∈ s, ‖a i‖ ^ p.toReal) ^ (1 / p.toReal) ≤ 24 * ‖∑ i ∈ s, a i • B i‖ := by
    let F := ∑ i ∈ s, a i • B i
    have hF : F = ∑ i ∈ s, (a i * d i) • R.unscaledVec i := by
      exact sum_congr rfl (fun i _ => by change a i • (d i • b i) = _; rw [smul_smul, congrFun hb i])
    have hle (i : ℕ) (hi : i ∈ s) : ‖a i‖ ≤ 2 * ‖R.unscaledCoord hpf i F‖ := by
      rw [hF, R.unscaledCoord_finset_synthesis hpf hr0 _ _ i hi, norm_mul]
      nlinarith only [hd i, norm_nonneg (a i)]
    have hsum := sum_le_sum (s := s) (fun i hi =>
      Real.rpow_le_rpow (norm_nonneg (a i)) (hle i hi) hr0.le)
    have hsum' : ∑ i ∈ s, ‖a i‖ ^ p.toReal ≤ (24 * ‖F‖) ^ p.toReal := by
      simp_rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg _)] at hsum
      calc
        _ ≤ 2 ^ p.toReal * (∑ i ∈ s, ‖R.unscaledCoord hpf i F‖ ^ p.toReal) := by
          rw [mul_sum]
          exact hsum
        _ ≤ 2 ^ p.toReal * (12 * ‖F‖) ^ p.toReal :=
          mul_le_mul_of_nonneg_left (hpower F s) (by positivity)
        _ = _ := by rw [← Real.mul_rpow (by norm_num) (by positivity)]; ring_nf
    have h := Real.rpow_le_rpow (sum_nonneg (fun i _ => Real.rpow_nonneg (norm_nonneg (a i)) _))
      hsum' (one_div_nonneg.mpr hr0.le)
    rwa [← Real.rpow_mul (by positivity : 0 ≤ 24 * ‖F‖), mul_one_div_cancel hr0.ne',
      Real.rpow_one] at h
  refine ⟨{
    basis := B
    blocks := blocks
    generator := R.realGenerator
    shifts := R.flatShift
    edit t := (R.state t).tolerance
    prefix_bound := fun n => (norm_rescale_proj b d hdne n).le.trans (hbpre n)
    lower_norm := fun i => (R.norm_referenceVec_lower hp0 hpf i).trans_eq (congrArg norm (hB i)).symm
    coeff_lower := hcoef
    norm_privateScale := ?_
    norm_residualScale := ?_
    initial_birth := ?_
    birth_translate := fun n => (hB n).trans (R.referenceVec_birth n)
    edit_le := R.realGenerator_edit_le
    edit_budget := ?_ }⟩
  · intro t
    change ‖(R.blockScale t : ℂ)‖ ≤ 4
    have h := R.norm_blockScale_bounds t
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    exact h.2
  · intro t
    change ‖((R.blockScale t * dualScale p.toReal (R.blockSize t) : ℝ) : ℂ)‖ ≤ _
    have h := R.norm_blockScale_bounds t
    have hs := dualScale_pos p.toReal (R.blockSize_pos t)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith) hs.le)]
    change R.blockScale t * dualScale p.toReal (R.blockSize t) ≤
      4 * (1 / (R.blockSize t : ℝ)) ^ (1 / Real.conjExponent p.toReal)
    rw [← dualScale_eq_rpow_inv (by linarith : 1 < p.toReal) (R.blockSize_pos t)]
    exact mul_le_mul_of_nonneg_right h.2 hs.le
  · change birthBlock R.blockSize_pos 0 = 0
    exact (birthBlock_eq_iff R.blockSize_pos 0 0).mpr (by
      rw [blockOffset_succ, blockOffset_zero, R.blockSize_zero]; decide)
  · intro t
    change (blockOffset R.blockSize (t + 1) : ℝ) * (R.state t).tolerance ≤ _
    rw [R.blockOffset_eq_count, (R.state t).tolerance_budget]

end ShowcaseProofs.SignedRun
