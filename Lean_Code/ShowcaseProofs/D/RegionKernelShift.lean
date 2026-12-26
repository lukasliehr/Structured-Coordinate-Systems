import Mathlib

/-! Absorb the kernel of a projection by shifting its coordinates in an ℓp sequence. -/

noncomputable section
open scoped ENNReal

namespace ShowcaseProofs.D

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev RegionSequence (E : Type*) [NormedAddCommGroup E] (p : ℝ≥0∞) :=
  lp (fun _ : ℕ => E) p

local notation "X" => RegionSequence E p

omit [Fact (1 ≤ p)] [NormedSpace ℝ E] in
private theorem sequence_rpow_summable (hp : 0 < p.toReal) (f : X) :
    Summable (fun n : ℕ => ‖f n‖ ^ p.toReal) :=
  f.property.summable hp

private def sequenceTail (hp : 0 < p.toReal) : X →ₗ[ℝ] X where
  toFun f := ⟨fun n => f (n+1), memℓp_gen ((summable_nat_add_iff 1).mpr (sequence_rpow_summable hp f))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem norm_sequenceTail_le (hp : 0 < p.toReal) (f : X) :
    ‖sequenceTail hp f‖ ≤ ‖f‖ := by
  apply (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hp).mp
  rw [lp.norm_rpow_eq_tsum hp, lp.norm_rpow_eq_tsum hp f]
  change (∑' n : ℕ, ‖f (n+1)‖ ^ p.toReal) ≤ ∑' n : ℕ, ‖f n‖ ^ p.toReal
  rw [(sequence_rpow_summable hp f).tsum_eq_zero_add]
  exact le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _)

private def sequencePrepend (hp : 0 < p.toReal) : X →ₗ[ℝ] X where
  toFun f := ⟨fun n => Nat.casesOn n 0 f,
    memℓp_gen (by
      apply (summable_nat_add_iff 1).mp
      exact sequence_rpow_summable hp f)⟩
  map_add' f g := by
    apply lp.ext
    funext n
    cases n
    · exact (zero_add 0).symm
    · rfl
  map_smul' c f := by
    apply lp.ext
    funext n
    cases n
    · exact (smul_zero c).symm
    · rfl

private theorem norm_sequencePrepend (hp : 0 < p.toReal) (f : X) :
    ‖sequencePrepend hp f‖ = ‖f‖ := by
  apply Real.rpow_left_injOn hp.ne' (norm_nonneg _) (norm_nonneg _)
  change ‖sequencePrepend hp f‖ ^ p.toReal = ‖f‖ ^ p.toReal
  rw [lp.norm_rpow_eq_tsum hp, lp.norm_rpow_eq_tsum hp f]
  rw [(sequence_rpow_summable hp (sequencePrepend hp f)).tsum_eq_zero_add]
  change ‖(0 : E)‖ ^ p.toReal + (∑' n : ℕ, ‖f n‖ ^ p.toReal) = _
  simp [Real.zero_rpow hp.ne']

private def sequenceMap (hp : 0 < p.toReal) (T : E →L[ℝ] E) : X →ₗ[ℝ] X where
  toFun f := ⟨fun n => T (f n), memℓp_gen (by
    apply ((sequence_rpow_summable hp f).mul_left (‖T‖ ^ p.toReal)).of_norm_bounded
    intro n
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), ← Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
    exact Real.rpow_le_rpow (norm_nonneg _) (T.le_opNorm _) hp.le)⟩
  map_add' f g := lp.ext (funext fun n => map_add T (f n) (g n))
  map_smul' a f := lp.ext (funext fun n => map_smul T a (f n))

private theorem norm_sequenceMap_le (hp : 0 < p.toReal) (T : E →L[ℝ] E) (f : X) :
    ‖sequenceMap hp T f‖ ≤ ‖T‖ * ‖f‖ := by
  apply (Real.rpow_le_rpow_iff (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hp).mp
  rw [lp.norm_rpow_eq_tsum hp, Real.mul_rpow (norm_nonneg _) (norm_nonneg _), lp.norm_rpow_eq_tsum hp f,
    ← tsum_mul_left]
  apply (sequence_rpow_summable hp (sequenceMap hp T f)).tsum_le_tsum _
    ((sequence_rpow_summable hp f).mul_left _)
  intro n
  rw [← Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  exact Real.rpow_le_rpow (norm_nonneg _) (T.le_opNorm _) hp.le

/-- A sequence in which the first coordinate lies in the kernel. -/
def RegionKernelSequence (p : ℝ≥0∞) [Fact (1 ≤ p)] (Q : E →L[ℝ] E) : Submodule ℝ (RegionSequence E p) :=
  (Q.comp (lp.evalCLM ℝ (fun _ : ℕ => E) p 0)).toLinearMap.ker

private theorem regionKernelSequence_zero (Q : E →L[ℝ] E) (f : RegionKernelSequence p Q) :
    Q (f.val 0) = 0 := f.property

private def regionKernelForward (hp : 0 < p.toReal) (Q : E →L[ℝ] E) :
    RegionKernelSequence p Q →ₗ[ℝ] X :=
  ((sequenceMap hp Q).comp (sequenceTail hp) +
    sequenceMap hp (ContinuousLinearMap.id ℝ E - Q)).comp (RegionKernelSequence p Q).subtype

private def regionKernelReverse (hp : 0 < p.toReal) (Q : E →L[ℝ] E)
    (hQ : ∀ x, Q (Q x) = Q x) : X →ₗ[ℝ] RegionKernelSequence p Q :=
  LinearMap.codRestrict (RegionKernelSequence p Q) (((sequencePrepend hp).comp (sequenceMap hp Q)) +
    sequenceMap hp (ContinuousLinearMap.id ℝ E - Q)) (fun f => by
      change Q (0 + (f 0 - Q (f 0))) = 0
      rw [zero_add, map_sub, hQ, sub_self])

private theorem regionKernelForward_apply (hp : 0 < p.toReal) (Q : E →L[ℝ] E)
    (f : RegionKernelSequence p Q) (n : ℕ) :
    regionKernelForward hp Q f n = Q (f.val (n+1)) + (f.val n - Q (f.val n)) := rfl

private theorem regionKernelReverse_zero (hp : 0 < p.toReal) (Q : E →L[ℝ] E)
    (hQ : ∀ x, Q (Q x) = Q x) (f : X) :
    (regionKernelReverse hp Q hQ f).val 0 = f 0 - Q (f 0) := zero_add _

private theorem regionKernelReverse_succ (hp : 0 < p.toReal) (Q : E →L[ℝ] E)
    (hQ : ∀ x, Q (Q x) = Q x) (f : X) (n : ℕ) :
    (regionKernelReverse hp Q hQ f).val (n+1) = Q (f n) + (f (n+1) - Q (f (n+1))) := rfl

private theorem regionKernelForward_bound (hp : 0 < p.toReal) (Q : E →L[ℝ] E)
    (f : RegionKernelSequence p Q) : ‖regionKernelForward hp Q f‖ ≤ 2 * (1 + ‖Q‖) * ‖f‖ := by
  let R := ContinuousLinearMap.id ℝ E - Q
  have hR : ‖R‖ ≤ 1+‖Q‖ :=
    (norm_sub_le (ContinuousLinearMap.id ℝ E) Q).trans
      (add_le_add (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := E)) le_rfl)
  change ‖sequenceMap hp Q (sequenceTail hp f.val) + sequenceMap hp R f.val‖ ≤ _
  calc
    _ ≤ ‖sequenceMap hp Q (sequenceTail hp f.val)‖ + ‖sequenceMap hp R f.val‖ := norm_add_le _ _
    _ ≤ ‖Q‖ * ‖f‖ + (1+‖Q‖) * ‖f‖ :=
      add_le_add ((norm_sequenceMap_le hp Q _).trans
        (mul_le_mul_of_nonneg_left (norm_sequenceTail_le hp _) (norm_nonneg _)))
        ((norm_sequenceMap_le hp R _).trans (mul_le_mul_of_nonneg_right hR (norm_nonneg _)))
    _ ≤ _ := by nlinarith [norm_nonneg f]

private theorem regionKernelReverse_bound (hp : 0 < p.toReal) (Q : E →L[ℝ] E)
    (hQ : ∀ x, Q (Q x) = Q x) (f : X) :
    ‖regionKernelReverse hp Q hQ f‖ ≤ 3 * (1 + ‖Q‖) * ‖f‖ := by
  let R := ContinuousLinearMap.id ℝ E - Q
  have hR : ‖R‖ ≤ 1+‖Q‖ :=
    (norm_sub_le (ContinuousLinearMap.id ℝ E) Q).trans
      (add_le_add (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := E)) le_rfl)
  change ‖sequencePrepend hp (sequenceMap hp Q f) + sequenceMap hp R f‖ ≤ _
  calc
    _ ≤ ‖sequencePrepend hp (sequenceMap hp Q f)‖ + ‖sequenceMap hp R f‖ := norm_add_le _ _
    _ ≤ ‖Q‖ * ‖f‖ + (1+‖Q‖) * ‖f‖ := by
      rw [norm_sequencePrepend]
      exact add_le_add (norm_sequenceMap_le hp Q f)
        ((norm_sequenceMap_le hp R _).trans (mul_le_mul_of_nonneg_right hR (norm_nonneg _)))
    _ ≤ _ := by nlinarith [norm_nonneg f, mul_nonneg (norm_nonneg Q) (norm_nonneg f)]

private def regionKernelShiftLinear (hp : 0 < p.toReal) (Q : E →L[ℝ] E)
    (hQ : ∀ x, Q (Q x) = Q x) : RegionKernelSequence p Q ≃ₗ[ℝ] X where
  __ := regionKernelForward hp Q
  invFun := regionKernelReverse hp Q hQ
  left_inv f := by
    apply Subtype.ext
    apply lp.ext
    funext n
    change (regionKernelReverse hp Q hQ (regionKernelForward hp Q f)).val n = f.val n
    cases n with
    | zero =>
      rw [regionKernelReverse_zero, regionKernelForward_apply]
      simp_rw [map_add, map_sub, hQ, sub_self, add_zero, regionKernelSequence_zero, sub_zero]
      abel
    | succ n =>
      rw [regionKernelReverse_succ, regionKernelForward_apply, regionKernelForward_apply]
      simp_rw [map_add, map_sub, hQ, sub_self, add_zero]
      abel
  right_inv f := by
    apply lp.ext
    funext n
    change regionKernelForward hp Q (regionKernelReverse hp Q hQ f) n = f n
    cases n with
    | zero =>
      rw [regionKernelForward_apply, regionKernelReverse_succ, regionKernelReverse_zero]
      simp_rw [map_add, map_sub, hQ, sub_self, add_zero]
      abel
    | succ n =>
      rw [regionKernelForward_apply, regionKernelReverse_succ, regionKernelReverse_succ]
      simp_rw [map_add, map_sub, hQ, sub_self, add_zero]
      abel

/-- Keep the range coordinates in place and shift the kernel coordinates back one position. -/
def regionKernelShift (hp : 0 < p.toReal) (Q : E →L[ℝ] E) (hQ : ∀ x, Q (Q x) = Q x) :
    RegionKernelSequence p Q ≃L[ℝ] X :=
  (regionKernelShiftLinear hp Q hQ).toContinuousLinearEquivOfBounds (2 * (1 + ‖Q‖))
    (3 * (1 + ‖Q‖)) (regionKernelForward_bound hp Q) (regionKernelReverse_bound hp Q hQ)

theorem regionKernelShift_apply (hp : 0 < p.toReal) (Q : E →L[ℝ] E)
    (hQ : ∀ x, Q (Q x) = Q x) (f : RegionKernelSequence p Q) (n : ℕ) :
    regionKernelShift hp Q hQ f n = Q (f.val (n+1)) + (f.val n - Q (f.val n)) :=
  regionKernelForward_apply hp Q f n

theorem regionKernelShift_symm_zero (hp : 0 < p.toReal) (Q : E →L[ℝ] E)
    (hQ : ∀ x, Q (Q x) = Q x) (f : X) :
    ((regionKernelShift hp Q hQ).symm f).val 0 = f 0 - Q (f 0) :=
  regionKernelReverse_zero hp Q hQ f

theorem regionKernelShift_symm_succ (hp : 0 < p.toReal) (Q : E →L[ℝ] E)
    (hQ : ∀ x, Q (Q x) = Q x) (f : X) (n : ℕ) :
    ((regionKernelShift hp Q hQ).symm f).val (n+1) = Q (f n) + (f (n+1) - Q (f (n+1))) :=
  regionKernelReverse_succ hp Q hQ f n

theorem norm_regionKernelShift_le (hp : 0 < p.toReal) (Q : E →L[ℝ] E)
    (hQ : ∀ x, Q (Q x) = Q x) :
    ‖(regionKernelShift hp Q hQ).toContinuousLinearMap‖ ≤ 2 * (1 + ‖Q‖) :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) (regionKernelForward_bound hp Q)

theorem norm_regionKernelShift_symm_le (hp : 0 < p.toReal) (Q : E →L[ℝ] E)
    (hQ : ∀ x, Q (Q x) = Q x) :
    ‖(regionKernelShift hp Q hQ).symm.toContinuousLinearMap‖ ≤ 3 * (1 + ‖Q‖) :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) (regionKernelReverse_bound hp Q hQ)

end ShowcaseProofs.D
