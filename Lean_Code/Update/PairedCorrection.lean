module

public import Lean_Code.Update.PairedRaw

@[expose] public section

/-!
# Paired perturbations

Adapt the action of the summable rank-one corrections and transport from
PositiveBiorthogonal.GlobalCorrection, GlobalAction and Transport. Only the
correction indexed by k acts on the coefficients of batch k.
-/
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators ComplexOrder
namespace PositiveBiorthogonal

namespace VaryingData
variable {𝕜 : Type*} [RCLike 𝕜] {p q : ℝ≥0∞}
  [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q]
  (C : VaryingData 𝕜 p q)

set_option backward.isDefEq.respectTransparency false in
theorem tolerance_hasSum : HasSum C.tolerance C.ρ := by
  have h : HasSum (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1)) 1 := by
    convert! (hasSum_nat_add_iff' 1).mpr
      (hasSum_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num : (1 / 2 : ℝ) < 1)) using 1
    norm_num
  simpa only [tolerance, mul_one] using! h.mul_left C.ρ

theorem localS_summable : Summable C.localS :=
  C.tolerance_hasSum.summable.of_norm_bounded (fun k => (C.local_norms_lt k).1.le)

theorem localR_summable : Summable C.localR :=
  C.tolerance_hasSum.summable.of_norm_bounded (fun k => (C.local_norms_lt k).2.le)

def sumS : L 𝕜 p →L[𝕜] L 𝕜 p := ∑' k, C.localS k

def sumR : L 𝕜 q →L[𝕜] L 𝕜 q := ∑' k, C.localR k

theorem sumS_norm : ‖C.sumS‖ ≤ C.ρ :=
  tsum_of_norm_bounded C.tolerance_hasSum (fun k => (C.local_norms_lt k).1.le)

theorem sumR_norm : ‖C.sumR‖ ≤ C.ρ :=
  tsum_of_norm_bounded C.tolerance_hasSum (fun k => (C.local_norms_lt k).2.le)

theorem sumS_apply (f : L 𝕜 p) : C.sumS f = ∑' k, C.localS k f :=
  (ContinuousLinearMap.apply 𝕜 (L 𝕜 p) f).map_tsum C.localS_summable

theorem sumR_apply (g : L 𝕜 q) : C.sumR g = ∑' k, C.localR k g :=
  (ContinuousLinearMap.apply 𝕜 (L 𝕜 q) g).map_tsum C.localR_summable

theorem sum_paired (f : L 𝕜 p) (g : L 𝕜 q) : pairing (C.sumS f) g = pairing f (C.sumR g) := by
  have hs := ((representedFunctional g).comp (ContinuousLinearMap.apply 𝕜 (L 𝕜 p) f)).hasSum
    C.localS_summable.hasSum
  have hr := ((pairingCLM f).comp (ContinuousLinearMap.apply 𝕜 (L 𝕜 q) g)).hasSum
    C.localR_summable.hasSum
  change HasSum (fun k => representedFunctional g (C.localS k f)) (representedFunctional g (C.sumS f)) at hs
  change HasSum (fun k => pairingCLM f (C.localR k g)) (pairingCLM f (C.sumR g)) at hr
  simp only [representedFunctional_apply, pairingCLM_apply, C.local_paired] at hs hr
  exact hs.unique hr

def U : L 𝕜 p ≃L[𝕜] L 𝕜 p := smallPerturbation C.sumS C.ρ C.sumS_norm C.ρ_lt_one

def V : L 𝕜 q ≃L[𝕜] L 𝕜 q := smallPerturbation C.sumR C.ρ C.sumR_norm C.ρ_lt_one

@[simp] theorem U_apply (f : L 𝕜 p) : C.U f = f + C.sumS f := smallPerturbation_apply _ _ _ _ f

@[simp] theorem V_apply (g : L 𝕜 q) : C.V g = g + C.sumR g := smallPerturbation_apply _ _ _ _ g

theorem U_norm : ‖C.U.toContinuousLinearMap‖ ≤ 1 + C.ρ := smallPerturbation_norm _ _ _ _

theorem V_norm : ‖C.V.toContinuousLinearMap‖ ≤ 1 + C.ρ := smallPerturbation_norm _ _ _ _

theorem U_inverse_norm : ‖C.U.symm.toContinuousLinearMap‖ ≤ (1 - C.ρ)⁻¹ :=
  smallPerturbation_inverse_norm _ _ _ _

theorem V_inverse_norm : ‖C.V.symm.toContinuousLinearMap‖ ≤ (1 - C.ρ)⁻¹ :=
  smallPerturbation_inverse_norm _ _ _ _

theorem UV_paired (f : L 𝕜 p) (g : L 𝕜 q) : pairing (C.U f) g = pairing f (C.V g) := by
  rw [C.U_apply, C.V_apply, pairing_add_left, pairing_add_right, C.sum_paired]

theorem localR_other_auxiliary (l k : ℕ) (hlk : l ≠ k) (j : Fin (2 * C.batchSize k)) :
    C.localR l ((C.fresh k).transfer ((C.aux k).s (C.batchSize k) j)) = 0 := by
  apply localR_zero_of_pairing_zero
  exact pairing_zero_disjoint_support _ _ _ _ (C.fresh_pairwise_disjoint hlk)
    ((C.fresh l).transfer_supported _) ((C.fresh k).transfer_supported _)

theorem localR_haar (l k : ℕ) (j : Fin (C.batchSize k)) :
    C.localR l (((C.trace k).split j).haarPhi : L 𝕜 q) = 0 := by
  apply localR_zero_of_pairing_zero
  obtain ⟨z, hz⟩ := (C.trace k).parent_in_grid j
  exact (C.fresh l).transfer_pairing_haarPhi_grid _ _ z hz

theorem localR_root (l : ℕ) : C.localR l ((gridUnit 0).indicator : L 𝕜 q) = 0 := by
  apply localR_zero_of_pairing_zero
  have hz : 0 ∈ (C.stage l).part.units := by
    rw [(C.stage l).units_eq]
    exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (C.stage l).activeCount_pos, gridEnumeration_zero⟩
  apply pairing_zero_disjoint_support _ _ (C.fresh l).carrier (gridUnit 0).carrier
    ((C.fresh_disjoint l).mono_right ((C.stage l).part.gridUnit_subset_active 0 hz))
    ((C.fresh l).transfer_supported _)
  filter_upwards [(gridUnit 0).coe_indicator (𝕜 := 𝕜) (p := q)] with x hx
  intro hn
  simp [hx, hn]

theorem sumR_root : C.sumR ((gridUnit 0).indicator : L 𝕜 q) = 0 := by
  rw [C.sumR_apply]
  simp only [C.localR_root, tsum_zero]

theorem localR_other_batch (l k : ℕ) (hlk : l ≠ k) (i : Fin (3 * C.batchSize k)) :
    C.localR l (C.batchCoefficients k i) = 0 := by
  change C.localR l (batchCoefficient (fun j => (C.fresh k).transfer ((C.aux k).s (C.batchSize k) j))
    (fun j => ((C.trace k).split j).haarPhi) (C.scale k : 𝕜) ((batchOrder (C.batchSize k)).symm i)) = 0
  generalize (batchOrder (C.batchSize k)).symm i = a
  rcases a with ⟨j, b⟩ | j
  · by_cases hb : b = 0 <;> simp only [batchCoefficient, hb, ↓reduceIte, map_add, map_smul,
      C.localR_other_auxiliary l k hlk, C.localR_haar, smul_zero, add_zero]
  · exact C.localR_other_auxiliary l k hlk _

theorem sumR_batch (k : ℕ) (i : Fin (3 * C.batchSize k)) :
    C.sumR (C.batchCoefficients k i) = C.localR k (C.batchCoefficients k i) := by
  rw [C.sumR_apply]
  exact tsum_eq_single k (fun l hl => C.localR_other_batch l k hl i)

theorem trace_ratio (k : ℕ) (j : Fin (C.batchSize k)) :
    ((C.trace k).split j).ratio = splitTheta (C.steps k) := by
  have h := splittingSchedule_split (C.stage k).part (C.steps k) (C.steps_ge_two k) j
  have hr := congrArg IntervalSplit.ratio h
  rw [geometricSplit_ratio] at hr
  exact hr

theorem V_batch_nonnegative (k : ℕ) (i : Fin (3 * C.batchSize k)) :
    Nonnegative (C.V (C.batchCoefficients k i)) := by
  rw [C.V_apply, C.sumR_batch]
  exact (C.aux k).corrected_batch_nonnegative
    (lt_of_lt_of_le (by decide : 0 < 2) (C.batchSize_ge_two k))
    (C.trace k) (C.fresh k) (C.fresh_disjoint k) (C.scale k) (splitTheta (C.steps k))
    (C.scale_pos k) (splitTheta_pos (C.steps k) (C.steps_ge_two k)).le (C.trace_ratio k) i

theorem V_rawCoefficient_nonnegative (n : ℕ) : Nonnegative (C.V (C.rawCoefficient n)) := by
  by_cases hn : n = 0
  · subst n
    rw [C.rawCoefficient_zero, C.V_apply, C.sumR_root, add_zero]
    exact (gridUnit 0).indicator_nonnegative
  · simp only [rawCoefficient, ite_eq_right hn]
    exact C.V_batch_nonnegative _ _

def transportedBasis : SchauderBasis 𝕜 p := C.rawBasis.transport C.U

def positiveCoefficient (n : ℕ) : L 𝕜 q := C.V (C.rawCoefficient n)

theorem transportedBasis_represents : Represents C.transportedBasis C.positiveCoefficient := by
  intro n f
  change representedFunctional (C.rawCoefficient n) (C.U f) = pairing f (C.V (C.rawCoefficient n))
  rw [representedFunctional_apply, C.UV_paired]

theorem transported_projection_bound (n : ℕ) :
    ‖P C.transportedBasis n‖ ≤ ((1 + C.ρ) / (1 - C.ρ)) * (1 + C.ρ) := by
  rw [transportedBasis, SchauderBasis.transport_projection, C.rawBasis_projection]
  have hK : 0 ≤ 1 + C.ρ := by linarith [C.ρ_pos]
  calc
    ‖C.U.symm.toContinuousLinearMap.comp ((C.rawProjection n).comp C.U.toContinuousLinearMap)‖
        ≤ ‖C.U.symm.toContinuousLinearMap‖ * (‖C.rawProjection n‖ * ‖C.U.toContinuousLinearMap‖) :=
      (C.U.symm.toContinuousLinearMap.opNorm_comp_le _).trans
        (mul_le_mul_of_nonneg_left ((C.rawProjection n).opNorm_comp_le _) (norm_nonneg _))
    _ ≤ (1 - C.ρ)⁻¹ * ((1 + C.ρ) * (1 + C.ρ)) := by
      gcongr
      · exact inv_nonneg.mpr (sub_nonneg.mpr C.ρ_lt_one.le)
      · exact C.U_inverse_norm
      · exact C.rawProjection_bound n
      · exact C.U_norm
    _ = _ := by rw [div_eq_mul_inv]; ring

theorem positiveCoefficient_nonnegative (n : ℕ) : Nonnegative (C.positiveCoefficient n) :=
  C.V_rawCoefficient_nonnegative n

theorem positiveCoefficient_dense (hq : q ≠ ∞) :
    Dense (Submodule.span 𝕜 (Set.range C.positiveCoefficient) : Set (L 𝕜 q)) :=
  dense_span_equiv_image C.rawCoefficient C.V (C.rawCoefficient_dense hq)

end VaryingData
end PositiveBiorthogonal
