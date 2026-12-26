module

public import Lean_Code.Update.Positive
public import Lean_Code.Update.PairedCorrection

@[expose] public section

/-!
# Norm convergence of the corrected prefixes

The local map for batch k reads the old active indicator and writes a linear
combination of the fresh unit indicators. The old indicator is fixed by the
transpose at the start of the batch and the fresh ones are fixed by the primal
at the end. Consequently the prefix commutes with every completed correction.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Filter
open scoped ENNReal Topology BigOperators ComplexOrder

namespace PositiveBiorthogonal.VaryingData

variable {𝕜 : Type*} [RCLike 𝕜] {p q : ℝ≥0∞}
  [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q]
  (C : VaryingData 𝕜 p q)

theorem rawProjection_comp (m n : ℕ) (f : L 𝕜 p) :
    C.rawProjection m (C.rawProjection n f) = C.rawProjection (min m n) f :=
  (StructuredBases.ofPositiveBiorthogonal C.rawBasis).proj_comp m n f

/-- At the start of a batch, averaging preserves the functional of the correction. -/
theorem localS_on_stage (k : ℕ) (f : L 𝕜 p) :
    C.localS k (C.rawProjection (C.stage k).totalCount f) = C.localS k f := by
  have h : (C.stage k).part.averageCLM (q := p)
      ((C.stage k).part.indicator : L 𝕜 q) = (C.stage k).part.indicator := by
    rw [ActivePartition.indicator_sum]
    simp only [map_sum, ActivePartition.averageCLM_indicator]
  simp only [localS, PositiveBiorthogonal.localS, smul_apply, rankPair_apply,
    C.rawProjection_stage, ActivePartition.averageCLM_paired, h]

/-- At the end of a batch, averaging fixes the output of the correction. -/
theorem stage_on_localS (k : ℕ) (f : L 𝕜 p) :
    C.rawProjection (C.stage (k + 1)).totalCount (C.localS k f) = C.localS k f := by
  have h (j : Fin (2 * C.batchSize k)) :
      (C.stage (k + 1)).part.averageCLM (q := q)
        (((C.fresh k).cell j).indicator : L 𝕜 p) = ((C.fresh k).cell j).indicator := by
    apply ActivePartition.averageCLM_fixed_of_cellwise
    apply ActivePartition.gridUnit_cellwise
    rw [(C.stage (k + 1)).units_eq, C.stage_activeCount_succ, prefixUnits_add]
    exact Finset.mem_union.mpr (.inr (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  simp only [localS, localS_apply, C.rawProjection_stage, UnitBlock.transfer, map_smul, map_sum, h]

theorem raw_commutes_localS {k n : ℕ} (hn : (C.stage (k + 1)).totalCount ≤ n) :
    C.rawProjection n * C.localS k = C.localS k * C.rawProjection n := by
  have hk : (C.stage k).totalCount ≤ n :=
    (C.stage_totalCount_strictMono (Nat.lt_succ_self k)).le.trans hn
  apply ContinuousLinearMap.ext
  intro f
  change C.rawProjection n (C.localS k f) = C.localS k (C.rawProjection n f)
  calc
    _ = C.rawProjection n (C.rawProjection (C.stage (k + 1)).totalCount (C.localS k f)) := by
      rw [C.stage_on_localS]
    _ = C.localS k f := by rw [C.rawProjection_comp, min_eq_right hn, C.stage_on_localS]
    _ = C.localS k (C.rawProjection (C.stage k).totalCount (C.rawProjection n f)) := by
      rw [C.rawProjection_comp, min_eq_left hk, C.localS_on_stage]
    _ = _ := C.localS_on_stage k _

/-- Remove a commuting head from a series and bound the resulting commutator. -/
theorem commutator_le_tail {E : Type*} [NormedRing E] (T A : E) (u : ℕ → E)
    (k : ℕ) (h : ∀ i < k, T * u i = u i * T) :
    ‖T * A - A * T‖ ≤ 2 * ‖T‖ * ‖A - ∑ i ∈ Finset.range k, u i‖ := by
  let H := ∑ i ∈ Finset.range k, u i
  have hH : T * H = H * T := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i hi => h i (Finset.mem_range.mp hi)
  have he : T * A - A * T = T * (A - H) - (A - H) * T := by
    rw [mul_sub, sub_mul, hH]
    abel
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  exact (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans_eq (by unfold H; ring)

theorem sumS_tail_bound (k : ℕ) :
    ‖C.sumS - ∑ i ∈ Finset.range k, C.localS i‖ ≤ (1 / 2 : ℝ) ^ k * C.ρ := by
  have hs : C.sumS - ∑ i ∈ Finset.range k, C.localS i = ∑' i, C.localS (i + k) := by
    exact sub_eq_iff_eq_add'.mpr (C.localS_summable.sum_add_tsum_nat_add k).symm
  rw [hs]
  refine tsum_of_norm_bounded (C.tolerance_hasSum.mul_left ((1 / 2 : ℝ) ^ k)) ?_
  intro i
  refine (C.local_norms_lt (i + k)).1.le.trans_eq ?_
  unfold tolerance
  rw [show i + k + 1 = k + (i + 1) by omega, pow_add]
  ring

theorem transported_sub_raw (n : ℕ) :
    P C.transportedBasis n - C.rawProjection n =
      C.U.symm.toContinuousLinearMap *
        (C.rawProjection n * C.sumS - C.sumS * C.rawProjection n) := by
  rw [transportedBasis, SchauderBasis.transport_projection, C.rawBasis_projection]
  apply ContinuousLinearMap.ext
  intro f
  change C.U.symm (C.rawProjection n (C.U f)) - C.rawProjection n f =
    C.U.symm (C.rawProjection n (C.sumS f) - C.sumS (C.rawProjection n f))
  apply C.U.injective
  rw [map_sub, C.U.apply_symm_apply, C.U.apply_symm_apply, C.U_apply, C.U_apply, map_add]
  abel

theorem transported_difference_bound (n : ℕ) (hn : 0 < n) :
    ‖P C.transportedBasis n - C.rawProjection n‖ ≤
      (1 - C.ρ)⁻¹ * (2 * (1 + C.ρ) * ((1 / 2 : ℝ) ^ (C.locate n) * C.ρ)) := by
  have h (i : ℕ) (hi : i < C.locate n) : C.rawProjection n * C.localS i =
      C.localS i * C.rawProjection n :=
    C.raw_commutes_localS ((C.stage_totalCount_strictMono.monotone hi).trans (C.locate_lower n hn))
  rw [C.transported_sub_raw]
  refine (norm_mul_le _ _).trans (mul_le_mul C.U_inverse_norm ?_ (norm_nonneg _)
    (inv_nonneg.mpr (sub_nonneg.mpr C.ρ_lt_one.le)))
  refine (commutator_le_tail _ _ _ _ h).trans ?_
  have hρ := C.ρ_pos
  gcongr
  · exact C.rawProjection_bound n
  · exact C.sumS_tail_bound _

theorem transported_norm_tendsto :
    Tendsto (fun n => ‖P C.transportedBasis n‖) atTop (𝓝 1) := by
  have hpow : Tendsto (fun n => (1 / 2 : ℝ) ^ C.locate n) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp C.locate_tendsto
  have hbound : Tendsto (fun n => (1 - C.ρ)⁻¹ *
      (2 * (1 + C.ρ) * ((1 / 2 : ℝ) ^ C.locate n * C.ρ))) atTop (𝓝 0) := by
    simpa using ((hpow.mul_const C.ρ).const_mul (2 * (1 + C.ρ))).const_mul (1 - C.ρ)⁻¹
  apply C.rawProjection_norm_tendsto.congr_dist
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [dist_comm]
  exact (dist_norm_norm_le _ _).trans (C.transported_difference_bound n hn)

end PositiveBiorthogonal.VaryingData

namespace SCSUpdate

private theorem perturbation_margin {t ε : ℝ} (ht : 0 < t) (h1 : t ≤ 1 / 8)
    (he : t ≤ ε / 8) :
    ((1 + t) / (1 - t)) * (1 + t) ≤ 1 + ε / 2 := by
  calc
    _ ≤ 1 + 4 * t := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < 1 - t)]
      nlinarith [mul_nonneg ht.le (show 0 ≤ 1 - 5 * t by linarith)]
    _ ≤ _ := by linarith

/-- The basis with positive coordinates and, for finite q, its dual norm basis
have pointwise equal projection norms. This includes p = 1 with q = ∞. -/
theorem pairedConstruction : PairedConstruction := by
  intro 𝕜 i p q ip iq hp hpq ε hε
  let : ENNReal.HolderConjugate p q := PositiveBiorthogonal.Basic.conjugate_instance hpq
  let t := min ε 1 / 8
  have ht : 0 < t := by unfold t; positivity
  have h1 : t ≤ 1 / 8 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have he : t ≤ ε / 8 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  let C : PositiveBiorthogonal.VaryingData 𝕜 p q := ⟨hp.ne, t, ht, by linarith⟩
  refine ⟨StructuredBases.ofPositiveBiorthogonal C.transportedBasis, C.positiveCoefficient,
    C.transportedBasis_represents, C.positiveCoefficient_nonnegative, ?_, ?_⟩
  · refine ⟨fun n => ‖PositiveBiorthogonal.P C.transportedBasis n‖ - 1, ?_, ?_⟩
    · simpa only [sub_self] using C.transported_norm_tendsto.sub_const 1
    · intro n _
      rw [StructuredBases.ofPositiveBiorthogonal_proj]
      constructor
      · exact le_of_eq (by ring)
      · have hb := (C.transported_projection_bound n).trans (perturbation_margin ht h1 he)
        linarith
  · intro hq
    let d := PositiveBiorthogonal.dualBasisOfDense C.transportedBasis C.positiveCoefficient
      C.transportedBasis_represents (C.positiveCoefficient_dense hq.ne)
    refine ⟨StructuredBases.ofPositiveBiorthogonal d, fun _ => rfl, fun n => ?_⟩
    exact PositiveBiorthogonal.dualProjection_norm _ _ C.transportedBasis_represents n

end SCSUpdate
