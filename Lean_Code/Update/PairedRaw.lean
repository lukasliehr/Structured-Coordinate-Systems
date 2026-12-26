module

public import Lean_Code.Update.PairedStages

@[expose] public section

/-!
# Raw paired basis

Adapt the arguments of PositiveBiorthogonal.RawProjections through RawBasis.
The sharp cut estimate uses the tolerance of the current batch. Its uniform
corollary suffices for the dense span criterion.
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

def rawProjection (n : ℕ) : L 𝕜 p →L[𝕜] L 𝕜 p :=
  initialProjection C.rawVector (fun j => representedFunctional (C.rawCoefficient j)) n

@[simp] theorem rawProjection_zero : C.rawProjection 0 = 0 := by
  simp [rawProjection, initialProjection]

theorem rawProjection_succ (n : ℕ) :
    C.rawProjection (n + 1) = C.rawProjection n + rankPair (C.rawVector n) (C.rawCoefficient n) :=
  Finset.sum_range_succ _ n

theorem rawProjection_one : C.rawProjection 1 = rootPartition.averageCLM (𝕜 := 𝕜) (p := p) (q := q) := by
  rw [show 1 = 0 + 1 from rfl, C.rawProjection_succ, C.rawProjection_zero,
    C.rawVector_zero, C.rawCoefficient_zero, zero_add]
  have he : rootPartition.averageCLM (𝕜 := 𝕜) (p := p) (q := q) =
      (gridUnit 0).averageCLM (q := q) := by
    change (∑ i : Fin 1, (gridUnit 0).averageCLM (𝕜 := 𝕜) (p := p) (q := q)) = _
    rw [Fin.sum_univ_one]
  rw [he]
  simp [IntervalCell.averageCLM, rankPair, gridUnit, IntervalCell.length]

theorem rawProjection_block (k t : ℕ) (ht : t ≤ 3 * C.batchSize k) :
    C.rawProjection ((C.stage k).totalCount + t) = C.rawProjection (C.stage k).totalCount +
      lpPrefix (C.batchVectors k) (C.batchCoefficients k) t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have ht' : t < 3 * C.batchSize k := by omega
    let j : Fin (3 * C.batchSize k) := ⟨t, ht'⟩
    have hv := C.rawVector_batch k j
    have hg := C.rawCoefficient_batch k j
    have hp := lpPrefix_succ (C.batchVectors k) (C.batchCoefficients k) j
    change C.rawVector ((C.stage k).totalCount + t) = C.batchVectors k j at hv
    change C.rawCoefficient ((C.stage k).totalCount + t) = C.batchCoefficients k j at hg
    change lpPrefix (C.batchVectors k) (C.batchCoefficients k) (t + 1) =
      lpPrefix (C.batchVectors k) (C.batchCoefficients k) t + rankPair (C.batchVectors k j) (C.batchCoefficients k j) at hp
    change C.rawProjection ((C.stage k).totalCount + t + 1) = _
    rw [C.rawProjection_succ, hv, hg, ih (by omega), hp, add_assoc]

theorem stage_average_succ (k : ℕ) :
    (C.stage (k + 1)).part.averageCLM (𝕜 := 𝕜) (p := p) (q := q) =
      (C.trace k).averages (q := q) (C.batchSize k) + (C.fresh k).averageCLM (q := q) := by
  have he : (C.trace k).averages (𝕜 := 𝕜) (p := p) (q := q) (C.batchSize k) =
      ((C.trace k).state (Fin.last (C.batchSize k))).averageCLM (q := q) := by
    simp only [RefinementTrace.averages, min_self]
    rfl
  rw [he]
  exact (C.stage k).extendAfter_average (C.trace k) rfl

theorem batch_end_projection (k : ℕ) :
    (C.stage k).part.averageCLM (q := q) +
      lpPrefix (C.batchVectors k) (C.batchCoefficients k) (3 * C.batchSize k) =
        (C.stage (k + 1)).part.averageCLM (q := q) := by
  have h := (C.aux k).batch_final_projection (lt_of_lt_of_le (by decide : 0 < 2) (C.batchSize_ge_two k))
    (C.trace k) (C.fresh k) (C.scale k : 𝕜)
  change (C.stage k).part.averageCLM (q := q) +
    lpPrefix (C.batchVectors k) (C.batchCoefficients k) (3 * C.batchSize k) =
      (C.trace k).averages (q := q) (C.batchSize k) + (C.fresh k).averageCLM (q := q) at h
  exact h.trans (C.stage_average_succ k).symm

theorem rawProjection_stage (k : ℕ) :
    C.rawProjection (C.stage k).totalCount = (C.stage k).part.averageCLM (q := q) := by
  induction k with
  | zero => exact C.rawProjection_one
  | succ k ih =>
    rw [C.stage_totalCount_succ, C.rawProjection_block k _ le_rfl, ih]
    exact C.batch_end_projection k

theorem rawProjection_batch_bound (n : ℕ) (hn : 0 < n) :
    ‖C.rawProjection n‖ ≤ 1 + C.δ (C.locate n) + C.δ (C.locate n) := by
  have h := C.batch_bound (C.locate n) (C.offset n).val (C.offset n).isLt.le
  rw [← C.rawProjection_stage, ← C.rawProjection_block _ _ (C.offset n).isLt.le] at h
  rw [← C.flatten_index n hn] at h
  exact h

theorem rawProjection_bound (n : ℕ) : ‖C.rawProjection n‖ ≤ 1 + C.ρ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [C.rawProjection_zero, norm_zero]
    linarith [C.ρ_pos]
  · exact (C.rawProjection_batch_bound n hn).trans (by linarith [C.δ_le (C.locate n)])

theorem stage_cell_count_eq_totalCount (k : ℕ) : (C.stage k).part.R = (C.stage k).totalCount := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [C.stage_cell_count_succ, C.stage_totalCount_succ, ← ih]
    change (C.stage k).part.R * (C.steps k + 1) + 2 * ((C.stage k).part.R * C.steps k) =
      (C.stage k).part.R + 3 * ((C.stage k).part.R * C.steps k)
    ring

theorem raw_biorthogonal_on_stage (k : ℕ) (i j : Fin (C.stage k).part.R) :
    pairing (C.rawVector i.val) (C.rawCoefficient j.val) = if i = j then 1 else 0 := by
  apply (C.stage k).part.biorthogonal_of_projection C.rawVector C.rawCoefficient
  rw [C.stage_cell_count_eq_totalCount]
  exact C.rawProjection_stage k

theorem raw_biorthogonal (i j : ℕ) :
    pairing (C.rawVector i) (C.rawCoefficient j) = if i = j then 1 else 0 := by
  let k := max i j
  have hi : i < (C.stage k).part.R := by
    rw [C.stage_cell_count_eq_totalCount]
    exact lt_of_le_of_lt (le_max_left i j) (lt_of_lt_of_le (Nat.lt_succ_self k) (C.stage_totalCount_lower k))
  have hj : j < (C.stage k).part.R := by
    rw [C.stage_cell_count_eq_totalCount]
    exact lt_of_le_of_lt (le_max_right i j) (lt_of_lt_of_le (Nat.lt_succ_self k) (C.stage_totalCount_lower k))
  simpa only [Fin.mk.injEq] using C.raw_biorthogonal_on_stage k ⟨i, hi⟩ ⟨j, hj⟩

def rawDualProjection (n : ℕ) : L 𝕜 q →L[𝕜] L 𝕜 q :=
  initialProjection C.rawCoefficient (fun i => representedFunctional (C.rawVector i)) n

theorem rawDualProjection_stage (k : ℕ) :
    C.rawDualProjection (C.stage k).totalCount = (C.stage k).part.averageCLM (q := p) := by
  apply ContinuousLinearMap.ext
  intro g
  apply sub_eq_zero.mp
  apply pairing_separates_right (p := p)
  intro f
  rw [pairing_sub_right]
  apply sub_eq_zero.mpr
  change pairing f (initialProjection C.rawCoefficient
    (fun i => representedFunctional (C.rawVector i)) (C.stage k).totalCount g) = _
  rw [← initialProjection_paired]
  change pairing (C.rawProjection (C.stage k).totalCount f) g = _
  rw [C.rawProjection_stage, ActivePartition.averageCLM_paired]

theorem stage_cell_mem_rawVector_span (k : ℕ) (i : Fin (C.stage k).part.R) :
    ((C.stage k).part.cell i).indicator ∈ Submodule.span 𝕜 (Set.range C.rawVector) := by
  rw [← (C.stage k).part.averageCLM_indicator (q := q) i, ← C.rawProjection_stage]
  exact initialProjection_mem_span _ _ _ _

theorem stage_cell_mem_rawCoefficient_span (k : ℕ) (i : Fin (C.stage k).part.R) :
    ((C.stage k).part.cell i).indicator ∈ Submodule.span 𝕜 (Set.range C.rawCoefficient) := by
  rw [← (C.stage k).part.averageCLM_indicator (q := p) i, ← C.rawDualProjection_stage]
  exact initialProjection_mem_span _ _ _ _

theorem stage_mesh_eventually (z : ℤ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k in atTop, z ∈ (C.stage k).part.units ∧
      ∀ i : Fin (C.stage k).part.R,
        ((C.stage k).part.cell i).carrier ⊆ (gridUnit z).carrier →
        ((C.stage k).part.cell i).length < ε := by
  obtain ⟨k₀, hk₀⟩ := (C.stage_unit_eventually z).exists
  have he : ∀ᶠ r in atTop, z ∈ (C.stage (k₀ + r)).part.units ∧
      ∀ i : Fin (C.stage (k₀ + r)).part.R,
        ((C.stage (k₀ + r)).part.cell i).carrier ⊆ (gridUnit z).carrier →
        ((C.stage (k₀ + r)).part.cell i).length < ε := by
    filter_upwards [ConstructionData.mesh_decay_tendsto_zero.eventually (gt_mem_nhds hε)] with r hr
    exact ⟨C.stage_units_mono (Nat.le_add_right k₀ r) hk₀,
      fun i hi => (C.stage_mesh_decay k₀ r z hk₀ i hi).trans_lt hr⟩
  rw [← map_add_atTop_eq_nat k₀]
  change ∀ᶠ r in atTop, z ∈ (C.stage (r + k₀)).part.units ∧ _
  filter_upwards [he] with r hr
  exact (congrArg (fun n : ℕ => z ∈ (C.stage n).part.units ∧
    ∀ i : Fin (C.stage n).part.R,
      ((C.stage n).part.cell i).carrier ⊆ (gridUnit z).carrier →
      ((C.stage n).part.cell i).length < ε) (Nat.add_comm k₀ r)).mp hr

theorem eventually_mem_insideUnion (D : IntervalCell) (x : ℝ)
    (hx : x ∈ Ioo D.left D.right) :
    ∀ᶠ k in atTop, x ∈ (C.stage k).part.insideUnion D := by
  obtain ⟨z, hz⟩ := gridUnit_cover x
  have hε : 0 < min (x - D.left) (D.right - x) := lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)
  filter_upwards [C.stage_mesh_eventually z _ hε] with k hk
  have hxA := (C.stage k).part.gridUnit_subset_active z hk.1 hz
  change x ∈ ⋃ u ∈ (C.stage k).part.units, (gridUnit u).carrier at hxA
  rw [← (C.stage k).part.cover] at hxA
  obtain ⟨i, hi⟩ := mem_iUnion.mp hxA
  obtain ⟨u, hu, hU⟩ := (C.stage k).part.in_grid i
  have huz : u = z := by
    by_contra hne
    exact Set.disjoint_left.mp (gridUnit_disjoint hne) (hU hi) hz
  subst u
  have hsub := IntervalCell.subset_of_mem_length_lt ((C.stage k).part.cell i) D x hi (hk.2 i hU)
  exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨((C.stage k).part.mem_insideCells D i).mpr hsub, hi⟩⟩

theorem insideUnion_missing_measure_tendsto (D : IntervalCell) :
    Tendsto (fun k => volume (symmDiff ((C.stage k).part.insideUnion D) D.carrier)) atTop (𝓝 0) := by
  have h := tendsto_measure_of_ae_tendsto_indicator (μ := volume) atTop
    (A := (∅ : Set ℝ)) MeasurableSet.empty
    (fun k => ((C.stage k).part.insideUnion_measurable D).symmDiff D.measurable)
    D.measurable D.measure_ne_top
    (Eventually.of_forall fun k => by
      rw [symmDiff_of_le ((C.stage k).part.insideUnion_subset D)]
      exact sdiff_subset) ?_
  · simpa only [measure_empty] using h
  · have hne : ∀ᵐ x : ℝ, x ≠ D.right := by
      rw [ae_iff]
      simp
    filter_upwards [hne] with x hxne
    by_cases hx : x ∈ D.carrier
    · have hxo : x ∈ Ioo D.left D.right := ⟨hx.1, lt_of_le_of_ne hx.2 hxne⟩
      filter_upwards [C.eventually_mem_insideUnion D x hxo] with k hk
      simp [mem_symmDiff, hx, hk]
    · exact Eventually.of_forall fun k => by
        have hk : x ∉ (C.stage k).part.insideUnion D := fun h => hx ((C.stage k).part.insideUnion_subset D h)
        simp [mem_symmDiff, hx, hk]

theorem insideUnion_indicator_tendsto {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : r ≠ ∞)
    (D : IntervalCell) :
    Tendsto (fun k => indicatorConstLp r ((C.stage k).part.insideUnion_measurable D)
      ((C.stage k).part.insideUnion_finite D) (1 : 𝕜)) atTop (𝓝 (D.indicator : L 𝕜 r)) :=
  tendsto_indicatorConstLp_set hr (C.insideUnion_missing_measure_tendsto D)

theorem stage_cells_dense {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : r ≠ ∞)
    (W : Submodule 𝕜 (L 𝕜 r))
    (hW : ∀ k (i : Fin (C.stage k).part.R), ((C.stage k).part.cell i).indicator ∈ W) :
    Dense (W : Set (L 𝕜 r)) := by
  rw [dense_iff_closure_eq]
  change (↑W.topologicalClosure : Set (L 𝕜 r)) = Set.univ
  have he : W.topologicalClosure = ⊤ := eq_top_of_closed_contains_intervals hr _
    (Submodule.isClosed_topologicalClosure _) (fun D => by
      apply (Submodule.isClosed_topologicalClosure W).mem_of_tendsto (C.insideUnion_indicator_tendsto hr D)
      exact Eventually.of_forall fun k => Submodule.le_topologicalClosure _
        ((C.stage k).part.insideUnion_indicator_mem D W (hW k)))
  rw [he]
  rfl

theorem rawVector_dense : Dense (Submodule.span 𝕜 (Set.range C.rawVector) : Set (L 𝕜 p)) :=
  C.stage_cells_dense C.hpfin _ C.stage_cell_mem_rawVector_span

theorem rawCoefficient_dense (hq : q ≠ ∞) :
    Dense (Submodule.span 𝕜 (Set.range C.rawCoefficient) : Set (L 𝕜 q)) :=
  C.stage_cells_dense hq _ C.stage_cell_mem_rawCoefficient_span

def rawBasis : SchauderBasis 𝕜 p :=
  basisOfDenseSpan C.rawVector (fun n => representedFunctional (C.rawCoefficient n))
    (fun i j => by rw [representedFunctional_apply]; exact C.raw_biorthogonal i j)
    C.rawVector_dense (1 + C.ρ) C.rawProjection_bound

@[simp] theorem rawBasis_projection (n : ℕ) : P C.rawBasis n = C.rawProjection n := rfl

theorem rawProjection_norm_tendsto :
    Tendsto (fun n => ‖C.rawProjection n‖) atTop (𝓝 1) := by
  have hδ : Tendsto (fun n => C.δ (C.locate n)) atTop (𝓝 0) :=
    C.δ_tendsto_zero.comp C.locate_tendsto
  have hu : Tendsto (fun n => 1 + C.δ (C.locate n) + C.δ (C.locate n)) atTop (𝓝 1) := by
    simpa using (hδ.const_add 1).add hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact StructuredBases.one_le_norm_proj (StructuredBases.ofPositiveBiorthogonal C.rawBasis) hn
  · exact (eventually_gt_atTop 0).mono fun n => C.rawProjection_batch_bound n

end VaryingData
end PositiveBiorthogonal
