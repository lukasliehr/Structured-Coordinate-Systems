module

public import Mathlib

@[expose] public section

/-! The cumulative-volume coordinate and quantile for a bounded measurable region. -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal

namespace ShowcaseProofs.D

def regionCumulative (W : Set ℝ) (x : ℝ) : ℝ :=
  (volume.restrict W).real (Iic x)

theorem regionCumulative_monotone (W : Set ℝ) (hfin : volume W ≠ ∞) :
    Monotone (regionCumulative W) := by
  let : IsFiniteMeasure (volume.restrict W) := ⟨by simpa using hfin.lt_top⟩
  intro x y hxy
  exact measureReal_mono (Iic_subset_Iic.mpr hxy)

theorem regionCumulative_lipschitz (W : Set ℝ) (hfin : volume W ≠ ∞) :
    LipschitzWith 1 (regionCumulative W) := by
  let μ := volume.restrict W
  let : IsFiniteMeasure μ := ⟨by simpa [μ] using hfin.lt_top⟩
  have hinc (x y : ℝ) (hxy : x ≤ y) :
      regionCumulative W y = regionCumulative W x + μ.real (Ioc x y) := by
    have hu : Iic y = Iic x ∪ Ioc x y := by
      ext t
      simp only [mem_Iic, mem_union, mem_Ioc]
      constructor
      · intro hy
        rcases le_or_gt t x with hx | hx
        · exact Or.inl hx
        · exact Or.inr ⟨hx,hy⟩
      · exact fun h => h.elim (fun hx => hx.trans hxy) And.right
    change μ.real (Iic y) = μ.real (Iic x) + μ.real (Ioc x y)
    rw [hu]
    have hd : Disjoint (Iic x) (Ioc x y) :=
      disjoint_left.mpr (fun _ h₁ h₂ => h₂.1.not_ge h₁)
    exact measureReal_union hd measurableSet_Ioc (measure_ne_top μ _) (measure_ne_top μ _)
  have hbound (x y : ℝ) (hxy : x ≤ y) : μ.real (Ioc x y) ≤ y - x := by
    change (μ (Ioc x y)).toReal ≤ _
    rw [← ENNReal.toReal_ofReal (sub_nonneg.mpr hxy), ← Real.volume_Ioc]
    exact ENNReal.toReal_mono (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
      (Measure.restrict_le_self _)
  apply LipschitzWith.of_dist_le_mul
  have hmono := regionCumulative_monotone W hfin
  have hle (x y : ℝ) (hxy : x ≤ y) :
      dist (regionCumulative W x) (regionCumulative W y) ≤ dist x y := by
    rw [Real.dist_eq, Real.dist_eq, abs_sub_comm (regionCumulative W x), abs_sub_comm x,
      abs_of_nonneg (sub_nonneg.mpr (hmono hxy)), abs_of_nonneg (sub_nonneg.mpr hxy), hinc x y hxy,
      add_sub_cancel_left]
    exact hbound x y hxy
  intro x y
  rw [NNReal.coe_one, one_mul]
  rcases le_total x y with hxy | hyx
  · exact hle x y hxy
  · rw [dist_comm x, dist_comm (regionCumulative W x)]
    exact hle y x hyx

private theorem regionCumulative_left {W : Set ℝ} {a b : ℝ} (hW : W ⊆ Icc a b) :
    regionCumulative W a = 0 := by
  unfold regionCumulative
  rw [measureReal_def]
  rw [Measure.restrict_apply measurableSet_Iic]
  have hz : (volume : Measure ℝ) (Iic a ∩ W) = 0 :=
    measure_mono_null (t := {a}) (fun x hx => le_antisymm hx.1 (hW hx.2).1) (measure_singleton a)
  simp [hz]

private theorem regionCumulative_right {W : Set ℝ} {a b : ℝ} (hW : W ⊆ Icc a b) :
    regionCumulative W b = (volume W).toReal := by
  unfold regionCumulative
  rw [measureReal_def]
  have hsub : W ⊆ Iic b := fun x hx => (hW hx).2
  rw [Measure.restrict_apply measurableSet_Iic, inter_eq_right.mpr hsub]

/-- The leftmost point with the given cumulative volume, with the input clipped
to the interval of cumulative volumes. -/
def regionQuantile (W : Set ℝ) (a : ℝ) (t : ℝ) : ℝ :=
  sInf {x | a ≤ x ∧ max 0 (min (volume W).toReal t) ≤ regionCumulative W x}

theorem regionQuantile_monotone {W : Set ℝ} {a b : ℝ} (hab : a ≤ b) (hW : W ⊆ Icc a b) :
    Monotone (regionQuantile W a) := by
  intro t u htu
  apply csInf_le_csInf ⟨a,fun x hx => hx.1⟩
  · refine ⟨b, hab, ?_⟩
    rw [regionCumulative_right hW]
    exact max_le ENNReal.toReal_nonneg (min_le_left _ _)
  · intro x hx
    exact ⟨hx.1, (max_le_max le_rfl (min_le_min le_rfl htu)).trans hx.2⟩

private theorem regionQuantile_lower_and_mass {W : Set ℝ} {a b t : ℝ} (hab : a ≤ b)
    (hW : W ⊆ Icc a b) (hfin : volume W ≠ ∞) (ht : t ∈ Icc 0 (volume W).toReal) :
    a ≤ regionQuantile W a t ∧ t ≤ regionCumulative W (regionQuantile W a t) := by
  have hclamp : max 0 (min (volume W).toReal t) = t := by
    rw [min_eq_right ht.2, max_eq_right ht.1]
  have hclosed : IsClosed {x | a ≤ x ∧ max 0 (min (volume W).toReal t) ≤ regionCumulative W x} :=
    isClosed_Ici.inter (isClosed_le continuous_const (regionCumulative_lipschitz W hfin).continuous)
  have hm := hclosed.csInf_mem
    ⟨b, hab, by rw [hclamp, regionCumulative_right hW]; exact ht.2⟩ ⟨a, fun _ hx => hx.1⟩
  refine ⟨hm.1, ?_⟩
  calc
    t = max 0 (min (volume W).toReal t) := hclamp.symm
    _ ≤ regionCumulative W (regionQuantile W a t) := hm.2

theorem regionCumulative_quantile {W : Set ℝ} {a b t : ℝ} (hab : a ≤ b)
    (hW : W ⊆ Icc a b) (hfin : volume W ≠ ∞) (ht : t ∈ Icc 0 (volume W).toReal) :
    regionCumulative W (regionQuantile W a t) = t := by
  apply le_antisymm _ (regionQuantile_lower_and_mass hab hW hfin ht).2
  have hcont := (regionCumulative_lipschitz W hfin).continuous
  obtain ⟨x, hx, hxF⟩ := intermediate_value_Icc hab hcont.continuousOn
    (show t ∈ Icc (regionCumulative W a) (regionCumulative W b) by
      rwa [regionCumulative_left hW, regionCumulative_right hW])
  rw [← hxF]
  apply regionCumulative_monotone W hfin
  apply csInf_le ⟨a, fun _ hx => hx.1⟩
  exact ⟨hx.1, by rw [hxF, min_eq_right ht.2, max_eq_right ht.1]⟩

private theorem regionQuantile_le_iff {W : Set ℝ} {a b t x : ℝ} (hab : a ≤ b)
    (hW : W ⊆ Icc a b) (hfin : volume W ≠ ∞) (ht : t ∈ Ioc 0 (volume W).toReal) :
    regionQuantile W a t ≤ x ↔ t ≤ regionCumulative W x := by
  have ht' : t ∈ Icc 0 (volume W).toReal := ⟨ht.1.le, ht.2⟩
  constructor
  · intro hx
    rw [← regionCumulative_quantile hab hW hfin ht']
    exact regionCumulative_monotone W hfin hx
  · intro hx
    have hax : a ≤ x := by
      by_contra! h
      have : regionCumulative W x ≤ 0 :=
        (regionCumulative_monotone W hfin h.le).trans_eq (regionCumulative_left hW)
      exact ht.1.not_ge (hx.trans this)
    apply csInf_le ⟨a, fun _ hx => hx.1⟩
    exact ⟨hax, by simpa only [min_eq_right ht.2, max_eq_right ht.1.le] using hx⟩

theorem measurePreserving_regionQuantile {W : Set ℝ} {a b : ℝ} (hab : a ≤ b)
    (hW : W ⊆ Icc a b) (hfin : volume W ≠ ∞) :
    MeasurePreserving (regionQuantile W a)
      (volume.restrict (Ioc 0 (volume W).toReal)) (volume.restrict W) := by
  let ν : Measure ℝ := volume.restrict (Ioc 0 (volume W).toReal)
  let G := regionQuantile W a
  let : IsFiniteMeasure ν := ⟨by simp [ν, Real.volume_Ioc]⟩
  have hg : Measurable G := (regionQuantile_monotone hab hW).measurable
  refine ⟨hg, Measure.ext_of_Iic _ _ fun x => ?_⟩
  rw [Measure.map_apply hg measurableSet_Iic]
  have hpre : G ⁻¹' Iic x =ᵐ[ν] Ioc 0 (regionCumulative W x) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    exact propext ((regionQuantile_le_iff hab hW hfin ht).trans ⟨fun h => ⟨ht.1,h⟩, And.right⟩)
  have hsub : Ioc 0 (regionCumulative W x) ⊆ Ioc 0 (volume W).toReal := by
    let : IsFiniteMeasure (volume.restrict W) := ⟨by simpa using hfin.lt_top⟩
    apply Ioc_subset_Ioc le_rfl
    have hh := measureReal_mono (μ := volume.restrict W) (subset_univ (Iic x))
    simpa [regionCumulative, measureReal_def] using hh
  rw [measure_congr hpre]
  change (volume.restrict (Ioc 0 (volume W).toReal)) (Ioc 0 (regionCumulative W x)) = _
  rw [Measure.restrict_apply measurableSet_Ioc, inter_eq_left.mpr hsub, Real.volume_Ioc, sub_zero]
  change ENNReal.ofReal ((volume.restrict W) (Iic x)).toReal = _
  exact ENNReal.ofReal_toReal (ne_top_of_le_ne_top hfin
    ((measure_mono (subset_univ _)).trans_eq (by simp)))

theorem regionCumulative_ae_inverses {W : Set ℝ} {a b : ℝ} (hab : a ≤ b) (hW : W ⊆ Icc a b)
    (hfin : volume W ≠ ∞) :
    let μ := volume.restrict W
    let ν := volume.restrict (Ioc 0 (volume W).toReal)
    let F := regionCumulative W
    let G := regionQuantile W a
    MeasurePreserving F μ ν ∧
      (F ∘ G =ᵐ[ν] id) ∧ (G ∘ F =ᵐ[μ] id) := by
  let μ := volume.restrict W
  let ν := volume.restrict (Ioc 0 (volume W).toReal)
  let F := regionCumulative W
  let G := regionQuantile W a
  have hG : MeasurePreserving G ν μ := measurePreserving_regionQuantile hab hW hfin
  have hF : Measurable F := (regionCumulative_lipschitz W hfin).continuous.measurable
  have hFG : F ∘ G =ᵐ[ν] id := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    exact regionCumulative_quantile hab hW hfin ⟨ht.1.le,ht.2⟩
  have hFmap : Measure.map F μ = ν := by
    rw [← hG.map_eq, Measure.map_map hF hG.measurable, Measure.map_congr hFG, Measure.map_id]
  refine ⟨⟨hF,hFmap⟩, hFG, ?_⟩
  have heq : MeasurableSet {x | (G ∘ F) x = id x} :=
    measurableSet_eq_fun (hG.measurable.comp hF) measurable_id
  change G ∘ F =ᵐ[μ] id
  rw [← hG.map_eq]
  exact (ae_map_iff hG.measurable.aemeasurable heq).mpr (hFG.mono (fun t ht => congrArg G ht))

end ShowcaseProofs.D
