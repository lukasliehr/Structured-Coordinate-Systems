module

public import Lean_Code.ShowcaseProofs.D.RegionKernelBasis

@[expose] public section

/-! Counting coordinates for a countable partition of a measurable region. -/

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace ShowcaseProofs.D

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [Fact (1 ≤ p)] in
private theorem ofReal_regionLp_norm_rpow {W : Set ℝ} (hp : 0 < p.toReal) (f : RealRegionLp p W) :
    ENNReal.ofReal (‖f‖ ^ p.toReal) = ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂volume.restrict W := by
  obtain ⟨hp₀, hpTop⟩ := ENNReal.toReal_pos_iff.mp hp
  rw [Lp.norm_def, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp.le,
    ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top f), eLpNorm_eq_lintegral_rpow_enorm_toReal hp₀.ne' hpTop.ne (Lp.aestronglyMeasurable f),
    ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp.ne', ENNReal.rpow_one]

section Partition

variable {W : Set ℝ} (A : ℕ → Set ℝ) (hA : ∀ i, MeasurableSet (A i))
  (hdis : Pairwise (fun i j => Disjoint (A i) (A j)))
  (hsub : ∀ i, A i ⊆ W)
  (hcover : volume.restrict W = Measure.sum (fun i => volume.restrict (A i)))
  (hp : 0 < p.toReal)

include hcover hp in
theorem partition_norm_rpow (f : RealRegionLp p W) :
    (∑' i, ENNReal.ofReal (‖regionLpRestriction (hsub i) f‖ ^ p.toReal)) =
      ENNReal.ofReal (‖f‖ ^ p.toReal) := by
  simp_rw [ofReal_regionLp_norm_rpow hp]
  let F : ℝ → ℝ≥0∞ := fun x => ‖f x‖ₑ ^ p.toReal
  change _ = ∫⁻ x, F x ∂volume.restrict W
  have hsum : (∫⁻ x, F x ∂volume.restrict W) = ∑' i, ∫⁻ x, F x ∂volume.restrict (A i) :=
    (congrArg (fun μ => ∫⁻ x, F x ∂μ) hcover).trans (lintegral_sum_measure F _)
  rw [hsum]
  congr 1
  funext i
  exact lintegral_congr_ae ((regionLpRestriction_ae (hsub i) f).mono fun _ h =>
    congrArg (fun t : ℝ => ‖t‖ₑ ^ p.toReal) h)

def partitionGlueFun (v : ∀ i, RealRegionLp p (A i)) (x : ℝ) : ℝ := by
  classical
  exact if hx : ∃ i, x ∈ A i then v hx.choose x else 0

omit [Fact (1 ≤ p)] in
include hA hdis in
private theorem partitionGlueFun_ae (v : ∀ i, RealRegionLp p (A i)) (i : ℕ) :
    partitionGlueFun A v =ᵐ[volume.restrict (A i)] v i := by
  filter_upwards [ae_restrict_mem (hA i)] with x hx
  have hx' : ∃ j, x ∈ A j := ⟨i,hx⟩
  rw [partitionGlueFun, dite_eq_left hx']
  have he : hx'.choose = i := by
    by_contra hn
    exact Set.disjoint_left.mp (hdis hn) hx'.choose_spec hx
  exact congrArg (fun j : ℕ => v j x) he

include hA hdis hcover hp in
theorem partitionGlueFun_memLp (v : ∀ i, RealRegionLp p (A i))
    (hv : Summable (fun i => ‖v i‖ ^ p.toReal)) :
    MemLp (partitionGlueFun A v) p (volume.restrict W) := by
  let f := partitionGlueFun A v
  have ha (i : ℕ) : f =ᵐ[volume.restrict (A i)] v i := partitionGlueFun_ae A hA hdis v i
  have hm : AEStronglyMeasurable f (volume.restrict W) := by
    rw [hcover, aestronglyMeasurable_sum_measure_iff]
    exact fun i => (Lp.memLp (v i)).aestronglyMeasurable.congr (ha i).symm
  obtain ⟨hp₀, hpTop⟩ := ENNReal.toReal_pos_iff.mp hp
  have hn : eLpNorm f p (volume.restrict W) < ∞ := by
    apply (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hp₀.ne' hpTop.ne hm).mpr
    rw [hcover, lintegral_sum_measure]
    have h (i : ℕ) : (∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂volume.restrict (A i)) =
        ENNReal.ofReal (‖v i‖ ^ p.toReal) :=
      (lintegral_congr_ae ((ha i).mono fun x h => by rw [h])).trans
        (ofReal_regionLp_norm_rpow hp (v i)).symm
    simp_rw [h]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hv]
    exact ENNReal.ofReal_lt_top
  exact hn

def partitionGlue (v : ∀ i, RealRegionLp p (A i))
    (hv : Summable (fun i => ‖v i‖ ^ p.toReal)) : RealRegionLp p W :=
  MemLp.toLp (partitionGlueFun A v) (partitionGlueFun_memLp A hA hdis hcover hp v hv)

theorem partitionGlue_restrict (v : ∀ i, RealRegionLp p (A i))
    (hv : Summable (fun i => ‖v i‖ ^ p.toReal)) (i : ℕ) :
    regionLpRestriction (hsub i) (partitionGlue A hA hdis hcover hp v hv) = v i := by
  apply Lp.ext
  have h : (partitionGlue A hA hdis hcover hp v hv : ℝ → ℝ)
      =ᵐ[volume.restrict (A i)] partitionGlueFun A v :=
    ae_mono (Measure.restrict_mono (hsub i) le_rfl)
      (show (partitionGlue A hA hdis hcover hp v hv : ℝ → ℝ) =ᵐ[volume.restrict W] partitionGlueFun A v
        from MemLp.coeFn_toLp (partitionGlueFun_memLp A hA hdis hcover hp v hv))
  exact (regionLpRestriction_ae (hsub i) _).trans (h.trans (partitionGlueFun_ae A hA hdis v i))

include hcover in
theorem partition_restriction_injective {f g : RealRegionLp p W}
    (h : ∀ i, regionLpRestriction (hsub i) f = regionLpRestriction (hsub i) g) : f = g := by
  apply Lp.ext
  have heq : (f : ℝ → ℝ) =ᵐ[Measure.sum (fun i => volume.restrict (A i))] g := by
    apply Measure.ae_sum_iff.mpr
    intro i
    have he := regionLpRestriction_ae (hsub i) f
    rw [h i] at he
    exact he.symm.trans (regionLpRestriction_ae (hsub i) g)
  rw [← hcover] at heq
  exact heq

/-- A disjoint countable measurable partition, with isometries for the pieces, gives the
counting-measure ℓp model of the union. -/
def regionPartitionIsometry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : ∀ i, RealRegionLp p (A i) ≃ₗᵢ[ℝ] E) : RealRegionLp p W ≃ₗᵢ[ℝ] RegionSequence E p where
  toFun f := ⟨fun i => V i (regionLpRestriction (hsub i) f), memℓp_gen (by
    have h := partition_norm_rpow A hsub hcover hp f
    have hs := ENNReal.summable_toReal (h.trans_ne ENNReal.ofReal_ne_top)
    convert hs using 1
    funext i
    rw [(V i).norm_map, ENNReal.toReal_ofReal (by positivity)])⟩
  invFun f := partitionGlue A hA hdis hcover hp (fun i => (V i).symm (f i)) (by
    have hf := f.property.summable hp
    simpa only [LinearIsometryEquiv.norm_map] using hf)
  left_inv f := by
    apply partition_restriction_injective A hsub hcover
    intro i
    rw [partitionGlue_restrict, LinearIsometryEquiv.symm_apply_apply]
  right_inv f := by
    apply lp.ext
    funext i
    change V i (regionLpRestriction (hsub i)
      (partitionGlue A hA hdis hcover hp (fun i => (V i).symm (f i)) _)) = f i
    rw [partitionGlue_restrict, LinearIsometryEquiv.apply_symm_apply]
  map_add' f g := lp.ext (funext fun i => by
    change V i (regionLpRestriction (hsub i) (f+g)) =
      V i (regionLpRestriction (hsub i) f) + V i (regionLpRestriction (hsub i) g)
    rw [map_add, map_add])
  map_smul' c f := lp.ext (funext fun i => by
    change V i (regionLpRestriction (hsub i) (c • f)) = c • V i (regionLpRestriction (hsub i) f)
    rw [map_smul, map_smul])
  norm_map' f := by
    apply Real.rpow_left_injOn hp.ne' (norm_nonneg _) (norm_nonneg _)
    change ‖(⟨fun i => V i (regionLpRestriction (hsub i) f), _⟩ : RegionSequence E p)‖ ^ p.toReal =
      ‖f‖ ^ p.toReal
    rw [lp.norm_rpow_eq_tsum hp]
    change (∑' i, ‖V i (regionLpRestriction (hsub i) f)‖ ^ p.toReal) = _
    simp_rw [LinearIsometryEquiv.norm_map]
    have h := congrArg ENNReal.toReal (partition_norm_rpow A hsub hcover hp f)
    rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top),
      ENNReal.toReal_ofReal (by positivity)] at h
    simpa only [ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _)] using h

theorem regionPartitionIsometry_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : ∀ i, RealRegionLp p (A i) ≃ₗᵢ[ℝ] E) (f : RealRegionLp p W) (i : ℕ) :
    regionPartitionIsometry A hA hdis hsub hcover hp V f i =
      V i (regionLpRestriction (hsub i) f) := rfl

end Partition

end ShowcaseProofs.D
