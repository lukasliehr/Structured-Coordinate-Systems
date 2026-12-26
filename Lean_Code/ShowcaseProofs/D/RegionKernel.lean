module

public import Lean_Code.ShowcaseProofs.D.RegionKernelIsometry
public import Lean_Code.ShowcaseProofs.D.RegionKernelPartition

@[expose] public section

/-! The normalized basis of the enlarged kernel on a pair of disjoint regions. -/

noncomputable section
open Filter MeasureTheory Set StructuredBases
open scoped ENNReal Topology

namespace ShowcaseProofs.D

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

private def dyadicEndpoint (m : ℝ) (i : ℕ) := m * (1/2 : ℝ)^i

private def dyadicMassBand (m : ℝ) (i : ℕ) :=
  Ioc (dyadicEndpoint m (i+1)) (dyadicEndpoint m i)

private theorem dyadicEndpoint_positive {m : ℝ} (hm : 0 < m) (i : ℕ) :
    0 < dyadicEndpoint m i := by
  unfold dyadicEndpoint
  positivity

private theorem dyadicEndpoint_strictAnti {m : ℝ} (hm : 0 < m) :
    StrictAnti (dyadicEndpoint m) := by
  intro i j hij
  exact mul_lt_mul_of_pos_left (pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hij) hm

private theorem dyadicMassBand_subset {m : ℝ} (hm : 0 < m) (i : ℕ) :
    dyadicMassBand m i ⊆ Ioc 0 m := by
  refine Ioc_subset_Ioc (dyadicEndpoint_positive hm _).le ?_
  simpa [dyadicEndpoint] using (dyadicEndpoint_strictAnti hm).antitone (Nat.zero_le i)

private theorem dyadicMassBand_disjoint {m : ℝ} (hm : 0 < m) :
    Pairwise (fun i j => Disjoint (dyadicMassBand m i) (dyadicMassBand m j)) := by
  have hs (i j : ℕ) (hij : i < j) : Disjoint (dyadicMassBand m i) (dyadicMassBand m j) := by
    apply disjoint_left.mpr
    intro t ht ht'
    have h := (dyadicEndpoint_strictAnti hm).antitone (show i+1 ≤ j from hij)
    exact ht.1.not_ge (ht'.2.trans h)
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact hs i j h
  · exact (hs j i h).symm

private theorem dyadicMassBand_cover {m : ℝ} (hm : 0 < m) :
    ⋃ i, dyadicMassBand m i = Ioc 0 m := by
  classical
  ext t
  constructor
  · rintro ht
    obtain ⟨i,hi⟩ := mem_iUnion.mp ht
    exact dyadicMassBand_subset hm i hi
  · intro ht
    have hl : Tendsto (dyadicEndpoint m) atTop (𝓝 0) := by
      change Tendsto (fun i : ℕ => m * (1/2 : ℝ)^i) atTop (𝓝 0)
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2 : ℝ)) (by norm_num) (by norm_num)).const_mul m
    have hex : ∃ i, dyadicEndpoint m (i+1) < t := by
      obtain ⟨N,hN⟩ := eventually_atTop.mp ((tendsto_order.1 hl).2 t ht.1)
      exact ⟨N, hN _ (Nat.le_succ N)⟩
    refine mem_iUnion.mpr ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
    generalize hN : Nat.find hex = N
    cases N with
    | zero => simpa [dyadicEndpoint] using ht.2
    | succ N =>
      apply le_of_not_gt
      intro h
      exact (Nat.find_min hex (show N < Nat.find hex by rw [hN]; exact Nat.lt_succ_self N)) h

private theorem exists_posRegionBounds (W : Set ℝ) (hWb : Bornology.IsBounded W) (hWpos : volume W ≠ 0) :
    ∃ a b : ℝ, a ≤ b ∧ W ⊆ Icc a b := by
  have hne : W.Nonempty := by
    by_contra h
    exact hWpos (by rw [Set.not_nonempty_iff_eq_empty.mp h, measure_empty])
  let a := sInf W
  let b := sSup W
  obtain ⟨x,hx⟩ := hne
  have hsubset := hWb.subset_Icc_sInf_sSup
  exact ⟨a, b, (hsubset hx).1.trans (hsubset hx).2, hsubset⟩

theorem exists_dyadicRegionPartition (W : Set ℝ) (hW : MeasurableSet W)
    (hWb : Bornology.IsBounded W) (hWpos : volume W ≠ 0) :
    ∃ A : ℕ → Set ℝ, (∀ i, MeasurableSet (A i)) ∧
      Pairwise (fun i j => Disjoint (A i) (A j)) ∧ (∀ i, A i ⊆ W) ∧
      (∀ i, volume (A i) ≠ 0) ∧ ((⋃ i, A i) =ᵐ[volume] W) := by
  obtain ⟨a,b,hab,hsub⟩ := exists_posRegionBounds W hWb hWpos
  have hfin : volume W ≠ ∞ := ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
    (measure_mono hsub)
  let m := (volume W).toReal
  have hm : 0 < m := ENNReal.toReal_pos hWpos hfin
  obtain ⟨hF, _, _⟩ := regionCumulative_ae_inverses hab hsub hfin
  let F := regionCumulative W
  let A (i : ℕ) := W ∩ F ⁻¹' dyadicMassBand m i
  have hsubA (i : ℕ) : A i ⊆ W := inter_subset_left
  refine ⟨A, fun i => hW.inter (hF.measurable measurableSet_Ioc), ?_, hsubA, ?_, ?_⟩
  · intro i j hij
    apply disjoint_left.mpr
    intro x hx hy
    exact disjoint_left.mp (dyadicMassBand_disjoint hm hij) hx.2 hy.2
  · intro i
    have hmass := hF.measure_preimage (s := dyadicMassBand m i) measurableSet_Ioc.nullMeasurableSet
    change (volume.restrict W) (F ⁻¹' dyadicMassBand m i) =
      (volume.restrict (Ioc 0 m)) (dyadicMassBand m i) at hmass
    have hAi : A i = W ∩ F ⁻¹' dyadicMassBand m i := rfl
    have hband : MeasurableSet (dyadicMassBand m i) := measurableSet_Ioc
    have hpre : MeasurableSet (F ⁻¹' dyadicMassBand m i) := hF.measurable hband
    rw [Measure.restrict_apply hpre, inter_comm, ← hAi,
      Measure.restrict_apply hband, inter_eq_left.mpr (dyadicMassBand_subset hm i)] at hmass
    rw [hmass, dyadicMassBand, Real.volume_Ioc, ENNReal.ofReal_ne_zero_iff]
    exact sub_pos.mpr (dyadicEndpoint_strictAnti hm (Nat.lt_succ_self i))
  · have hfull : ∀ᵐ x ∂volume.restrict W, x ∈ ⋃ i, A i := by
      have h := hF.quasiMeasurePreserving.ae (ae_restrict_mem (μ := volume) (s := Ioc 0 m) measurableSet_Ioc)
      filter_upwards [h, ae_restrict_mem (μ := volume) hW] with x hx hxW
      rw [← dyadicMassBand_cover hm] at hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨i,hxW,hi⟩
    rw [ae_restrict_iff' hW] at hfull
    exact hfull.mono fun x hx =>
      propext ⟨fun h => let ⟨i,hi⟩ := mem_iUnion.mp h; hsubA i hi, hx⟩

theorem isClosed_enlargedRegionKernel (W Wplus : Set ℝ) (Q : RealRegionLp p W →L[ℝ] RealRegionLp p W) :
    IsClosed (enlargedRegionKernel W Wplus Q : Set (RealRegionLp p (W ∪ Wplus))) :=
  (Q.comp (regionLpRestriction Set.subset_union_left)).isClosed_ker

/-- A normalized real Schauder basis of the enlarged kernel, with the uniform prefix bound. -/
theorem exists_enlargedRegionKernel_basis (hp : p ≠ ∞) {W Wplus : Set ℝ}
    (hW : MeasurableSet W) (hWplus : MeasurableSet Wplus) (hdis : Disjoint W Wplus)
    (hb : Bornology.IsBounded W) (hbplus : Bornology.IsBounded Wplus)
    (hpos : volume W ≠ 0) (hposplus : volume Wplus ≠ 0)
    (Q : RealRegionLp p W →L[ℝ] RealRegionLp p W) (hQ : ∀ f, Q (Q f) = Q f) :
    ∃ b : SchauderBasis ℝ (enlargedRegionKernel W Wplus Q),
      (∀ n, ‖b n‖ = 1) ∧ (∀ N, ‖b.proj N‖ ≤ 6 * (1+‖Q‖)^2) := by
  let : Fact (1 ≤ ENNReal.conjExponent p) := ⟨by simp [ENNReal.conjExponent]⟩
  have hp' : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  obtain ⟨a,b,hab,hsub⟩ := exists_posRegionBounds W hb hpos
  obtain ⟨a',b',hab',hsub'⟩ := exists_posRegionBounds Wplus hbplus hposplus
  obtain ⟨A,hA,hAdis,hAsub,hApos,hAcov⟩ := exists_dyadicRegionPartition Wplus hWplus hbplus hposplus
  let u := unitToRegionLp (p := p) W hab hsub hpos
  let v := unitToRegionLp (p := p) Wplus hab' hsub' hposplus
  let vA (i : ℕ) := (unitToRegionLp (p := p) (A i) hab' ((hAsub i).trans hsub') (hApos i)).symm.trans u
  have hAcover : volume.restrict Wplus = Measure.sum (fun i => volume.restrict (A i)) :=
    (Measure.restrict_congr_set hAcov.symm).trans (Measure.restrict_iUnion hAdis hA)
  let Uplus := regionPartitionIsometry A hA hAdis hAsub hAcover hp' vA
  let D (i : ℕ) : Set ℝ := Nat.casesOn i W A
  have hD (i : ℕ) : MeasurableSet (D i) := by
    cases i with
    | zero => exact hW
    | succ i => exact hA i
  have hDsub (i : ℕ) : D i ⊆ W ∪ Wplus := by
    cases i with
    | zero => exact subset_union_left
    | succ i => exact (hAsub i).trans subset_union_right
  have hDdis : Pairwise (fun i j => Disjoint (D i) (D j)) := by
    intro i j hij
    cases i <;> cases j
    · exact (hij rfl).elim
    · exact hdis.mono_right (hAsub _)
    · exact hdis.symm.mono_left (hAsub _)
    · exact hAdis (fun h => hij (congrArg Nat.succ h))
  have hDunion : ⋃ i, D i = W ∪ ⋃ i, A i := by
    ext x
    simp only [mem_iUnion, mem_union]
    constructor
    · rintro ⟨i,hi⟩
      cases i with
      | zero => exact Or.inl hi
      | succ i => exact Or.inr ⟨i,hi⟩
    · rintro (hx | ⟨i,hi⟩)
      · exact ⟨0,hx⟩
      · exact ⟨i+1,hi⟩
  have hDcov : volume.restrict (W ∪ Wplus) = Measure.sum (fun i => volume.restrict (D i)) := by
    have hae : (⋃ i, D i) =ᵐ[volume] (W ∪ Wplus : Set ℝ) := by
      rw [hDunion]
      exact hAcov.mono fun x hx => propext (or_congr Iff.rfl (Iff.of_eq hx))
    exact (Measure.restrict_congr_set hae.symm).trans (Measure.restrict_iUnion hDdis hD)
  let vD (i : ℕ) : RealRegionLp p (D i) ≃ₗᵢ[ℝ] RealRegionLp p W :=
    Nat.casesOn i (LinearIsometryEquiv.refl ℝ _) vA
  let U := regionPartitionIsometry D hD hDdis hDsub hDcov hp' vD
  have hU (f : RealRegionLp p (W ∪ Wplus)) : U f 0 = regionLpRestriction subset_union_left f := rfl
  exact exists_enlargedRegionKernel_basis_of_isometries (q := ENNReal.conjExponent p) hp
    W Wplus Q hQ U hU Uplus v

end ShowcaseProofs.D
