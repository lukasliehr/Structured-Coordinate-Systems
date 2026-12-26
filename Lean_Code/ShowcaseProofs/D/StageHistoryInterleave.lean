module

public import Lean_Code.ShowcaseProofs.D.StageHistoryStream
public import Lean_Code.PositiveBiorthogonal.DisjointSums

@[expose] public section

/-! The chronological kernel basis obtained by interleaving the individual region bases. -/

noncomputable section
open Finset Set Filter MeasureTheory StructuredBases PositiveBiorthogonal
open scoped ENNReal Topology

namespace ShowcaseProofs.D

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : ℝ}

private def historyRows (n : ℕ) : Finset ℕ := (range n).image fun i => (historySelection i).1

private def historyRowPrefix (n r : ℕ) : ℕ :=
  ((range n).filter (fun i => (historySelection i).1 = r)).sup fun i => (historySelection i).2+1

private theorem historyRowPrefix_iff (n j : ℕ) :
    (historySelection j).2 < historyRowPrefix n (historySelection j).1 ↔ j < n := by
  constructor
  · intro hj
    obtain ⟨i,hi,hcol⟩ := Finset.lt_sup_iff.mp hj
    obtain ⟨hin, hei⟩ := mem_filter.mp hi
    by_contra! h
    have hc := historySelection_row_increasing ((mem_range.mp hin).trans_le h) hei
    omega
  · intro hj
    have hm : j ∈ (range n).filter (fun i => (historySelection i).1 = (historySelection j).1) :=
      mem_filter.mpr ⟨mem_range.mpr hj,rfl⟩
    exact (Nat.lt_succ_self _).trans_le (Finset.le_sup (f := fun i => (historySelection i).2+1) hm)

def historySubmoduleIncl {X Y : Submodule ℝ (RealLp p)} (h : X ≤ Y) : X →L[ℝ] Y :=
  (Submodule.inclusion h).mkContinuous 1 fun f => by
    change ‖f‖ ≤ 1 * ‖f‖
    rw [one_mul]

omit [Fact (1 ≤ p)] in
theorem history_cut_supported (Ω : Set ℝ) (hΩ : MeasurableSet Ω) (f : RealLp p) :
    cut Ω hΩ f ∈ supportedSubmodule Ω := by
  change ∀ᵐ x ∂volume, x ∉ Ω → cut Ω hΩ f x = 0
  filter_upwards [coeFn_cut Ω hΩ f] with x hx hxout
  rw [hx, Set.indicator_of_notMem hxout]

private theorem history_cut_localized (Ω : Set ℝ) (hΩ : MeasurableSet Ω) :
    LocalizedOperator Ω hΩ (restriction (𝕜 := ℝ) (p := p) Ω hΩ) := by
  constructor
  · intro f
    exact (cut_eq_self Ω hΩ _ (history_cut_supported Ω hΩ f)).symm
  · intro f
    exact history_cut_supported Ω hΩ f

private theorem history_cut_norm (Ω : Set ℝ) (hΩ : MeasurableSet Ω) :
    ‖restriction (𝕜 := ℝ) (p := p) Ω hΩ‖ ≤ 1 := by
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun f => by simpa using cut_norm_le Ω hΩ f)

section Interleave

variable (A : ℕ → HistoryRegion p C) (X : Submodule ℝ (RealLp p))
    (hX : ∀ i, (A i).space ≤ X)
    (hcut : ∀ i (f : X), cut (A i).set (A i).measurable f.val ∈ (A i).space)

private def historyRead (i : ℕ) : X →L[ℝ] (A i).space :=
  ((restriction (𝕜 := ℝ) (p := p) (A i).set (A i).measurable).comp X.subtypeL).codRestrict _ (hcut i)

private def interleavedRegionAtom (j : ℕ) : X :=
  let i := (historySelection j).1
  historySubmoduleIncl (hX i) ((A i).basis (historySelection j).2)

private def interleavedRegionPrefix (n : ℕ) : X →L[ℝ] X :=
  ∑ i ∈ historyRows n, (historySubmoduleIncl (hX i)).comp
    (((A i).basis.proj (historyRowPrefix n i)).comp (historyRead A X hcut i))

variable (hdis : Pairwise fun i j => Disjoint (A i).set (A j).set)

include hdis in
private theorem historyRead_atom (j i : ℕ) :
    historyRead A X hcut i (interleavedRegionAtom A X hX j) =
      if (historySelection j).1 = i then (A i).basis (historySelection j).2 else 0 := by
  apply Subtype.ext
  change cut (A i).set (A i).measurable _ = _
  by_cases h : (historySelection j).1 = i
  · have he : ((A (historySelection j).1).basis (historySelection j).2).val =
      ((A i).basis (historySelection j).2).val := congrArg
        (fun i => ((A i).basis (historySelection j).2).val) h
    have hy : (interleavedRegionAtom A X hX j).val =
        ((A i).basis (historySelection j).2).val := he
    change cut (A i).set (A i).measurable (interleavedRegionAtom A X hX j).val = _
    rw [ite_eq_left h, hy]
    exact cut_eq_self _ _ _ ((A i).supported ((A i).basis (historySelection j).2).property)
  · rw [ite_eq_right h]
    apply cut_eq_zero
    have hf := (A (historySelection j).1).supported ((A (historySelection j).1).basis (historySelection j).2).property
    filter_upwards [hf] with x hx hxΩ
    exact hx (fun hxrow => disjoint_left.mp (hdis h) hxrow hxΩ)

private theorem history_basis_proj_atom {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (b : SchauderBasis ℝ Y) (n j : ℕ) :
    b.proj n (b j) = if j < n then b j else 0 := by
  classical
  rw [SchauderBasis.proj_apply]
  simp only [coord_apply_basis]
  by_cases h : j < n
  · rw [ite_eq_left h, Finset.sum_eq_single_of_mem j (mem_range.mpr h)]
    · simp
    · intro i _ hi
      simp [hi]
  · rw [ite_eq_right h, sum_eq_zero]
    intro i hi
    have hne : i ≠ j := fun he => h (he ▸ mem_range.mp hi)
    simp [hne]

include hdis in
private theorem interleavedRegionPrefix_apply (n j : ℕ) :
    interleavedRegionPrefix A X hX hcut n (interleavedRegionAtom A X hX j) =
      if j < n then interleavedRegionAtom A X hX j else 0 := by
  classical
  let r := (historySelection j).1
  have hsum : interleavedRegionPrefix A X hX hcut n (interleavedRegionAtom A X hX j) =
      ∑ i ∈ historyRows n, if i = r ∧ j < n then interleavedRegionAtom A X hX j else 0 := by
    unfold interleavedRegionPrefix
    rw [_root_.sum_apply]
    apply sum_congr rfl
    intro i _
    change historySubmoduleIncl (hX i)
      ((A i).basis.proj (historyRowPrefix n i) (historyRead A X hcut i (interleavedRegionAtom A X hX j))) = _
    rw [historyRead_atom A X hX hcut hdis]
    by_cases hei : i = r
    · subst i
      rw [ite_eq_left rfl, history_basis_proj_atom]
      by_cases hj : j < n
      · have ht : (historySelection j).2 < historyRowPrefix n r := (historyRowPrefix_iff n j).mpr hj
        simp [ht, hj, r, interleavedRegionAtom]
      · have ht : ¬(historySelection j).2 < historyRowPrefix n r := fun h => hj ((historyRowPrefix_iff n j).mp h)
        simp [ht, hj, r]
    · rw [ite_eq_right (fun h => hei h.symm), map_zero, map_zero, ite_eq_right (fun h => hei h.1)]
  rw [hsum]
  by_cases hj : j < n
  · have hrmem : r ∈ historyRows n := mem_image.mpr ⟨j,mem_range.mpr hj,rfl⟩
    rw [ite_eq_left hj, sum_eq_single_of_mem r hrmem]
    · simp [hj]
    · intro i _ hi
      simp [hi]
  · simp [hj]

include hdis in
private theorem interleavedRegionPrefix_bound (hp : p ≠ ∞) (n : ℕ) :
    ‖interleavedRegionPrefix A X hX hcut n‖ ≤ stageRegionBasisBound C := by
  have hD : 0 ≤ stageRegionBasisBound C := by unfold stageRegionBasisBound; positivity
  refine ContinuousLinearMap.opNorm_le_bound _ hD fun f => ?_
  let Y (i : ℕ) : RealLp p := ((A i).basis.proj (historyRowPrefix n i) (historyRead A X hcut i f)).val
  let Z (i : ℕ) : RealLp p := cut (A i).set (A i).measurable f.val
  let s := historyRows n
  have hp' := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  have hye (i : ℕ) : ‖Y i‖ ≤ stageRegionBasisBound C * ‖Z i‖ :=
    (((A i).basis.proj (historyRowPrefix n i)).le_opNorm (historyRead A X hcut i f)).trans
      (mul_le_mul_of_nonneg_right ((A i).norm_prefix _) (norm_nonneg _))
  have hz : ‖∑ i ∈ s, Z i‖ ≤ ‖f.val‖ := by
    let T (i : ℕ) := restriction (𝕜 := ℝ) (p := p) (A i).set (A i).measurable
    have h := (disjoint_operator_sum s (fun i => (A i).set) (fun i => (A i).measurable) hdis T
      (fun i => history_cut_localized _ _) 1 zero_le_one (fun i => history_cut_norm _ _)).2
    have he := ((∑ i ∈ s, T i).le_opNorm f.val).trans
      (mul_le_mul_of_nonneg_right h (norm_nonneg _))
    rw [_root_.sum_apply, one_mul] at he
    exact he
  have hf : ((interleavedRegionPrefix A X hX hcut n) f).val = ∑ i ∈ s, Y i := by
    unfold interleavedRegionPrefix
    rw [_root_.sum_apply]
    change X.subtype (∑ i ∈ s, historySubmoduleIncl (hX i)
      ((A i).basis.proj (historyRowPrefix n i) (historyRead A X hcut i f))) = _
    exact map_sum X.subtype _ _
  change ‖((interleavedRegionPrefix A X hX hcut n) f).val‖ ≤ stageRegionBasisBound C * ‖f.val‖
  rw [hf]
  apply (Real.rpow_le_rpow_iff (norm_nonneg _) (mul_nonneg hD (norm_nonneg _)) hp').mp
  rw [norm_rpow_sum_of_disjoint hp s (fun i => (A i).set) hdis Y
    (fun i => (A i).supported ((A i).basis.proj (historyRowPrefix n i) (historyRead A X hcut i f)).property),
    Real.mul_rpow hD (norm_nonneg _)]
  calc
    _ ≤ ∑ i ∈ s, (stageRegionBasisBound C * ‖Z i‖)^p.toReal :=
      sum_le_sum fun i _ => Real.rpow_le_rpow (norm_nonneg _) (hye i) hp'.le
    _ = (stageRegionBasisBound C)^p.toReal * ‖∑ i ∈ s, Z i‖ ^ p.toReal := by
      simp_rw [Real.mul_rpow hD (norm_nonneg _), ← mul_sum]
      rw [norm_rpow_sum_of_disjoint hp s (fun i => (A i).set) hdis Z
        (fun i => history_cut_supported _ _ _)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hz hp'.le) (Real.rpow_nonneg hD _)

variable (hcover : (⋃ i, (A i).set) = (univ : Set ℝ))

include hdis hcover in
private theorem cuts_tendsto (hp : p ≠ ∞) (f : RealLp p) :
    Tendsto (fun n => ∑ i ∈ range n, cut (A i).set (A i).measurable f) atTop (𝓝 f) := by
  let T i := restriction (𝕜 := ℝ) (p := p) (A i).set (A i).measurable
  have hid (i : ℕ) (f : RealLp p) : T i (T i f) = T i f :=
    cut_eq_self (A i).set (A i).measurable (T i f)
      (history_cut_supported (A i).set (A i).measurable f)
  obtain ⟨Q,_,_,hfix,_,hlim⟩ := exists_shellProjection hp (fun i => (A i).set)
    (fun i => (A i).measurable) hdis T (fun i => history_cut_localized (A i).set (A i).measurable) hid zero_le_one
    (fun i => history_cut_norm (A i).set (A i).measurable)
  have hQ : Q f = f := by
    apply Lp.ext
    have he (i : ℕ) : ∀ᵐ x ∂volume, x ∈ (A i).set → Q f x = f x := by
      filter_upwards [coeFn_cut (A i).set (A i).measurable (Q f),
        coeFn_cut (A i).set (A i).measurable f] with x hx hy hx'
      change cut (A i).set (A i).measurable (Q f) x = _ at hx
      have hfi : cut (A i).set (A i).measurable (Q f) = cut (A i).set (A i).measurable f :=
        hfix i f
      rw [hfi, hy, Set.indicator_of_mem hx', Set.indicator_of_mem hx'] at hx
      exact hx.symm
    filter_upwards [(ae_all_iff.mpr he)] with x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (show x ∈ ⋃ i, (A i).set by rw [hcover]; exact mem_univ x)
    exact hx i hi
  have h := hlim f
  rw [hQ] at h
  exact h

include hcut hdis hcover in
private theorem interleavedRegionAtom_dense (hp : p ≠ ∞) :
    Dense (Submodule.span ℝ (Set.range (interleavedRegionAtom A X hX)) : Set X) := by
  let L := Submodule.span ℝ (Set.range (interleavedRegionAtom A X hX))
  let S := L.topologicalClosure
  have hS : IsClosed (S : Set X) := Submodule.isClosed_topologicalClosure L
  have hatom (i k : ℕ) : historySubmoduleIncl (hX i) ((A i).basis k) ∈ L := by
    obtain ⟨j,hj⟩ := historySelection_bijective.surjective (i,k)
    have hx : interleavedRegionAtom A X hX j =
        historySubmoduleIncl (hX i) ((A i).basis k) :=
      congrArg (fun pair : ℕ × ℕ => historySubmoduleIncl (hX pair.1) ((A pair.1).basis pair.2)) hj
    rw [← hx]
    exact Submodule.subset_span ⟨j,rfl⟩
  have hlocal (i : ℕ) (y : (A i).space) : historySubmoduleIncl (hX i) y ∈ S := by
    apply hS.mem_of_tendsto ((historySubmoduleIncl (hX i)).continuous.tendsto y |>.comp
      (tendsto_expansion (A i).basis y))
    apply Eventually.of_forall
    intro n
    change historySubmoduleIncl (hX i) (∑ k ∈ range n, (A i).basis.coord k y • (A i).basis k) ∈ S
    rw [map_sum]
    exact Submodule.sum_mem _ fun k _ => by
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.le_topologicalClosure _ (hatom i k))
  intro f
  change f ∈ S
  apply hS.mem_of_tendsto (b := atTop) (f := fun n => ∑ i ∈ range n, historySubmoduleIncl (hX i) (historyRead A X hcut i f)) ?_
    (Eventually.of_forall fun n => Submodule.sum_mem _ fun i _ => hlocal i _)
  apply tendsto_subtype_rng.mpr
  change Tendsto (fun n => (∑ i ∈ range n, historySubmoduleIncl (hX i) (historyRead A X hcut i f)).val) atTop (𝓝 f.val)
  have hsum (n : ℕ) : (∑ i ∈ range n, historySubmoduleIncl (hX i) (historyRead A X hcut i f)).val =
      ∑ i ∈ range n, cut (A i).set (A i).measurable f.val :=
    map_sum X.subtype _ _
  simpa only [hsum] using cuts_tendsto A hdis hcover hp f.val

include hX hcut hdis hcover in
theorem exists_interleavedRegionBasis [CompleteSpace X] (hp : p ≠ ∞) :
    ∃ b : SchauderBasis ℝ X,
      (∀ j, (b j).val = ((A (historySelection j).1).basis (historySelection j).2).val) ∧
      (∀ n, ‖b.proj n‖ ≤ stageRegionBasisBound C) := by
  let e := interleavedRegionAtom A X hX
  have hn (j : ℕ) : e j ≠ 0 := by
    intro hz
    have hnorm : ‖e j‖ = 1 := (A (historySelection j).1).norm_basis _
    rw [hz,norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hbound (n m : ℕ) (d : ℕ → ℝ) (hnm : n ≤ m) :
      ‖∑ j ∈ range n, d j • e j‖ ≤ stageRegionBasisBound C * ‖∑ j ∈ range m, d j • e j‖ := by
    let P := interleavedRegionPrefix A X hX hcut n
    have he : P (∑ j ∈ range m, d j • e j) = ∑ j ∈ range n, d j • e j := by
      rw [map_sum]
      have ha (j : ℕ) : P (e j) = if j < n then e j else 0 :=
        interleavedRegionPrefix_apply A X hX hcut hdis n j
      simp_rw [map_smul, ha, smul_ite, smul_zero]
      rw [← sum_filter]
      congr 1
      ext j
      simp only [Finset.mem_filter,Finset.mem_range]
      exact ⟨And.right,fun h => ⟨h.trans_le hnm,h⟩⟩
    rw [← he]
    exact (P.le_opNorm _).trans (mul_le_mul_of_nonneg_right
      (interleavedRegionPrefix_bound A X hX hcut hdis hp n) (norm_nonneg _))

  obtain ⟨b,hb,hproj⟩ := exists_schauderBasis_of_prefix_bound' e hn
    (interleavedRegionAtom_dense A X hX hcut hdis hcover hp) hbound
  exact ⟨b,fun j => congrArg (fun x : X => x.val) (congrFun hb j),hproj⟩

end Interleave

end ShowcaseProofs.D
