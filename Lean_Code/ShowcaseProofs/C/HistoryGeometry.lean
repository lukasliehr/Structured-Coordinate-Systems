module

public import Lean_Code.SchauderTranslates.Lp.StepCellAvoidance
public import Lean_Code.SchauderTranslates.Lp.PacketSupport
public import Lean_Code.PositiveTranslates.Machine.Intervals

@[expose] public section

/-! # Permanent step carriers and the gap left by extending a window -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace SchauderTranslates.LpConstruction

/-- An almost-everywhere closed support contains the exact carrier of a compact
step. At a point of the carrier the step is nonzero on an interval to the right. -/
theorem DisjointStepData.supportSet_subset_of_isClosed {p : ℝ≥0∞} {e : LebesgueLp p}
    (D : DisjointStepData p e) {B : Set ℝ} (hB : IsClosed B) (he : SupportedOn e B) :
    D.supportSet ⊆ B := by
  have hnull : volume (D.supportSet \ B) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [D.nonzero_iff_support_ae, he] with x hx hz hmem
    exact (hx.mpr hmem.1) (hz hmem.2)
  intro x hx
  by_contra hxB
  obtain ⟨ab, hab, hxcell⟩ := Set.mem_iUnion₂.mp hx
  obtain ⟨ε, hε, hball⟩ :=
    Metric.isOpen_iff.mp hB.isOpen_compl x (show x ∈ Bᶜ from hxB)
  let y := min ab.2 (x + ε)
  have hxy : x < y := lt_min hxcell.2 (by linarith)
  have hsub : Set.Ioo x y ⊆ D.supportSet \ B := by
    intro z hz
    have hzcell : z ∈ Set.Ico ab.1 ab.2 :=
      ⟨hxcell.1.trans hz.1.le, hz.2.trans_le (min_le_left _ _)⟩
    have hzball : z ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hz.1)]
      have hzlt := hz.2.trans_le (min_le_right ab.2 (x + ε))
      linarith
    exact ⟨Set.mem_iUnion₂.mpr ⟨ab, hab, hzcell⟩, hball hzball⟩
  have hzero := measure_mono_null hsub hnull
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hzero
  linarith

/-- Packet regions are finite unions of closed center intervals. -/
theorem isClosed_modesRegion {N : ℕ} (R : ℝ) (Λ : Fin N → ℝ)
    (modes : Finset (Fin N → ℤ)) : IsClosed (modesRegion R Λ modes) :=
  isClosed_biUnion_finset fun _ _ => isClosed_Icc

open StructuredBases.PositiveTranslates.Machine

/-- The exact carrier can be removed from any finite disjoint union of half-open
intervals. -/
theorem DisjointStepData.supportSet_removable {p : ℝ≥0∞} {e : LebesgueLp p}
    (D : DisjointStepData p e) : Removable D.supportSet :=
  removable_biUnion_finset D.cells (fun ab _ => removable_Ico ab.1 ab.2)

end SchauderTranslates.LpConstruction

namespace ShowcaseProofs

open SchauderTranslates.LpConstruction
open StructuredBases.PositiveTranslates.Machine

/-- Enlarge a half-open window to include all the exact step carriers. The last
unit interval remains free and the rest of the free region is a finite union of
pairwise disjoint half-open intervals. -/
theorem exists_enlarged_step_window {ι : Type*} [Finite ι] {p : ℝ≥0∞}
    {e : ι → LebesgueLp p} (D : ∀ i, DisjointStepData p (e i)) (R minRadius : ℝ) :
    ∃ R' : ℝ, R < R' ∧ minRadius ≤ R' ∧
      Set.Ico (-R) R ⊆ Set.Ico (-R') R' ∧
      (∀ i, (D i).supportSet ⊆ Set.Ico (-R') R') ∧
      GapList (Set.Ico (-R') R' \ (Set.Ico (-R) R ∪ ⋃ i, (D i).supportSet)) ∧
      Set.Ico (R' - 1) R' ⊆ Set.Ico (-R') R' \ (Set.Ico (-R) R ∪ ⋃ i, (D i).supportSet) := by
  classical
  cases nonempty_fintype ι
  let endpoints : Finset ℝ :=
    Finset.univ.biUnion fun i : ι => (D i).cells.biUnion fun ab => {|ab.1|, |ab.2|}
  obtain ⟨M, hM⟩ := endpoints.finite_toSet.bddAbove
  let R' := max 0 (max R (max minRadius M)) + 2
  have hR' : R + 2 ≤ R' := by dsimp [R']; gcongr; exact (le_max_left _ _).trans (le_max_right _ _)
  have hmin : minRadius + 2 ≤ R' := by
    dsimp [R']
    gcongr
    exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hM' : M + 2 ≤ R' := by
    dsimp [R']
    gcongr
    exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hR0 : 2 ≤ R' := by dsimp [R']; linarith [le_max_left 0 (max R (max minRadius M))]
  have hcarriers (i : ι) {x : ℝ} (hx : x ∈ (D i).supportSet) : -M ≤ x ∧ x < M := by
    obtain ⟨ab, hab, hx⟩ := Set.mem_iUnion₂.mp hx
    have hleft : |ab.1| ∈ endpoints := by
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨ab, hab, by simp⟩⟩
    have hright : |ab.2| ∈ endpoints := by
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨ab, hab, by simp⟩⟩
    exact ⟨(neg_le_neg (hM hleft)).trans ((neg_abs_le _).trans hx.1),
      hx.2.trans_le ((le_abs_self _).trans (hM hright))⟩
  have hrem : Removable (Set.Ico (-R) R ∪ ⋃ i, (D i).supportSet) :=
    (removable_Ico _ _).union (removable_iUnion fun i => (D i).supportSet_removable)
  refine ⟨R', by linarith, by linarith, ?_, ?_, hrem.gapList_diff _ _, ?_⟩
  · exact Set.Ico_subset_Ico (by linarith) (by linarith)
  · intro i x hx
    have hb := hcarriers i hx
    exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
  · intro x hx
    refine ⟨⟨by linarith [hx.1], hx.2⟩, ?_⟩
    rintro (hold | hnew)
    · linarith [hx.1, hold.2]
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hnew
      linarith [hx.1, (hcarriers i hi).2]

/-- The unoccupied unit interval supplied by the window lemma forces positive
gap measure. -/
theorem volume_pos_of_unit_margin {A : Set ℝ} {R : ℝ} (hA : Set.Ico (R - 1) R ⊆ A) :
    0 < volume A := by
  have hunit : volume (Set.Ico (R - 1) R) = 1 := by
    rw [Real.volume_Ico, show R - (R - 1) = 1 by ring, ENNReal.ofReal_one]
  exact zero_lt_one.trans_le (hunit ▸ measure_mono hA)

end ShowcaseProofs
