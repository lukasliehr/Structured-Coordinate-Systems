module

public import Lean_Code.ShowcaseProofs.C.History

@[expose] public section

/-! # Persistent cells and fair root enumeration of one signed run -/

noncomputable section

open Finset MeasureTheory Set
open scoped ENNReal

namespace ShowcaseProofs
namespace SignedRun

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {κ : ℝ} (run : SignedRun p κ)

theorem cells_prefix_succ (t : ℕ) : (run.state t).cells <+: (run.state (t + 1)).cells := by
  rw [(run.step t).appended]
  exact List.prefix_append _ _

/-- A later history keeps every earlier cell in its original position. -/
theorem cells_prefix {s t : ℕ} (hst : s ≤ t) :
    (run.state s).cells <+: (run.state t).cells := by
  induction t, hst using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ t _ ih => exact ih.trans (run.cells_prefix_succ t)

theorem cells_length_succ (t : ℕ) :
    (run.state (t + 1)).cells.length = (run.state t).cells.length + (run.step t).packet.size + 1 := by
  rw [(run.step t).appended]
  simp [Nat.add_assoc]

theorem cells_length_ge (t : ℕ) : t + 2 ≤ (run.state t).cells.length := by
  induction t with
  | zero => rw [run.cells_zero]
  | succ t ih =>
    rw [run.cells_length_succ]
    omega

/-- The global cell at position `n`, read from a state where it is already present. -/
def cell (n : ℕ) : SignedCell p :=
  (run.state n).cells[n]'(Nat.lt_of_lt_of_le (by omega) (run.cells_length_ge n))

theorem cell_eq_at {n t : ℕ} (h : n < (run.state t).cells.length) :
    run.cell n = (run.state t).cells[n]'h := by
  unfold cell
  rcases le_total n t with hnt | htn
  · exact (run.cells_prefix hnt).getElem _
  · exact ((run.cells_prefix htn).getElem h).symm

/-- The row cells of a packet appear in their original row order. -/
theorem cell_at_row_birth (t : ℕ) (i : Fin (run.step t).packet.size) :
    run.cell ((run.state t).cells.length + i.val) = (run.step t).coordinateCell i := by
  have hi : (run.state t).cells.length + i.val < (run.state (t + 1)).cells.length := by
    rw [run.cells_length_succ]
    omega
  rw [run.cell_eq_at hi]
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem hi, (run.step t).appended,
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  have hl : i.val < (List.ofFn (run.step t).coordinateCell).length := by rw [List.length_ofFn]; exact i.isLt
  rw [List.getElem?_append_left hl, List.getElem?_ofFn]
  simp [i.isLt]

/-- The new gap is immediately after the row cells. -/
theorem cell_at_gap_birth (t : ℕ) :
    run.cell ((run.state t).cells.length + (run.step t).packet.size) = (run.step t).gapCell := by
  have hi : (run.state t).cells.length + (run.step t).packet.size <
      (run.state (t + 1)).cells.length := by rw [run.cells_length_succ]; omega
  rw [run.cell_eq_at hi]
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem hi, (run.step t).appended,
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  have hl : (List.ofFn (run.step t).coordinateCell).length ≤ (run.step t).packet.size := by simp
  rw [List.getElem?_append_right hl]
  simp

theorem cell_zero_singleton :
    (run.cell 0).coordinate = true ∧
      ((run.cell 0).haar.basis 0).val = SchauderTranslates.LpConstruction.intervalAtom p (0, 1) := by
  have hi : 0 < (run.state 0).cells.length := by rw [run.cells_zero]; decide
  obtain ⟨C, hhead, hmarked, hfirst⟩ := (run.state 0).singleton_cell
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hi] at hhead
  have hC : run.cell 0 = C := (run.cell_eq_at hi).trans (Option.some.inj hhead)
  exact ⟨congrArg SignedCell.coordinate hC |>.trans hmarked, hC.symm ▸ hfirst⟩

theorem cell_regions_disjoint : Pairwise fun n m => Disjoint (run.cell n).region (run.cell m).region := by
  have hlt (n m : ℕ) (hnm : n < m) : Disjoint (run.cell n).region (run.cell m).region := by
    have hm : m < (run.state m).cells.length :=
      Nat.lt_of_lt_of_le (by omega) (run.cells_length_ge m)
    rw [run.cell_eq_at (hnm.trans hm), run.cell_eq_at hm]
    exact List.pairwise_iff_getElem.mp (run.state m).cells_disjoint n m _ _ hnm
  intro n m hnm
  rcases lt_or_gt_of_ne hnm with h | h
  · exact hlt n m h
  · exact (hlt m n h).symm

theorem state_window_eq_iUnion_cells (t : ℕ) :
    Set.Ico (-(run.state t).radius) (run.state t).radius =
      ⋃ n < (run.state t).cells.length, (run.cell n).region := by
  rw [← (run.state t).cells_cover]
  ext x
  constructor
  · intro hx
    obtain ⟨C, hx⟩ := Set.mem_iUnion.mp hx
    obtain ⟨hC, hx⟩ := Set.mem_iUnion.mp hx
    obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp hC
    exact Set.mem_iUnion₂.mpr ⟨n, hn, (run.cell_eq_at hn).symm ▸ hx⟩
  · intro hx
    obtain ⟨n, hn, hx⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion₂.mpr ⟨(run.state t).cells[n]'hn, List.getElem_mem hn,
      (run.cell_eq_at hn) ▸ hx⟩

/-- The persistent disjoint cell regions cover the whole line. -/
theorem cell_regions_cover : (⋃ n, (run.cell n).region) = (Set.univ : Set ℝ) := by
  refine Set.eq_univ_of_forall fun x => ?_
  obtain ⟨t, ht⟩ := exists_nat_gt |x|
  have hx : x ∈ Set.Ico (-(run.state t).radius) (run.state t).radius := by
    have h := ht.trans_le (run.state t).radius_bound
    exact ⟨((abs_lt.mp h).1).le, (abs_lt.mp h).2⟩
  rw [run.state_window_eq_iUnion_cells t] at hx
  obtain ⟨n, _, hn⟩ := Set.mem_iUnion₂.mp hx
  exact Set.mem_iUnion.mpr ⟨n, hn⟩

/-- The stage of the first visit of a root. -/
def firstStage (j : ℕ) : ℕ := run.schedule.stageVisit.symm (j, 0)

theorem firstStage_strictMono : StrictMono run.firstStage :=
  run.schedule.stageIndex_first_strictMono

/-- The priority committed at the first visit of a root. -/
def rootCode (j : ℕ) : ℕ := (run.state (run.firstStage j + 1)).rootCode j

theorem rootCode_persistent {s t j : ℕ} (hst : s ≤ t) (hj : j ∈ Assigned run.schedule s) :
    (run.state t).rootCode j = (run.state s).rootCode j := by
  induction t, hst using Nat.le_induction with
  | base => rfl
  | succ t hst ih =>
    rw [(run.step t).rootCode_eq, (run.state t).updatedRootCode_of_assigned
      (assigned_mono run.schedule hst hj), ih]

theorem rootCode_eq_at {t j : ℕ} (hj : j ∈ Assigned run.schedule t) :
    (run.state t).rootCode j = run.rootCode j := by
  exact run.rootCode_persistent (Nat.succ_le_iff.mpr hj) (Nat.lt_succ_self _)

theorem stageVisit_firstStage (j : ℕ) : run.schedule.stageVisit (run.firstStage j) = (j, 0) :=
  run.schedule.stageVisit.apply_symm_apply _

theorem rootCode_eq_nextRootCode (j : ℕ) :
    run.rootCode j = (run.state (run.firstStage j)).nextRootCode := by
  rw [rootCode, (run.step (run.firstStage j)).rootCode_eq, SignedHistoryState.updatedRootCode,
    ite_eq_left (run.stageVisit_firstStage j)]

theorem rootCode_available_at_firstStage (j : ℕ) :
    (Nat.unpair (run.rootCode j)).1 < (run.state (run.firstStage j)).cells.length := by
  rw [run.rootCode_eq_nextRootCode]
  exact (run.state (run.firstStage j)).nextRootCode_available

theorem mem_usedCodes_iff_rootCode {t k : ℕ} :
    k ∈ (run.state t).usedCodes ↔ ∃ j, run.firstStage j < t ∧ run.rootCode j = k := by
  rw [(run.state t).mem_usedCodes]
  constructor
  · rintro ⟨j, hj, h⟩
    exact ⟨j, hj, (run.rootCode_eq_at hj).symm.trans h⟩
  · rintro ⟨j, hj, h⟩
    exact ⟨j, hj, (run.rootCode_eq_at hj).trans h⟩

theorem rootCode_injective : Function.Injective run.rootCode := by
  intro i j he
  let t := max (run.firstStage i) (run.firstStage j) + 1
  have hi : i ∈ Assigned run.schedule t := (le_max_left _ _).trans_lt (Nat.lt_succ_self _)
  have hj : j ∈ Assigned run.schedule t := (le_max_right _ _).trans_lt (Nat.lt_succ_self _)
  exact (run.state t).rootCode_injective hi hj
    ((run.rootCode_eq_at hi).trans (he.trans (run.rootCode_eq_at hj).symm))

/-- At a first visit the chosen priority is at most any eligible, unused priority. -/
theorem rootCode_le_of_available {j k : ℕ}
    (hk : (Nat.unpair k).1 < (run.state (run.firstStage j)).cells.length)
    (hu : ∀ i < j, run.rootCode i ≠ k) : run.rootCode j ≤ k := by
  rw [run.rootCode_eq_nextRootCode]
  refine (run.state (run.firstStage j)).nextRootCode_le hk ?_
  intro h
  obtain ⟨i, hi, he⟩ := run.mem_usedCodes_iff_rootCode.mp h
  exact hu i (run.firstStage_strictMono.lt_iff_lt.mp hi) he

theorem rootCode_surjective : Function.Surjective run.rootCode := by
  refine surjective_of_least_unused
    (fun j k => (Nat.unpair k).1 < (run.state (run.firstStage j)).cells.length)
    run.rootCode run.rootCode_injective ?_ (fun _ _ hk hu => run.rootCode_le_of_available hk hu)
  intro k
  refine ⟨(Nat.unpair k).1, fun j hj => ?_⟩
  have hstage : j ≤ run.firstStage j := run.firstStage_strictMono.id_le j
  have hlen := run.cells_length_ge (run.firstStage j)
  omega

/-- Every local code is assigned to exactly one root. -/
theorem rootCode_bijective : Function.Bijective run.rootCode :=
  ⟨run.rootCode_injective, run.rootCode_surjective⟩

/-- Roots indexed by their permanent cell and their local basis index. -/
def rootPairEquiv : ℕ ≃ ℕ × ℕ :=
  (Equiv.ofBijective run.rootCode run.rootCode_bijective).trans Nat.pairEquiv.symm

@[simp] theorem rootPairEquiv_apply (j : ℕ) :
    run.rootPairEquiv j = Nat.unpair (run.rootCode j) := rfl

/-- Indices within each cell are assigned in increasing order. -/
theorem rootCode_withinCell_order {i j c k l : ℕ}
    (hi : run.rootCode i = Nat.pair c k) (hj : run.rootCode j = Nat.pair c l) (hkl : k < l) :
    i < j := by
  by_contra! hji
  have ha := run.rootCode_available_at_firstStage j
  rw [hj, Nat.unpair_pair] at ha
  have hunused : ∀ a < j, run.rootCode a ≠ Nat.pair c k := by
    intro a haj hae
    have hai := run.rootCode_injective (hae.trans hi.symm)
    exact (not_lt_of_ge hji) (hai ▸ haj)
  have hle := run.rootCode_le_of_available (j := j) (k := Nat.pair c k)
    (by simpa only [Nat.unpair_pair] using ha) hunused
  rw [hj] at hle
  exact (not_le_of_gt (Nat.pair_lt_pair_right c hkl)) hle

/-- The normalized local Haar vector selected for the root. -/
def rootVec (j : ℕ) : LebesgueLp ℂ p :=
  (run.cell (Nat.unpair (run.rootCode j)).1).rootVec (Nat.unpair (run.rootCode j)).2

theorem rootVec_of_code {j c k : ℕ} (hj : run.rootCode j = Nat.pair c k) :
    run.rootVec j = (run.cell c).rootVec k := by
  simp [rootVec, hj]

theorem rootVec_norm (j : ℕ) : ‖run.rootVec j‖ = 1 :=
  (run.cell _).rootVec_norm _

theorem rootVec_step (j : ℕ) : SchauderTranslates.LpConstruction.IsCompactStep p (run.rootVec j) :=
  (run.cell _).rootVec_step _

theorem target_at_firstStage (j : ℕ) :
    (run.state (run.firstStage j)).target = run.rootVec j := by
  unfold SignedHistoryState.target rootVec
  simp only [run.stageVisit_firstStage, ite_true]
  rw [run.rootCode_eq_nextRootCode,
    run.cell_eq_at (run.state (run.firstStage j)).nextRootCode_available]

end SignedRun
end ShowcaseProofs
