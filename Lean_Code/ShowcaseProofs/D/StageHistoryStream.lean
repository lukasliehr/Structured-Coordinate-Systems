module

public import Lean_Code.ShowcaseProofs.D.StageHistory

@[expose] public section

/-! Global regions, shell data, and perturbation budgets extracted from the recursive history. -/

noncomputable section
open Finset Set MeasureTheory
open scoped ENNReal

namespace ShowcaseProofs.D

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {C ε : ℝ}
    (hp : p ≠ ∞) (hC : 1 ≤ C) (hε : 0 < ε) (hε' : ε < 1) (H : StageContract p C)

local notation "states" => stageHistoryStates hp hC hε hε' H
local notation "steps" => stageHistorySteps hp hC hε hε' H

theorem historyStates_next (j : ℕ) :
    states (j+1) = (steps j).next hp hC hε := rfl

theorem historyWindow_monotone : Monotone fun j => (states j).window := by
  apply monotone_nat_of_le_succ
  intro j
  change (states j).window ⊆ historyNextWindow (steps j).result j
  exact (steps j).result.contains.trans (historyStageWindow_subset _ _)

theorem historyRegions_stable {i j k : ℕ} (hjk : j ≤ k) (hi : i < historyRegionCount j) :
    (states k).regions i = (states j).regions i := by
  induction hjk with
  | refl => rfl
  | @step k hjk ih =>
    rw [historyStates_next hp hC hε hε' H k]
    change appendHistoryRegions (historyRegionCount k) (states k).regions _ i = _
    rw [appendHistoryRegions_old]
    · exact ih
    · unfold historyRegionCount at hi ⊢
      exact hi.trans_le (Nat.add_le_add_left (Nat.mul_le_mul_left 3 hjk) 1)

/-- The eventual record of the region with index i. -/
def stageHistoryRegion (i : ℕ) : HistoryRegion p C := (states i).regions i

theorem stageHistoryRegion_eq {i j : ℕ} (hi : i < historyRegionCount j) :
    stageHistoryRegion hp hC hε hε' H i = (states j).regions i := by
  rcases le_total i j with hij | hji
  · exact (historyRegions_stable hp hC hε hε' H hij (by unfold historyRegionCount; omega)).symm
  · exact historyRegions_stable hp hC hε hε' H hji hi

theorem stageHistoryRegion_pairwise :
    Pairwise (fun i j => Disjoint (stageHistoryRegion hp hC hε hε' H i).set
      (stageHistoryRegion hp hC hε hε' H j).set) := by
  intro i j hij
  let k := max i j
  have hi : i < historyRegionCount k := by unfold historyRegionCount k; omega
  have hj : j < historyRegionCount k := by unfold historyRegionCount k; omega
  rw [stageHistoryRegion_eq hp hC hε hε' H hi, stageHistoryRegion_eq hp hC hε hε' H hj]
  exact (states k).regions_disjoint i hi j hj hij

theorem stageHistoryRegion_cover : (⋃ i, (stageHistoryRegion hp hC hε hε' H i).set) = (univ : Set ℝ) := by
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨j,hj⟩ := exists_nat_gt |x|
  have hx : x ∈ (states j).window := (states j).exhaust ((abs_lt.mp hj))
  obtain ⟨i,hi,hx⟩ := ((states j).regions_cover x).mp hx
  exact mem_iUnion.mpr ⟨i, (stageHistoryRegion_eq hp hC hε hε' H hi).symm ▸ hx⟩

theorem stageHistoryRegion_target (j : ℕ) :
    (states j).target =
      ((stageHistoryRegion hp hC hε hε' H (historySelection j).1).basis (historySelection j).2).val := by
  rw [stageHistoryRegion_eq hp hC hε hε' H (historySelection_eligible j)]
  rfl

theorem stageHistoryRegion_new (j : ℕ) (i : Fin 3) :
    stageHistoryRegion hp hC hε hε' H (historyRegionCount j+i) =
      historyFreshRegion (steps j).result j hp hC measurableSet_Ioo i := by
  have hi : historyRegionCount j+i < historyRegionCount (j+1) := by
    have := i.isLt
    unfold historyRegionCount
    omega
  rw [stageHistoryRegion_eq hp hC hε hε' H hi, historyStates_next hp hC hε hε' H j]
  change appendHistoryRegions (historyRegionCount j) (states j).regions _ _ = _
  rw [appendHistoryRegions_new]

theorem stageHistoryRegion_zero :
    stageHistoryRegion hp hC hε hε' H 0 =
      HistoryRegion.full hp hC (Ioo 0 1) measurableSet_Ioo zero_le_one Ioo_subset_Icc_self
        (by simp [Real.volume_Ioo]) := rfl

abbrev stageHistoryShell (j : ℕ) := (steps j).result.shellRegion

theorem stageHistoryShell_subset_next (j : ℕ) :
    stageHistoryShell hp hC hε hε' H j ⊆ (states (j+1)).window := by
  change (steps j).result.shellRegion ⊆ historyNextWindow (steps j).result j
  exact sdiff_subset.trans (historyStageWindow_subset _ _)

theorem stageHistoryShell_pairwise :
    Pairwise (fun i j => Disjoint (stageHistoryShell hp hC hε hε' H i)
      (stageHistoryShell hp hC hε hε' H j)) := by
  have hlt (i j : ℕ) (hij : i < j) : Disjoint (stageHistoryShell hp hC hε hε' H i)
      (stageHistoryShell hp hC hε hε' H j) := by
    refine disjoint_left.mpr fun x hxi hxj => hxj.2 ?_
    exact historyWindow_monotone hp hC hε hε' H hij (stageHistoryShell_subset_next hp hC hε hε' H i hxi)
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact hlt i j h
  · exact (hlt j i h).symm

theorem stageHistoryShell_subset_region (j : ℕ) :
    stageHistoryShell hp hC hε hε' H j ⊆
      (stageHistoryRegion hp hC hε hε' H (historyRegionCount j)).set := by
  have h := congrArg HistoryRegion.set (stageHistoryRegion_new hp hC hε hε' H j 0)
  rw [show historyRegionCount j + ((0 : Fin 3) : ℕ) = historyRegionCount j by simp,
    historyFreshRegion_set] at h
  rw [h]
  exact subset_union_left

theorem stageHistoryStates_weight (j : ℕ) :
    (states j).weight = ∑ i ∈ range j, (steps i).blockWeight := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [historyStates_next hp hC hε hε' H j, sum_range_succ]
    change (states j).weight + (steps j).blockWeight = _
    rw [ih]

theorem stageHistory_tolerance (j : ℕ) :
    (states j).tolerance = stageTolerance ε (stageWholePrefixBound C) (fun i => (steps i).blockWeight) j := by
  unfold StageHistoryState.tolerance stageTolerance
  rw [stageHistoryStates_weight]

theorem stageHistory_edit (j : ℕ) :
    ‖(states (j+1)).generator - (states j).generator‖ ≤
      stageTolerance ε (stageWholePrefixBound C) (fun i => (steps i).blockWeight) j := by
  rw [← stageHistory_tolerance]
  exact (steps j).result.next_close

theorem stageHistory_cutoff_mono : Monotone (fun j => (states j).cutoff) := by
  apply monotone_nat_of_le_succ
  exact fun j => (steps j).cutoff_lt_newCutoff.le

theorem stageHistory_shifts_disjoint {i j : ℕ} (hij : i < j)
    (k : Fin (steps i).result.size) (l : Fin (steps j).result.size) :
    (steps i).result.shift k ≠ (steps j).result.shift l := by
  have hi := (steps i).shift_lt_newCutoff k
  have hj := (steps j).result.shift_large l
  have he := stageHistory_cutoff_mono hp hC hε hε' H hij
  have hlt : |(steps i).result.shift k| < |(steps j).result.shift l| := hi.trans (he.trans_lt hj)
  exact fun h => hlt.ne (congrArg abs h)

end ShowcaseProofs.D
