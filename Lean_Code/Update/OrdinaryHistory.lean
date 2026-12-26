module

public import Lean_Code.Update.OrdinaryRegions

@[expose] public section

/-! Scheduling the shell requests. The visit order is the existing round
schedule, specialized to a decay factor of one half. -/

noncomputable section
open MeasureTheory Filter StructuredBases ShowcaseProofs ShowcaseProofs.D Set
open PositiveBiorthogonal (cut coeFn_cut cut_norm_le cut_eq_zero cut_eq_self cut_cut_of_subset
  LocalizedOperator disjoint_operator_sum norm_rpow_sum_of_disjoint)
open scoped ENNReal Topology
namespace SCSUpdate.Ordinary
variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : ℝ} {S : Set ℝ} {g : RealLp p}

/-- The diagonal selector in the interleaving lemma only needs regions
0,...,j for its jth choice. Otherwise each of j+1 candidates from the
first region would already have been chosen in fewer than j+1 steps. -/
theorem selection_le (j : ℕ) : (historySelection j).1 ≤ j := by
  classical
  by_contra! h
  have he (k : Fin (j+1)) : ∃ i : Fin j, historySelection i = (0, (k : ℕ)) := by
    by_contra! hne
    have hlt : diagonalRank (0, (k : ℕ)) < diagonalRank (historySelection j) :=
      diagonalRank_lt_iff.mpr (Or.inl (by simp; omega))
    apply hlt.not_ge
    exact (selectionSchedule_spec (available := historyRegionCount)
      (positive := fun n => by unfold historyRegionCount; omega) j).2.2 _
      (by change 0 < 1 + 3*j; omega) fun i hi => hne ⟨i, hi⟩
  choose f hF using he
  have hi : Function.Injective f := by
    intro k l heq
    have := hF k
    rw [heq, hF l] at this
    exact Fin.ext (congrArg Prod.snd this.symm)
  have := Fintype.card_le_of_injective f hi
  simp at this

def schedule : VisitDepths (1 / 2) :=
  Classical.choice (exists_visitDepths (by norm_num) (by norm_num))

def slot (j n : ℕ) : ℕ := schedule.stageVisit.symm (j, n)
theorem slot_visit (s : ℕ) : slot (schedule.stageVisit s).1 (schedule.stageVisit s).2 = s :=
  schedule.stageVisit.symm_apply_apply _
theorem slot_inj {i j m n : ℕ} (h : slot i m = slot j n) : i = j ∧ m = n :=
  Prod.mk.inj (schedule.stageVisit.symm.injective h)
theorem slot_strict (j : ℕ) : StrictMono (slot j) := schedule.stageIndex_root_strictMono j
theorem le_slot (j n : ℕ) : j ≤ slot j n :=
  (schedule.stageIndex_first_strictMono.id_le j).trans ((slot_strict j).monotone (Nat.zero_le n))

def root (R : ℕ → HistoryRegion p C) (j : ℕ) : RealLp p :=
  ((R (historySelection j).1).basis (historySelection j).2).val

def request (R : ℕ → HistoryRegion p C) (U : ℕ → RealLp p) (j : ℕ) : ℕ → RealLp p
  | 0 => root R j
  | n+1 => U (slot j n)

structure State (p : ℝ≥0∞) [Fact (1 ≤ p)] (C : ℝ) (s : ℕ) where
  r : ℝ
  pos : 0 < r
  R : ℕ → HistoryRegion p C
  bound : ∀ i ≤ s, (R i).set ⊆ window r
  U : ℕ → RealLp p
  unit : ∀ i < s, ‖U i‖ = 1
  support : ∀ i < s, U i ∈ supportedSubmodule (window r)

namespace State
variable {s : ℕ} (H : State p C s)

def target := request H.R H.U (schedule.stageVisit s).1 (schedule.stageVisit s).2

theorem target_good : ‖H.target‖ = 1 ∧ H.target ∈ supportedSubmodule (window H.r) := by
  have he := slot_visit s
  rw [target]
  cases h : (schedule.stageVisit s).2 with
  | zero =>
    rw [h] at he
    have hi := (selection_le _).trans ((le_slot _ _).trans he.le)
    exact ⟨(H.R _).norm_basis _, support_mono (H.bound _ hi)
      ((H.R _).supported ((H.R _).basis _).property)⟩
  | succ n =>
    rw [h] at he
    have hi := ((slot_strict _) (Nat.lt_succ_self n)).trans_eq he
    exact ⟨H.unit _ hi, H.support _ hi⟩

def first (p : ℝ≥0∞) [Fact (1 ≤ p)] (hf : p ≠ ∞) {C : ℝ} (hC : 1 ≤ C) :
    State p C 0 := by
  have he : window 1 = Icc (-1) 1 := Set.ext fun x => (show |x| ≤ 1 ↔ -1 ≤ x ∧ x ≤ 1 from abs_le)
  have hv : volume (window 1) ≠ 0 := by rw [he, Real.volume_Icc]; norm_num
  let R := HistoryRegion.full (p := p) hf hC (window 1) (window_meas 1)
    (show (-1:ℝ) ≤ 1 by norm_num) he.le hv
  exact ⟨1, one_pos, fun _ => R, fun _ _ => Subset.refl _, fun _ => 0, by simp, by simp⟩

def next {e : ℝ} (D : Step g S C e s H.r H.target) : State p C (s+1) := by
  have inc : H.r ≤ D.r' := le_trans (le_add_of_nonneg_right (Nat.cast_nonneg _)) D.growth.le
  refine ⟨D.r', H.pos.trans_le inc, fun i => if i = s+1 then D.A.R else H.R i,
    ?_, fun i => if i = s then D.A.u else H.U i, ?_, ?_⟩
  · intro i hi
    split_ifs with h
    · rw [D.shell]; exact sdiff_subset
    · exact (H.bound i (by omega)).trans (window_mono inc)
  · intro i hi
    split_ifs with h
    · exact D.A.norm_u
    · exact H.unit _ (by omega)
  · intro i hi
    split_ifs with h
    · exact support_mono (by rw [D.shell]; exact sdiff_subset) D.A.u_supported
    · exact support_mono (window_mono inc) (H.support _ (by omega))

end State

/-- All data required from the history after the stage choices have been made. -/
structure Run (g : RealLp p) (S : Set ℝ) (C : ℝ) (e : ℕ → ℝ) where
  A : ℕ → Shell p C
  r : ℕ → ℝ
  pos : ∀ s, 0 < r s
  growth : ∀ s, r s + s < r (s+1)
  R : ℕ → HistoryRegion p C
  initial : (R 0).set = window (r 0)
  first_space : (R 0).space = supportedSubmodule (R 0).set
  fresh : ∀ s, R (s+1) = (A s).R
  shell : ∀ s, (A s).R.set = window (r (s+1)) \ window (r s)
  shifts : ∀ s i, (A s).F.a i ∈ S ∧ r s + s < |(A s).F.a i| ∧ |(A s).F.a i| ≤ r (s+1)
  gap : ∀ (s : ℕ) i j, i ≠ j → (s : ℝ) < |(A s).F.a i - (A s).F.a j|
  error : ∀ s, (A s).F.Error g
    (request R (fun t => (A t).u) (schedule.stageVisit s).1 (schedule.stageVisit s).2) (e s)

theorem exists_run (hf : p ≠ ∞) (hC : 1 ≤ C) (supply : Supply g S C false)
    {e : ℕ → ℝ} (he : ∀ s, 0 < e s) : Nonempty (Run g S C e) := by
  let pick (s : ℕ) (H : State p C s) :=
    Classical.choice (step_exists hf supply s (he s) H.pos H.target_good.1 H.target_good.2)
  let H : ∀ s : ℕ, State p C s := Nat.rec (State.first p hf hC)
    (fun s X => X.next (pick s X))
  let D (s : ℕ) := pick s (H s)
  let R (i : ℕ) := (H i).R i
  have keepR (i s : ℕ) (hi : i ≤ s) : (H s).R i = R i := by
    induction s, hi using Nat.le_induction with
    | base => rfl
    | succ s hi ih =>
      change (if i = s+1 then (D s).A.R else (H s).R i) = _
      rw [ite_eq_right (by omega), ih]
  have keepU (i s : ℕ) (hi : i < s) : (H s).U i = (D i).A.u := by
    induction s, hi using Nat.le_induction with
    | base =>
      change (if i = i then (D i).A.u else (H i).U i) = _
      rw [ite_eq_left rfl]
    | succ s hi ih =>
      change (if i = s then (D s).A.u else (H s).U i) = _
      rw [ite_eq_right (by omega), ih]
  refine ⟨⟨fun s => (D s).A, fun s => (H s).r, fun s => (H s).pos,
    fun s => (D s).growth, R, rfl, rfl, ?_, fun s => (D s).shell, fun s => (D s).shifts,
    fun s => (D s).gap, ?_⟩⟩
  · intro s
    change (if s+1 = s+1 then (D s).A.R else (H s).R (s+1)) = _
    rw [ite_eq_left rfl]
  · intro s
    have h : (H s).target =
        request R (fun t => (D t).A.u) (schedule.stageVisit s).1 (schedule.stageVisit s).2 := by
      have hh := slot_visit s
      rw [State.target]
      cases hn : (schedule.stageVisit s).2 with
      | zero =>
        rw [hn] at hh
        have hi := (selection_le _).trans ((le_slot _ _).trans hh.le)
        exact congrArg (fun A : HistoryRegion p C => (A.basis
          (historySelection (schedule.stageVisit s).1).2).val) (keepR _ _ hi)
      | succ n =>
        rw [hn] at hh
        exact keepU _ _ (((slot_strict _) (Nat.lt_succ_self n)).trans_eq hh)
    rw [← h]
    exact (D s).error

variable {e : ℕ → ℝ}

namespace Run
variable (H : Run g S C e)

theorem mono : StrictMono H.r := strictMono_nat_of_lt_succ fun s =>
  lt_of_le_of_lt (le_add_of_nonneg_right (Nat.cast_nonneg _)) (H.growth s)

theorem region_subset (s : ℕ) : (H.R s).set ⊆ window (H.r s) := by
  cases s with
  | zero => rw [H.initial]
  | succ s => rw [H.fresh, H.shell]; exact sdiff_subset

theorem pairwise : Pairwise fun i j => Disjoint (H.R i).set (H.R j).set := by
  have h (i j : ℕ) (hij : i < j) : Disjoint (H.R i).set (H.R j).set := by
    cases j with
    | zero => omega
    | succ j =>
      rw [H.fresh, H.shell]
      apply disjoint_left.mpr
      intro x hx hy
      exact hy.2 (window_mono (H.mono.monotone (Nat.le_of_lt_succ hij)) (H.region_subset i hx))
  intro i j hij
  rcases lt_or_gt_of_ne hij with h' | h'
  · exact h i j h'
  · exact (h j i h').symm

theorem shell_pairwise : Pairwise fun i j => Disjoint (H.A i).R.set (H.A j).R.set := by
  intro i j hij
  rw [← H.fresh, ← H.fresh]
  exact H.pairwise (by omega)

theorem cover : ⋃ i, (H.R i).set = univ := by
  have h (s : ℕ) : window (H.r s) ⊆ ⋃ i, (H.R i).set := by
    induction s with
    | zero => rw [← H.initial]; exact subset_iUnion (fun i => (H.R i).set) 0
    | succ s ih =>
      intro x hx
      by_cases hm : x ∈ window (H.r s)
      · exact ih hm
      · exact mem_iUnion.mpr ⟨s+1, by rw [H.fresh, H.shell]; exact ⟨hx, hm⟩⟩
  apply eq_univ_of_forall
  intro x
  obtain ⟨s, hs⟩ := exists_nat_gt |x|
  exact h (s+1) (show |x| ≤ H.r (s+1) by linarith [H.growth s, H.pos s])

def target (s : ℕ) := request H.R (fun t => (H.A t).u)
  (schedule.stageVisit s).1 (schedule.stageVisit s).2

theorem target_slot (j n : ℕ) : H.target (slot j n) = request H.R (fun t => (H.A t).u) j n := by
  rw [target, slot, Equiv.apply_symm_apply]

theorem norm_target (s : ℕ) : ‖H.target s‖ = 1 := by
  rw [target]
  cases (schedule.stageVisit s).2 with
  | zero => exact (H.R _).norm_basis _
  | succ n => exact (H.A _).norm_u

theorem target_supported (s : ℕ) : H.target s ∈ supportedSubmodule (window (H.r s)) := by
  have hh := slot_visit s
  rw [target]
  cases hn : (schedule.stageVisit s).2 with
  | zero =>
    rw [hn] at hh
    have hi := (selection_le _).trans ((le_slot _ _).trans hh.le)
    exact support_mono ((H.region_subset _).trans (window_mono (H.mono.monotone hi)))
      ((H.R _).supported ((H.R _).basis _).property)
  | succ n =>
    rw [hn] at hh
    have hi := ((slot_strict _) (Nat.lt_succ_self n)).trans_eq hh
    apply support_mono _ (H.A _).u_supported
    rw [H.shell]
    exact sdiff_subset.trans (window_mono (H.mono.monotone hi))

end Run
end SCSUpdate.Ordinary
