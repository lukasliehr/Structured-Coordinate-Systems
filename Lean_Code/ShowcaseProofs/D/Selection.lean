module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Find

@[expose] public section

/-! The diagonal eligibility schedule of `Showcase-D.tex` (`lem:selection`).
The stage, row, and column indices start at zero. -/

noncomputable section

namespace ShowcaseProofs

/-- A natural-number rank for diagonal order, with ties broken by the row index. -/
def diagonalRank (p : ℕ × ℕ) : ℕ :=
  (p.1 + p.2) * (p.1 + p.2) + p.1

private theorem diagonalRank_lt_of_sum_lt {p q : ℕ × ℕ}
    (h : p.1 + p.2 < q.1 + q.2) : diagonalRank p < diagonalRank q := by
  let s := p.1 + p.2
  let t := q.1 + q.2
  change s < t at h
  change s * s + p.1 < t * t + q.1
  have hp : p.1 ≤ s := Nat.le_add_right _ _
  calc
    s * s + p.1 < (s + 1) * (s + 1) := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
      omega
    _ ≤ t * t := Nat.mul_le_mul h h
    _ ≤ t * t + q.1 := Nat.le_add_right _ _

theorem diagonalRank_lt_iff {p q : ℕ × ℕ} :
    diagonalRank p < diagonalRank q ↔
      p.1 + p.2 < q.1 + q.2 ∨ (p.1 + p.2 = q.1 + q.2 ∧ p.1 < q.1) := by
  constructor
  · intro h
    rcases lt_trichotomy (p.1 + p.2) (q.1 + q.2) with hsum | hsum | hsum
    · exact Or.inl hsum
    · exact Or.inr ⟨hsum, by simpa only [diagonalRank, hsum, Nat.add_lt_add_iff_left] using h⟩
    · exact (h.asymm (diagonalRank_lt_of_sum_lt hsum)).elim
  · rintro (hsum | ⟨hsum, hrow⟩)
    · exact diagonalRank_lt_of_sum_lt hsum
    · simpa only [diagonalRank, hsum, Nat.add_lt_add_iff_left] using hrow

theorem diagonalRank_injective : Function.Injective diagonalRank := by
  intro p q h
  have hsum : p.1 + p.2 = q.1 + q.2 := by
    rcases lt_trichotomy (p.1 + p.2) (q.1 + q.2) with hsum | hsum | hsum
    · exact ((diagonalRank_lt_of_sum_lt hsum).ne h).elim
    · exact hsum
    · exact ((diagonalRank_lt_of_sum_lt hsum).ne h.symm).elim
  have hrow : p.1 = q.1 := by simpa only [diagonalRank, hsum, Nat.add_left_cancel_iff] using h
  exact Prod.ext hrow (by omega)

def EligibleRank (bound : ℕ) (history : Finset (ℕ × ℕ)) (r : ℕ) : Prop :=
  ∃ p : ℕ × ℕ, p.1 < bound ∧ p ∉ history ∧ diagonalRank p = r

theorem exists_eligibleRank (bound : ℕ) (positive : 0 < bound)
    (history : Finset (ℕ × ℕ)) : ∃ r, EligibleRank bound history r := by
  let k := history.sup Prod.snd + 1
  refine ⟨diagonalRank (0, k), (0, k), positive, ?_, rfl⟩
  intro h
  have hk : k ≤ history.sup Prod.snd := Finset.le_sup (f := Prod.snd) h
  exact (Nat.not_succ_le_self _) hk

open Classical in
def nextSelection (bound : ℕ) (positive : 0 < bound)
    (history : Finset (ℕ × ℕ)) : ℕ × ℕ :=
  Classical.choose (Nat.find_spec (exists_eligibleRank bound positive history))

open Classical in
private theorem nextSelection_spec (bound : ℕ) (positive : 0 < bound)
    (history : Finset (ℕ × ℕ)) :
    (nextSelection bound positive history).1 < bound ∧
      nextSelection bound positive history ∉ history ∧
      ∀ p : ℕ × ℕ, p.1 < bound → p ∉ history →
        diagonalRank (nextSelection bound positive history) ≤ diagonalRank p := by
  have h := Classical.choose_spec (Nat.find_spec (exists_eligibleRank bound positive history))
  change (nextSelection bound positive history).1 < bound ∧
    nextSelection bound positive history ∉ history ∧
    diagonalRank (nextSelection bound positive history) =
      Nat.find (exists_eligibleRank bound positive history) at h
  refine ⟨h.1, h.2.1, fun p hrow hnew => ?_⟩
  rw [h.2.2]
  exact Nat.find_min' _ ⟨p, hrow, hnew, rfl⟩

open Classical in
def selectionHistory (available : ℕ → ℕ) (positive : ∀ j, 0 < available j) :
    ℕ → Finset (ℕ × ℕ)
  | 0 => ∅
  | j + 1 =>
    let history := selectionHistory available positive j
    insert (nextSelection (available j) (positive j) history) history

/-- At stage `j`, choose the first unused pair in diagonal order whose row is below
`available j`. -/
def selectionSchedule (available : ℕ → ℕ) (positive : ∀ j, 0 < available j) (j : ℕ) :
    ℕ × ℕ :=
  nextSelection (available j) (positive j) (selectionHistory available positive j)

variable {available : ℕ → ℕ} {positive : ∀ j, 0 < available j}

private theorem mem_selectionHistory_iff {j : ℕ} {p : ℕ × ℕ} :
    p ∈ selectionHistory available positive j ↔
      ∃ i < j, selectionSchedule available positive i = p := by
  classical
  induction j with
  | zero => simp [selectionHistory]
  | succ j ih =>
    rw [selectionHistory, Finset.mem_insert, ih]
    change (p = selectionSchedule available positive j ∨
      ∃ i < j, selectionSchedule available positive i = p) ↔
      ∃ i < j + 1, selectionSchedule available positive i = p
    constructor
    · rintro (h | ⟨i, hi, h⟩)
      · exact ⟨j, Nat.lt_succ_self j, h.symm⟩
      · exact ⟨i, Nat.lt_succ_of_lt hi, h⟩
    · rintro ⟨i, hi, h⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
      · exact Or.inr ⟨i, hlt, h⟩
      · exact Or.inl h.symm

/-- The selected pair is eligible and unused and has the least rank among such pairs. -/
theorem selectionSchedule_spec (j : ℕ) :
    (selectionSchedule available positive j).1 < available j ∧
      (∀ i < j, selectionSchedule available positive i ≠ selectionSchedule available positive j) ∧
      ∀ p : ℕ × ℕ, p.1 < available j →
        (∀ i < j, selectionSchedule available positive i ≠ p) →
        diagonalRank (selectionSchedule available positive j) ≤ diagonalRank p := by
  have h := nextSelection_spec (available j) (positive j) (selectionHistory available positive j)
  refine ⟨h.1, fun i hi heq => h.2.1 (mem_selectionHistory_iff.mpr ⟨i, hi, heq⟩), ?_⟩
  intro p hrow hnew
  apply h.2.2 p hrow
  intro hp
  obtain ⟨i, hi, heq⟩ := mem_selectionHistory_iff.mp hp
  exact hnew i hi heq

theorem selectionSchedule_injective :
    Function.Injective (selectionSchedule available positive) := by
  intro i j h
  rcases lt_trichotomy i j with hij | hij | hij
  · exact ((selectionSchedule_spec j).2.1 i hij h).elim
  · exact hij
  · exact ((selectionSchedule_spec i).2.1 j hij h.symm).elim

/-- Each row is visited in strictly increasing column order. -/
theorem selectionSchedule_snd_lt_snd {i j : ℕ} (hij : i < j)
    (hrow : (selectionSchedule available positive i).1 =
      (selectionSchedule available positive j).1) :
    (selectionSchedule available positive i).2 < (selectionSchedule available positive j).2 := by
  by_contra! h
  rcases Nat.lt_or_eq_of_le h with hlt | heq
  · have hless : diagonalRank (selectionSchedule available positive j) <
        diagonalRank (selectionSchedule available positive i) :=
      diagonalRank_lt_of_sum_lt (by omega)
    have heligible : (selectionSchedule available positive j).1 < available i :=
      hrow ▸ (selectionSchedule_spec i).1
    have hfresh (l : ℕ) (hl : l < i) :
        selectionSchedule available positive l ≠ selectionSchedule available positive j :=
      (selectionSchedule_spec j).2.1 l (hl.trans hij)
    exact hless.not_ge ((selectionSchedule_spec i).2.2 _ heligible hfresh)
  · exact (selectionSchedule_spec j).2.1 i hij (Prod.ext hrow heq.symm)

/-- Eventual eligibility of every row makes the schedule a bijection onto all pairs. -/
theorem selectionSchedule_bijective
    (eventuallyEligible : ∀ row, ∃ j₀, ∀ j ≥ j₀, row < available j) :
    Function.Bijective (selectionSchedule available positive) := by
  refine ⟨selectionSchedule_injective, fun p => ?_⟩
  by_contra! hmissing
  obtain ⟨j₀, heligible⟩ := eventuallyEligible p.1
  let f (i : Fin (diagonalRank p + 1)) : Fin (diagonalRank p) :=
    ⟨diagonalRank (selectionSchedule available positive (j₀ + i)), by
      have hle := (selectionSchedule_spec (j₀ + i)).2.2 p
        (heligible _ (Nat.le_add_right _ _)) (fun l _ => hmissing l)
      exact lt_of_le_of_ne hle (fun heq => hmissing _ (diagonalRank_injective heq))⟩
  have hf : Function.Injective f := by
    intro i j heq
    apply Fin.ext
    exact Nat.add_left_cancel (selectionSchedule_injective
      (diagonalRank_injective (congrArg Fin.val heq)))
  have hcard : diagonalRank p + 1 ≤ diagonalRank p := by
    simpa using Fintype.card_le_of_injective f hf
  exact (Nat.not_succ_le_self _) hcard

end ShowcaseProofs
