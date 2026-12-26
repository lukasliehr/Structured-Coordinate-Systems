module

public import Lean_Code.ShowcaseProofs.C.RunCells

@[expose] public section

/-! # The packet rows and residuals of one signed run -/

noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace ShowcaseProofs
namespace SignedRun

open SchauderTranslates.LpConstruction (SupportedOn IsCompactStep)
open StructuredBases.PositiveTranslates.Forest
  (primalScale dualScale blockUnit blockUnit_apply)

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {κ : ℝ} (run : SignedRun p κ)

/-- The chronological stage for a root and one of its visits. -/
def visitStage (j n : ℕ) : ℕ := run.schedule.stageVisit.symm (j, n)

@[simp] theorem stageVisit_visitStage (j n : ℕ) :
    run.schedule.stageVisit (run.visitStage j n) = (j, n) :=
  run.schedule.stageVisit.apply_symm_apply _

theorem visitStage_strictMono (j : ℕ) : StrictMono (run.visitStage j) :=
  run.schedule.stageIndex_root_strictMono j

/-- The actual packet chosen by the history at the given visit. -/
def visitPacket (j n : ℕ) := (run.step (run.visitStage j n)).packet

def visitSize (j n : ℕ) : ℕ := (run.visitPacket j n).size

def visitRow (j n : ℕ) (i : Fin (run.visitSize j n)) : LebesgueLp ℂ p :=
  (run.visitPacket j n).row i

def visitAverage (j n : ℕ) : LebesgueLp ℂ p :=
  packetVisitAverage (run.visitRow j n)

def visitTarget (j n : ℕ) : LebesgueLp ℂ p :=
  (run.state (run.visitStage j n)).target

theorem visitSize_pos (j n : ℕ) : 0 < run.visitSize j n := by
  have hN := (run.state (run.visitStage j n + 1)).lastSize_pos
  rwa [(run.step (run.visitStage j n)).size_eq] at hN

theorem visitAverage_norm (j n : ℕ) : ‖run.visitAverage j n‖ = 1 :=
  (run.visitPacket j n).average_norm

theorem visitAverage_eq_sum (j n : ℕ) :
    run.visitAverage j n =
      ∑ i, blockUnit p.toReal (run.visitSize j n) i • run.visitRow j n i := by
  unfold visitAverage packetVisitAverage
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [blockUnit_apply, StructuredBases.ofReal_smul_Lp]

/-- A stored residual changes only when its root is visited. -/
theorem rootResidual_succ_of_ne {t j : ℕ} (h : j ≠ (run.schedule.stageVisit t).1) :
    (run.state (t + 1)).rootResidual j = (run.state t).rootResidual j := by
  rw [(run.step t).rootResidual_eq, ite_eq_right h]

theorem rootResidual_persistent {s t j : ℕ} (hst : s ≤ t)
    (hskip : ∀ u, s ≤ u → u < t → (run.schedule.stageVisit u).1 ≠ j) :
    (run.state t).rootResidual j = (run.state s).rootResidual j := by
  revert hskip
  induction t, hst using Nat.le_induction with
  | base => intro _; rfl
  | succ t hst ih =>
    intro hskip
    rw [run.rootResidual_succ_of_ne (hskip t hst (Nat.lt_succ_self _)).symm]
    exact ih fun u hsu hut => hskip u hsu (hut.trans (Nat.lt_succ_self _))

/-- There is no visit to this root strictly between two consecutive visit stages. -/
theorem no_root_visit_between {j n u : ℕ} (hlo : run.visitStage j n < u)
    (hhi : u < run.visitStage j (n + 1)) : (run.schedule.stageVisit u).1 ≠ j := by
  intro hroot
  let m := (run.schedule.stageVisit u).2
  have hu : run.visitStage j m = u := by
    dsimp only [visitStage, m]
    rw [← hroot, Prod.eta, Equiv.symm_apply_apply]
  have hnm := (run.visitStage_strictMono j).lt_iff_lt.mp (hlo.trans_eq hu.symm)
  have hmn := (run.visitStage_strictMono j).lt_iff_lt.mp (hu.trans_lt hhi)
  omega

theorem rootResidual_after_visit (j n : ℕ) :
    (run.state (run.visitStage j n + 1)).rootResidual j =
      packetNextResidual (run.visitTarget j n) (run.visitRow j n) := by
  rw [(run.step (run.visitStage j n)).rootResidual_eq]
  simp only [run.stageVisit_visitStage]
  rfl

theorem visitTarget_zero (j : ℕ) : run.visitTarget j 0 = run.rootVec j :=
  run.target_at_firstStage j

theorem visitTarget_succ (j n : ℕ) : run.visitTarget j (n + 1) =
    packetNextResidual (run.visitTarget j n) (run.visitRow j n) := by
  have hlt : run.visitStage j n < run.visitStage j (n + 1) :=
    run.visitStage_strictMono j (Nat.lt_succ_self n)
  have hkeep := run.rootResidual_persistent (j := j) (Nat.succ_le_of_lt hlt)
    (fun u h₁ h₂ => run.no_root_visit_between (Nat.lt_of_succ_le h₁) h₂)
  unfold visitTarget
  rw [SignedHistoryState.target, run.stageVisit_visitStage, ite_eq_right (Nat.succ_ne_zero n)]
  exact hkeep.trans (run.rootResidual_after_visit j n)

/-- Each actual target is the prescribed signed residual formed from the averages
of previous packets of the same root in this run. -/
theorem visitTarget_eq_residual (j n : ℕ) :
    run.visitTarget j n =
      residual (primalScale p.toReal 2) (run.rootVec j) (run.visitAverage j) n := by
  induction n with
  | zero => exact run.visitTarget_zero j
  | succ n ih =>
    rw [run.visitTarget_succ, packetNextResidual, residual, ih]
    rfl

theorem visitTarget_valid (j n : ℕ) :
    IsCompactStep p (run.visitTarget j n) ∧ ‖run.visitTarget j n‖ = 1 ∧
      SupportedOn (run.visitTarget j n)
        (Set.Icc (-(run.state (run.visitStage j n)).radius) (run.state (run.visitStage j n)).radius) :=
  (run.state (run.visitStage j n)).target_valid

theorem visitTranslate_eq (j n : ℕ) (i : Fin (run.visitSize j n)) :
    ShowcaseProofs.translate ((run.visitPacket j n).shift i)
      (run.state (run.visitStage j n + 1)).generator =
      (run.visitPacket j n).scale • (run.visitRow j n i +
        dualScale p.toReal (run.visitSize j n) •
          residual (primalScale p.toReal 2) (run.rootVec j) (run.visitAverage j) n) := by
  rw [← run.visitTarget_eq_residual, (run.step (run.visitStage j n)).generator_eq]
  exact (run.visitPacket j n).translate_eq i

/-- The index of the exact coordinate cell created for the row entry. -/
def visitCellIndex (j n : ℕ) (i : Fin (run.visitSize j n)) : ℕ :=
  (run.state (run.visitStage j n)).cells.length + i.val

theorem visitCellIndex_eq_cell (j n : ℕ) (i : Fin (run.visitSize j n)) :
    run.cell (run.visitCellIndex j n i) = (run.step (run.visitStage j n)).coordinateCell i :=
  run.cell_at_row_birth _ i

theorem visitRow_eq_cellFirst (j n : ℕ) (i : Fin (run.visitSize j n)) :
    run.visitRow j n i = ((run.cell (run.visitCellIndex j n i)).haar.basis 0).val := by
  rw [run.visitCellIndex_eq_cell]
  exact ((run.step (run.visitStage j n)).coordinate_first i).symm

theorem visitCellIndex_marked (j n : ℕ) (i : Fin (run.visitSize j n)) :
    (run.cell (run.visitCellIndex j n i)).coordinate = true := by
  rw [run.visitCellIndex_eq_cell]
  exact (run.step (run.visitStage j n)).coordinate_marked i

end SignedRun

namespace VisitDepths

variable {β : ℝ} (D : VisitDepths β)

private theorem mul_add_lt_mul_add_lex {M a b x y : ℕ} (hx : x < M) (hy : y < M) :
    M * a + x < M * b + y ↔ a < b ∨ a = b ∧ x < y := by
  rcases lt_trichotomy a b with hab | hab | hba
  · have h := Nat.mul_le_mul_left M (Nat.succ_le_of_lt hab)
    rw [Nat.mul_succ] at h
    exact ⟨fun _ => Or.inl hab, fun _ => by omega⟩
  · subst b
    simp
  · have h := Nat.mul_le_mul_left M (Nat.succ_le_of_lt hba)
    rw [Nat.mul_succ] at h
    constructor
    · omega
    · rintro (hab | ⟨hab, _⟩) <;> omega

/-- The closed-form visit count counts exactly the earlier visits to each root
at a chronological cutoff. -/
theorem stageIndex_lt_round_cutoff_iff (J : ℕ) (i : Fin (D.roundSize J)) (j n : ℕ) :
    D.stageVisit.symm (j, n) < blockIndexEquiv D.roundSize_pos ⟨J, i⟩ ↔
      n < D.visitsBefore J i j := by
  obtain ⟨K, hK, _⟩ := D.existsUnique_visitRound (j, n)
  let offset := blockOffset D.roundSize
  let k := (D.roundVisitEquiv K).symm ⟨(j, n), hK⟩
  change D.stageVisit.symm (j, n) < offset J + i.val ↔ _
  rw [D.stageIndex_at_round hK]
  change offset K + k.val < offset J + i.val ↔ _
  have hmono := blockOffset_strictMono D.roundSize_pos
  have hqBound (hi : D.depth J ≤ i.val) :
      D.depth J + (i.val - D.depth J) / (J + 1) < D.depth (J + 1) := by
    have h := D.isVisit_level_lt (D.isVisit_roundVisit J i)
    simpa only [roundVisit, ite_eq_right (not_lt_of_ge hi)] using h
  rcases lt_trichotomy K J with hKJ | rfl | hJK
  · have hKoffset : offset (K + 1) ≤ offset J := hmono.monotone (Nat.succ_le_of_lt hKJ)
    have hk := k.isLt
    have hoff : offset (K + 1) = offset K + D.roundSize K :=
      blockOffset_succ D.roundSize K
    have hleft : offset K + k.val < offset J + i.val := by omega
    have hj : j < J := (D.isVisit_root_le hK).trans_lt hKJ
    have hn : n < D.depth J := (D.isVisit_level_lt hK).trans_le
      (D.strictMono.monotone (Nat.succ_le_of_lt hKJ))
    have hright : n < D.visitsBefore J i j := by
      by_cases hi : i.val < D.depth J
      · simpa only [visitsBefore, ite_eq_left hi, ite_eq_left hj] using hn
      · rw [visitsBefore, ite_eq_right hi, ite_eq_left hj.le]
        exact hn.trans_le ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    exact ⟨fun _ => hright, fun _ => hleft⟩
  · have hj := D.isVisit_root_le hK
    change offset K + (if n < D.depth K then n else
      D.depth K + ((K + 1) * (n - D.depth K) + j)) < offset K + i.val ↔ _
    rw [Nat.add_lt_add_iff_left]
    by_cases hn : n < D.depth K
    · have hj' : j = K := by
        rcases hK with hc | hc
        · exact hc.1
        · exact (not_lt_of_ge hc.2.1 hn).elim
      subst j
      by_cases hi : i.val < D.depth K
      · simp [hn, visitsBefore, hi]
      · rw [ite_eq_left hn, visitsBefore, ite_eq_right hi, ite_eq_left le_rfl]
        exact ⟨fun _ => hn.trans_le ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)),
          fun _ => hn.trans_le (Nat.le_of_not_gt hi)⟩
    · rw [ite_eq_right hn]
      by_cases hi : i.val < D.depth K
      · have hr : D.visitsBefore K i j ≤ D.depth K := by
          unfold visitsBefore
          split_ifs <;> omega
        omega
      · let q := (i.val - D.depth K) / (K + 1)
        let r := (i.val - D.depth K) % (K + 1)
        have hr : r < K + 1 := Nat.mod_lt _ (Nat.succ_pos _)
        have hj' : j < K + 1 := Nat.lt_succ_of_le hj
        have hiEq : i.val = D.depth K + ((K + 1) * q + r) := by
          have hqr : (K + 1) * q + r = i.val - D.depth K :=
            Nat.div_add_mod _ _
          omega
        have hlex :
            D.depth K + ((K + 1) * (n - D.depth K) + j) < i.val ↔
              n - D.depth K < q ∨ n - D.depth K = q ∧ j < r := by
          rw [hiEq, Nat.add_lt_add_iff_left]
          exact mul_add_lt_mul_add_lex hj' hr
        rw [hlex]
        change _ ↔ n < if i.val < D.depth K then _ else if j ≤ K then
          D.depth K + q + (if j < r then 1 else 0) else 0
        rw [ite_eq_right hi, ite_eq_left hj]
        split_ifs <;> omega
  · have hJoffset := hmono.monotone (Nat.succ_le_of_lt hJK)
    have hoff : offset (J + 1) = offset J + D.roundSize J :=
      blockOffset_succ D.roundSize J
    have hi := i.isLt
    have hleft : ¬ offset K + k.val < offset J + i.val := by
      change offset (J + 1) ≤ offset K at hJoffset
      omega
    have hright : ¬ n < D.visitsBefore J i j := by
      by_cases hj : j ≤ J
      · have hjK : j < K := hj.trans_lt hJK
        have hnK : D.depth K ≤ n := by
          rcases hK with hc | hc
          · exact (hjK.ne hc.1).elim
          · exact hc.2.1
        have hn : D.depth (J + 1) ≤ n :=
          (D.strictMono.monotone (Nat.succ_le_of_lt hJK)).trans hnK
        by_cases hi : i.val < D.depth J
        · have hcap : D.visitsBefore J i j ≤ D.depth J := by
            rw [visitsBefore, ite_eq_left hi]
            split_ifs <;> omega
          exact not_lt_of_ge (hcap.trans ((D.strictMono (Nat.lt_succ_self J)).le.trans hn))
        · have hq := hqBound (Nat.le_of_not_gt hi)
          rw [visitsBefore, ite_eq_right hi, ite_eq_left hj]
          have hbonus : (if j < (i.val - D.depth J) % (J + 1) then 1 else 0) ≤ 1 := by
            split_ifs <;> decide
          exact not_lt_of_ge ((Nat.add_le_add_left hbonus _).trans ((Nat.succ_le_of_lt hq).trans hn))
      · have hj' : ¬ j < J := fun h => hj h.le
        have hj'' : j ≠ J := fun h => hj h.le
        by_cases hi : i.val < D.depth J <;> simp [visitsBefore, hi, hj, hj', hj'']
    exact iff_of_false hleft hright

/-- The completed visit count before any chronological stage. -/
def visitsBeforeStage (t j : ℕ) : ℕ :=
  let b := (blockIndexEquiv D.roundSize_pos).symm t
  D.visitsBefore b.1 b.2 j

theorem stageIndex_lt_iff_visitsBeforeStage (t j n : ℕ) :
    D.stageVisit.symm (j, n) < t ↔ n < D.visitsBeforeStage t j := by
  let b := (blockIndexEquiv D.roundSize_pos).symm t
  have h := D.stageIndex_lt_round_cutoff_iff b.1 b.2 j n
  have hb : blockIndexEquiv D.roundSize_pos ⟨b.1, b.2⟩ = t :=
    (blockIndexEquiv D.roundSize_pos).apply_symm_apply _
  rwa [hb] at h

/-- At the active root, the completed visit count is the active visit's index. -/
theorem visitsBeforeStage_active (t : ℕ) :
    D.visitsBeforeStage t (D.stageVisit t).1 = (D.stageVisit t).2 := by
  let v := D.stageVisit t
  have ht : D.stageVisit.symm (v.1, v.2) = t := by
    rw [Prod.eta]
    exact D.stageVisit.symm_apply_apply _
  change D.visitsBeforeStage t v.1 = v.2
  apply le_antisymm
  · by_contra! h
    have h' := (D.stageIndex_lt_iff_visitsBeforeStage t v.1 v.2).mpr h
    exact (lt_irrefl t) (ht ▸ h')
  · by_contra! h
    have h' : D.stageVisit.symm (v.1, D.visitsBeforeStage t v.1) < D.stageVisit.symm (v.1, v.2) :=
      D.stageIndex_root_strictMono v.1 h
    rw [ht] at h'
    exact (lt_irrefl _) ((D.stageIndex_lt_iff_visitsBeforeStage t v.1 _).mp h')

end VisitDepths

end ShowcaseProofs
