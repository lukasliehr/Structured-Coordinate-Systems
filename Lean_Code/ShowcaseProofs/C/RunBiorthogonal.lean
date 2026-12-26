module

public import Lean_Code.ShowcaseProofs.C.RunReferenceData
public import Lean_Code.ShowcaseProofs.C.RunRows
public import Lean_Code.ShowcaseProofs.C.OneRoot

@[expose] public section

/-! # Biorthogonal coordinates for the actual chronological signed atoms -/

noncomputable section

open MeasureTheory Finset
open scoped BigOperators ENNReal

namespace ShowcaseProofs.SignedRun

open StructuredBases
open StructuredBases.PositiveTranslates.Forest

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {κ : ℝ} (R : SignedRun p κ)

/-- Read a root coefficient after removing the marked coordinate component. -/
def referenceRootScalar (hpf : p ≠ ∞) (j : ℕ) : LebesgueLp ℂ p →L[ℂ] ℂ :=
  (R.rootCells.rootCoord j).comp (ContinuousLinearMap.id ℂ _ - R.rootCells.projection hpf)

/-- Read a row coefficient at its permanent marked cell. -/
def referenceRowScalar (j n : ℕ) (i : Fin (R.visitSize j n)) : LebesgueLp ℂ p →L[ℂ] ℂ :=
  R.rootCells.markedCoord (R.visitCellIndex j n i)

def referenceRowMean (j n : ℕ) : LebesgueLp ℂ p →L[ℂ] ℂ :=
  (dualScale p.toReal (R.visitSize j n) : ℂ) • ∑ i, R.referenceRowScalar j n i

/-- The finite recurrence for the scalar residual, as continuous linear maps. -/
def referenceOmega (hpf : p ≠ ∞) (j n : ℕ) : LebesgueLp ℂ p →L[ℂ] ℂ :=
  Nat.rec (R.referenceRootScalar hpf j)
    (fun l ω => (dualScale p.toReal 2 : ℂ) • (ω - R.referenceRowMean j l)) n

def visitCoord (hpf : p ≠ ∞) (j n : ℕ) (i : Fin (R.visitSize j n)) : LebesgueLp ℂ p →L[ℂ] ℂ :=
  R.referenceRowScalar j n i +
    (blockUnit p.toReal (R.visitSize j n) i / 2) •
      (R.referenceOmega hpf j n - R.referenceRowMean j n)

theorem referenceRootScalar_apply (hpf : p ≠ ∞) (j : ℕ) (F : LebesgueLp ℂ p) :
    R.referenceRootScalar hpf j F = R.rootCells.rootCoord j (F - R.rootCells.projection hpf F) :=
  rfl

theorem referenceRowMean_apply (j n : ℕ) (F : LebesgueLp ℂ p) :
    R.referenceRowMean j n F = blockMean p.toReal (fun i => R.referenceRowScalar j n i F) := by
  simp [referenceRowMean, blockMean_apply, smul_apply]

theorem referenceOmega_apply (hpf : p ≠ ∞) (j n : ℕ) (F : LebesgueLp ℂ p) :
    R.referenceOmega hpf j n F =
      rowOmega (dualScale p.toReal 2 : ℂ) (R.referenceRootScalar hpf j F)
        (fun l => blockMean p.toReal (fun i => R.referenceRowScalar j l i F)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (dualScale p.toReal 2 : ℂ) *
      (R.referenceOmega hpf j n F - R.referenceRowMean j n F) = _
    rw [referenceRowMean_apply, ih, rowOmega]

theorem visitCoord_apply (hpf : p ≠ ∞) (j n : ℕ) (i : Fin (R.visitSize j n)) (F : LebesgueLp ℂ p) :
    R.visitCoord hpf j n i F =
      rowCoord p.toReal (dualScale p.toReal 2 : ℂ) (R.referenceRootScalar hpf j F)
        (fun l k => R.referenceRowScalar j l k F) n i := by
  simp only [visitCoord, add_apply, smul_apply, smul_eq_mul, sub_apply, referenceOmega_apply,
    referenceRowMean_apply, rowCoord, Pi.add_apply, Pi.smul_apply]
  ring

private theorem markedCoord_markedVec (c d : ℕ) (hd : R.rootCells.marked d = true) :
    R.rootCells.markedCoord c (R.rootCells.cellVec d 0) = if c = d then 1 else 0 := by
  classical
  by_cases hcd : c = d
  · subst c
    simp [RootCellSystem.markedCoord, hd, R.rootCells.localCoord_cellVec_same]
  · by_cases hc : R.rootCells.marked c = true
    · rw [RootCellSystem.markedCoord, ite_eq_left hc,
        R.rootCells.localCoord_cellVec_other (Ne.symm hcd), ite_eq_right hcd]
    · simp [RootCellSystem.markedCoord, hc, hcd]

private theorem projection_markedVec (hpf : p ≠ ∞) (c : ℕ) (hc : R.rootCells.marked c = true) :
    R.rootCells.projection hpf (R.rootCells.cellVec c 0) = R.rootCells.cellVec c 0 := by
  classical
  have h := (R.rootCells.projection_spec hpf).2.1 (R.rootCells.cellVec c 0)
  refine h.unique ((hasSum_ite_eq c (R.rootCells.cellVec c 0)).congr_fun fun d => ?_)
  rw [R.markedCoord_markedVec d c hc]
  by_cases hd : d = c
  · subst d
    simp
  · simp [hd]

private theorem referenceRootScalar_markedVec (hpf : p ≠ ∞) (j c : ℕ)
    (hc : R.rootCells.marked c = true) :
    R.referenceRootScalar hpf j (R.rootCells.cellVec c 0) = 0 := by
  rw [R.referenceRootScalar_apply, R.projection_markedVec hpf c hc, sub_self, map_zero]

private theorem referenceRootScalar_rootVec (hpf : p ≠ ∞) (j k : ℕ) :
    R.referenceRootScalar hpf j (R.rootVec k) = if j = k then 1 else 0 := by
  classical
  rw [← R.rootCells_rootVec, R.referenceRootScalar_apply,
    R.rootCells.projection_rootVec hpf, sub_zero, R.rootCells.rootCoord_rootVec]

private theorem referenceRowScalar_rootVec (hpf : p ≠ ∞) (j n : ℕ) (i : Fin (R.visitSize j n))
    (k : ℕ) : R.referenceRowScalar j n i (R.rootVec k) = 0 := by
  have h := (R.rootCells.projection_spec hpf).2.2.1 (R.visitCellIndex j n i) (R.rootCells.rootVec k)
  rw [R.rootCells.projection_rootVec hpf, map_zero] at h
  exact h.symm

private theorem marked_visitCellIndex (j n : ℕ) (i : Fin (R.visitSize j n)) :
    R.rootCells.marked (R.visitCellIndex j n i) = true :=
  R.visitCellIndex_marked j n i

private theorem visitRow_eq_cellVec (j n : ℕ) (i : Fin (R.visitSize j n)) :
    R.visitRow j n i = R.rootCells.cellVec (R.visitCellIndex j n i) 0 :=
  R.visitRow_eq_cellFirst j n i

private theorem visitCellIndex_ne_of_visit_ne {j n k l : ℕ} (h : (j, n) ≠ (k, l))
    (i : Fin (R.visitSize j n)) (a : Fin (R.visitSize k l)) :
    R.visitCellIndex j n i ≠ R.visitCellIndex k l a := by
  intro he
  have he' : (⟨R.visitStage j n + 1, i⟩ : Σ t, Fin (R.blockSize t)) =
      ⟨R.visitStage k l + 1, a⟩ := R.privateCell_injective he
  have hs := congrArg Sigma.fst he'
  exact h (R.schedule.stageVisit.symm.injective (Nat.add_right_cancel hs))

private theorem referenceRootScalar_visitRow (hpf : p ≠ ∞) (j k l : ℕ) (i : Fin (R.visitSize k l)) :
    R.referenceRootScalar hpf j (R.visitRow k l i) = 0 := by
  rw [R.visitRow_eq_cellVec]
  exact R.referenceRootScalar_markedVec hpf j _ (R.marked_visitCellIndex k l i)

private theorem referenceRowScalar_visitRow_same (j n : ℕ) (i k : Fin (R.visitSize j n)) :
    R.referenceRowScalar j n i (R.visitRow j n k) = if i = k then 1 else 0 := by
  classical
  rw [R.visitRow_eq_cellVec, referenceRowScalar,
    R.markedCoord_markedVec _ _ (R.marked_visitCellIndex j n k)]
  simp only [visitCellIndex, Nat.add_left_cancel_iff, Fin.ext_iff]

private theorem referenceRowScalar_visitRow_other {j n k l : ℕ} (h : (j, n) ≠ (k, l))
    (i : Fin (R.visitSize j n)) (a : Fin (R.visitSize k l)) :
    R.referenceRowScalar j n i (R.visitRow k l a) = 0 := by
  rw [R.visitRow_eq_cellVec, referenceRowScalar,
    R.markedCoord_markedVec _ _ (R.marked_visitCellIndex k l a),
    ite_eq_right (R.visitCellIndex_ne_of_visit_ne h i a)]

private theorem referenceRootScalar_visitAverage (hpf : p ≠ ∞) (j k l : ℕ) :
    R.referenceRootScalar hpf j (R.visitAverage k l) = 0 := by
  simp [R.visitAverage_eq_sum, R.referenceRootScalar_visitRow]

private theorem referenceRowScalar_visitAverage_same (j n : ℕ) (i : Fin (R.visitSize j n)) :
    R.referenceRowScalar j n i (R.visitAverage j n) = blockUnit p.toReal (R.visitSize j n) i := by
  classical
  rw [R.visitAverage_eq_sum, map_sum]
  simp only [map_smul, R.referenceRowScalar_visitRow_same, smul_eq_mul, mul_ite, mul_one, mul_zero]
  simp

private theorem referenceRowScalar_visitAverage_other {j n k l : ℕ}
    (h : (j, n) ≠ (k, l)) (i : Fin (R.visitSize j n)) :
    R.referenceRowScalar j n i (R.visitAverage k l) = 0 := by
  simp [R.visitAverage_eq_sum, R.referenceRowScalar_visitRow_other h]

/-- The unscaled atom in a visit row, before multiplying by its packet scale. -/
def visitAtom (j n : ℕ) (i : Fin (R.visitSize j n)) : LebesgueLp ℂ p :=
  R.visitRow j n i + (dualScale p.toReal (R.visitSize j n) : ℂ) • R.visitTarget j n

theorem visitAtom_eq_unscaledOnBlock (j n : ℕ) (i : Fin (R.visitSize j n)) :
    R.visitAtom j n i = R.unscaledOnBlock (R.visitStage j n + 1) i := by
  change _ = R.visitRow j n i + dualScale p.toReal (R.visitSize j n) • R.visitTarget j n
  rw [visitAtom, StructuredBases.ofReal_smul_Lp]

private theorem visitTarget_eq_complex_sum (j n : ℕ) :
    R.visitTarget j n =
      (primalScale p.toReal 2 : ℂ) ^ n • R.rootVec j -
        ∑ l ∈ range n, (primalScale p.toReal 2 : ℂ) ^ (n - l) • R.visitAverage j l := by
  rw [R.visitTarget_eq_residual, residual_eq_sub_sum]
  simp only [← StructuredBases.ofReal_smul_Lp, Complex.ofReal_pow]

private theorem referenceRootScalar_visitAtom (hpf : p ≠ ∞) (j k l : ℕ)
    (a : Fin (R.visitSize k l)) :
    R.referenceRootScalar hpf j (R.visitAtom k l a) =
      if j = k then (dualScale p.toReal (R.visitSize k l) : ℂ) *
        (primalScale p.toReal 2 : ℂ) ^ l else 0 := by
  classical
  by_cases h : j = k <;>
    simp [visitAtom, R.visitTarget_eq_complex_sum, R.referenceRootScalar_visitRow,
      R.referenceRootScalar_visitAverage, R.referenceRootScalar_rootVec, h, smul_eq_mul]

private theorem referenceRowScalar_visitAtom_eq (hpf : p ≠ ∞) (j n k l : ℕ)
    (i : Fin (R.visitSize j n)) (a : Fin (R.visitSize k l)) :
    R.referenceRowScalar j n i (R.visitAtom k l a) =
      R.referenceRowScalar j n i (R.visitRow k l a) -
        (dualScale p.toReal (R.visitSize k l) : ℂ) *
          ∑ s ∈ range l, (primalScale p.toReal 2 : ℂ) ^ (l - s) *
            R.referenceRowScalar j n i (R.visitAverage k s) := by
  simp only [visitAtom, R.visitTarget_eq_complex_sum, map_add, map_smul, map_sub, map_sum,
    R.referenceRowScalar_rootVec hpf, smul_eq_mul, mul_zero, zero_sub]
  ring

private theorem referenceRowScalar_sum_visitAverage (j n k l : ℕ)
    (i : Fin (R.visitSize j n)) :
    (∑ s ∈ range l, (primalScale p.toReal 2 : ℂ) ^ (l - s) *
      R.referenceRowScalar j n i (R.visitAverage k s)) =
      if j = k then
        if n < l then (primalScale p.toReal 2 : ℂ) ^ (l - n) *
          blockUnit p.toReal (R.visitSize j n) i else 0
      else 0 := by
  classical
  by_cases hj : j = k
  · subst k
    rw [ite_eq_left rfl]
    by_cases hn : n < l
    · rw [ite_eq_left hn, Finset.sum_eq_single_of_mem n (mem_range.mpr hn)]
      · rw [R.referenceRowScalar_visitAverage_same]
      · intro s _ hsn
        rw [R.referenceRowScalar_visitAverage_other
          (fun h => hsn ((congrArg Prod.snd h).symm)), mul_zero]
    · rw [ite_eq_right hn]
      refine Finset.sum_eq_zero fun s hs => ?_
      have hsn : s ≠ n := fun h => hn (h ▸ mem_range.mp hs)
      rw [R.referenceRowScalar_visitAverage_other
        (fun h => hsn (congrArg Prod.snd h).symm), mul_zero]
  · rw [ite_eq_right hj]
    refine Finset.sum_eq_zero fun s hs => ?_
    rw [R.referenceRowScalar_visitAverage_other (fun h => hj (congrArg Prod.fst h)), mul_zero]

private theorem referenceRowScalar_visitAtom_early (hpf : p ≠ ∞) (j l : ℕ)
    (a : Fin (R.visitSize j l)) {n : ℕ} (hn : n < l) :
    (fun i => R.referenceRowScalar j n i (R.visitAtom j l a)) =
      (-(dualScale p.toReal (R.visitSize j l) : ℂ) * (primalScale p.toReal 2 : ℂ) ^ (l - n)) •
        blockUnit p.toReal (R.visitSize j n) := by
  funext i
  rw [R.referenceRowScalar_visitAtom_eq hpf,
    R.referenceRowScalar_visitRow_other (fun he => hn.ne (congrArg Prod.snd he)),
    R.referenceRowScalar_sum_visitAverage, ite_eq_left rfl, ite_eq_left hn, Pi.smul_apply, smul_eq_mul]
  ring

private theorem referenceRowScalar_visitAtom_self (hpf : p ≠ ∞) (j l : ℕ) (a : Fin (R.visitSize j l)) :
    (fun i => R.referenceRowScalar j l i (R.visitAtom j l a)) = Pi.single a 1 := by
  classical
  funext i
  rw [R.referenceRowScalar_visitAtom_eq hpf, R.referenceRowScalar_visitRow_same,
    R.referenceRowScalar_sum_visitAverage, ite_eq_left rfl, ite_eq_right (lt_irrefl _)]
  simp [Pi.single_apply]

private theorem referenceRowScalar_visitAtom_late (hpf : p ≠ ∞) (j l : ℕ)
    (a : Fin (R.visitSize j l)) {n : ℕ} (hn : l < n) :
    (fun i => R.referenceRowScalar j n i (R.visitAtom j l a)) = 0 := by
  funext i
  rw [R.referenceRowScalar_visitAtom_eq hpf,
    R.referenceRowScalar_visitRow_other (fun he => hn.ne' (congrArg Prod.snd he)),
    R.referenceRowScalar_sum_visitAverage, ite_eq_left rfl, ite_eq_right (not_lt_of_gt hn), mul_zero, sub_zero]
  rfl

private theorem referenceRowScalar_visitAtom_other (hpf : p ≠ ∞) {j k : ℕ} (hj : j ≠ k)
    (n l : ℕ) (i : Fin (R.visitSize j n)) (a : Fin (R.visitSize k l)) :
    R.referenceRowScalar j n i (R.visitAtom k l a) = 0 := by
  rw [R.referenceRowScalar_visitAtom_eq hpf,
    R.referenceRowScalar_visitRow_other (fun he => hj (congrArg Prod.fst he)),
    R.referenceRowScalar_sum_visitAverage, ite_eq_right hj, mul_zero, sub_zero]

private theorem visitCoord_zero_of_data_zero (hpf : p ≠ ∞) (j n : ℕ)
    (i : Fin (R.visitSize j n)) (F : LebesgueLp ℂ p)
    (hξ : R.referenceRootScalar hpf j F = 0) (hy : ∀ l k, R.referenceRowScalar j l k F = 0) :
    R.visitCoord hpf j n i F = 0 := by
  have hm (l : ℕ) : blockMean p.toReal (fun k => R.referenceRowScalar j l k F) = 0 := by
    rw [show (fun k => R.referenceRowScalar j l k F) = 0 from funext (hy l), map_zero]
  have hω (l : ℕ) :
      rowOmega (dualScale p.toReal 2 : ℂ) (R.referenceRootScalar hpf j F)
        (fun s => blockMean p.toReal (fun k => R.referenceRowScalar j s k F)) l = 0 := by
    induction l with
    | zero => exact hξ
    | succ l ih => rw [rowOmega, ih, hm, sub_zero, mul_zero]
  rw [R.visitCoord_apply, rowCoord, hω n, hm n, sub_self, zero_div, zero_smul, add_zero, hy]

theorem visitCoord_visitAtom_other (hpf : p ≠ ∞) {j k : ℕ} (hj : j ≠ k)
    (n l : ℕ) (i : Fin (R.visitSize j n)) (a : Fin (R.visitSize k l)) :
    R.visitCoord hpf j n i (R.visitAtom k l a) = 0 := by
  refine R.visitCoord_zero_of_data_zero hpf _ _ _ _ ?_ ?_
  · rw [R.referenceRootScalar_visitAtom, ite_eq_right hj]
  · intro n i
    exact R.referenceRowScalar_visitAtom_other hpf hj n l i a

theorem visitCoord_visitAtom (hpf : p ≠ ∞) (hpR : 0 < p.toReal) (j n l : ℕ)
    (i : Fin (R.visitSize j n)) (a : Fin (R.visitSize j l)) :
    R.visitCoord hpf j n i (R.visitAtom j l a) =
      if h : n = l then if Fin.cast (congrArg (R.visitSize j) h) i = a then 1 else 0 else 0 := by
  classical
  have hβρ : (dualScale p.toReal 2 : ℂ) * (primalScale p.toReal 2 : ℂ) = 1 / 2 := by
    have hreal := card_mul_primalScale_mul_dualScale hpR (n := 2) (by decide)
    have hreal' : dualScale p.toReal 2 * primalScale p.toReal 2 = 1 / 2 := by
      norm_num at hreal
      linarith
    rw [← Complex.ofReal_mul, hreal']
    norm_num
  rw [R.visitCoord_apply, R.referenceRootScalar_visitAtom, ite_eq_left rfl]
  exact rowCoord_atom hpR (R.visitSize_pos j) (primalScale p.toReal 2 : ℂ)
    (dualScale p.toReal 2 : ℂ) hβρ l a _ (fun _ hn => R.referenceRowScalar_visitAtom_early hpf j l a hn)
    (R.referenceRowScalar_visitAtom_self hpf j l a)
    (fun _ hn => R.referenceRowScalar_visitAtom_late hpf j l a hn) n i

private theorem visitCellIndex_ne_zero (j n : ℕ) (i : Fin (R.visitSize j n)) :
    R.visitCellIndex j n i ≠ 0 := by
  unfold visitCellIndex
  have h := R.cells_length_ge (R.visitStage j n)
  omega

private theorem markedCoord_zero_visitRow (j n : ℕ) (i : Fin (R.visitSize j n)) :
    R.rootCells.markedCoord 0 (R.visitRow j n i) = 0 := by
  rw [R.visitRow_eq_cellVec, R.markedCoord_markedVec _ _ (R.marked_visitCellIndex j n i),
    ite_eq_right (Ne.symm (R.visitCellIndex_ne_zero j n i))]

private theorem markedCoord_zero_visitAverage (j n : ℕ) :
    R.rootCells.markedCoord 0 (R.visitAverage j n) = 0 := by
  simp [R.visitAverage_eq_sum, R.markedCoord_zero_visitRow]

private theorem markedCoord_zero_rootVec (hpf : p ≠ ∞) (j : ℕ) :
    R.rootCells.markedCoord 0 (R.rootVec j) = 0 := by
  have h := (R.rootCells.projection_spec hpf).2.2.1 0 (R.rootCells.rootVec j)
  rw [R.rootCells.projection_rootVec hpf, map_zero] at h
  exact h.symm

theorem markedCoord_zero_visitAtom (hpf : p ≠ ∞) (j n : ℕ) (i : Fin (R.visitSize j n)) :
    R.rootCells.markedCoord 0 (R.visitAtom j n i) = 0 := by
  simp [visitAtom, R.visitTarget_eq_complex_sum, R.markedCoord_zero_rootVec hpf,
    R.markedCoord_zero_visitRow, R.markedCoord_zero_visitAverage]

private theorem marked_cell_zero : R.rootCells.marked 0 = true := R.cell_zero_singleton.1

theorem visitCoord_singleton (hpf : p ≠ ∞) (j n : ℕ) (i : Fin (R.visitSize j n)) :
    R.visitCoord hpf j n i (R.rootCells.cellVec 0 0) = 0 := by
  refine R.visitCoord_zero_of_data_zero hpf _ _ _ _ (R.referenceRootScalar_markedVec hpf j _ R.marked_cell_zero) ?_
  intro l k
  rw [referenceRowScalar, R.markedCoord_markedVec _ _ R.marked_cell_zero,
    ite_eq_right (R.visitCellIndex_ne_zero j l k)]

@[simp] theorem visitStage_stageVisit (t : ℕ) :
    R.visitStage (R.schedule.stageVisit t).1 (R.schedule.stageVisit t).2 = t := by
  rw [visitStage, Prod.eta, Equiv.symm_apply_apply]

theorem visitSize_stageVisit (t : ℕ) :
    R.visitSize (R.schedule.stageVisit t).1 (R.schedule.stageVisit t).2 = R.blockSize (t + 1) := by
  change (R.step (R.visitStage (R.schedule.stageVisit t).1 (R.schedule.stageVisit t).2)).packet.size =
    (R.step t).packet.size
  rw [R.visitStage_stageVisit]

/-- The functionals in chronological blocks, with the singleton as block zero. -/
def unscaledCoordOnBlock (hpf : p ≠ ∞) : (t : ℕ) → Fin (R.blockSize t) → LebesgueLp ℂ p →L[ℂ] ℂ
  | 0, _ => R.rootCells.markedCoord 0
  | t + 1, i => R.visitCoord hpf (R.schedule.stageVisit t).1 (R.schedule.stageVisit t).2
      (Fin.cast (R.visitSize_stageVisit t).symm i)

private theorem visitCoord_cast_pair (hpf : p ≠ ∞) (j n : ℕ) (q : ℕ × ℕ)
    (hq : q = (j, n)) (i : Fin (R.visitSize j n)) :
    R.visitCoord hpf q.1 q.2
      (Fin.cast (congrArg (fun v : ℕ × ℕ => R.visitSize v.1 v.2) hq).symm i) =
        R.visitCoord hpf j n i := by
  subst q
  rfl

theorem unscaledCoordOnBlock_visit (hpf : p ≠ ∞) (j n : ℕ) (i : Fin (R.visitSize j n)) :
    R.unscaledCoordOnBlock hpf (R.visitStage j n + 1) i = R.visitCoord hpf j n i := by
  unfold unscaledCoordOnBlock
  exact R.visitCoord_cast_pair hpf j n _ (R.stageVisit_visitStage j n) i

theorem unscaledOnBlock_zero_cellVec (i : Fin (R.blockSize 0)) :
    R.unscaledOnBlock 0 i = R.rootCells.cellVec 0 0 := by
  simpa only [unscaledOnBlock, blockResidual, smul_zero, add_zero, privateCell] using
    R.privateOnBlock_eq_cellVec 0 i

private theorem exists_visitStage_eq (t : ℕ) : ∃ j n, R.visitStage j n = t :=
  ⟨_, _, R.visitStage_stageVisit t⟩

private theorem visitStage_eq_imp {j n k l : ℕ}
    (h : R.visitStage j n + 1 = R.visitStage k l + 1) : (j, n) = (k, l) :=
  R.schedule.stageVisit.symm.injective (Nat.add_right_cancel h)

theorem unscaledCoordOnBlock_unscaledOnBlock (hpf : p ≠ ∞) (hpR : 0 < p.toReal)
    (t s : ℕ) (i : Fin (R.blockSize t)) (a : Fin (R.blockSize s)) :
    R.unscaledCoordOnBlock hpf t i (R.unscaledOnBlock s a) =
      if (⟨t, i⟩ : Σ b, Fin (R.blockSize b)) = ⟨s, a⟩ then 1 else 0 := by
  classical
  cases t with
  | zero =>
    cases s with
    | zero =>
      have hia : i = a := by apply Fin.ext; have hi := i.isLt; have ha := a.isLt; simp at hi ha; omega
      subst a
      rw [ite_eq_left rfl, R.unscaledOnBlock_zero_cellVec]
      change R.rootCells.markedCoord 0 (R.rootCells.cellVec 0 0) = 1
      rw [R.markedCoord_markedVec _ _ R.marked_cell_zero, ite_eq_left rfl]
    | succ s =>
      obtain ⟨k,l,rfl⟩ := R.exists_visitStage_eq s
      have hne : (⟨0, i⟩ : Σ b, Fin (R.blockSize b)) ≠ ⟨R.visitStage k l + 1, a⟩ :=
        fun h => Nat.zero_ne_add_one _ (congrArg Sigma.fst h)
      rw [ite_eq_right hne, ← R.visitAtom_eq_unscaledOnBlock k l (show Fin (R.visitSize k l) from a)]
      exact R.markedCoord_zero_visitAtom hpf _ _ _
  | succ t =>
    obtain ⟨j,n,rfl⟩ := R.exists_visitStage_eq t
    rw [R.unscaledCoordOnBlock_visit hpf j n (show Fin (R.visitSize j n) from i)]
    cases s with
    | zero =>
      have hne : (⟨R.visitStage j n + 1, i⟩ : Σ b, Fin (R.blockSize b)) ≠ ⟨0, a⟩ :=
        fun h => Nat.zero_ne_add_one _ (congrArg Sigma.fst h).symm
      rw [ite_eq_right hne, R.unscaledOnBlock_zero_cellVec]
      exact R.visitCoord_singleton hpf _ _ _
    | succ s =>
      obtain ⟨k,l,rfl⟩ := R.exists_visitStage_eq s
      rw [← R.visitAtom_eq_unscaledOnBlock k l (show Fin (R.visitSize k l) from a)]
      by_cases hj : j = k
      · subst k
        rw [R.visitCoord_visitAtom hpf hpR]
        by_cases hn : n = l
        · subst l
          rw [dite_eq_left rfl]
          change (if i = a then (1 : ℂ) else 0) = _
          by_cases h : i = a
          · subst a
            exact (ite_eq_left rfl).trans (ite_eq_left rfl).symm
          · have hne : (⟨R.visitStage j n + 1, i⟩ : Σ b, Fin (R.blockSize b)) ≠
                ⟨R.visitStage j n + 1, a⟩ := by
              intro he
              exact h (Fin.ext (congrArg (fun b : Σ t, Fin (R.blockSize t) => b.2.val) he))
            rw [ite_eq_right h, ite_eq_right hne]
        · have hne : (⟨R.visitStage j n + 1, i⟩ : Σ b, Fin (R.blockSize b)) ≠
              ⟨R.visitStage j l + 1, a⟩ :=
            fun h => hn (congrArg Prod.snd (R.visitStage_eq_imp (congrArg Sigma.fst h)))
          rw [dite_eq_right hn, ite_eq_right hne]
      · have hne : (⟨R.visitStage j n + 1, i⟩ : Σ b, Fin (R.blockSize b)) ≠
            ⟨R.visitStage k l + 1, a⟩ :=
          fun h => hj (congrArg Prod.fst (R.visitStage_eq_imp (congrArg Sigma.fst h)))
        rw [R.visitCoord_visitAtom_other hpf hj, ite_eq_right hne]

def unscaledCoord (hpf : p ≠ ∞) (m : ℕ) : LebesgueLp ℂ p →L[ℂ] ℂ :=
  R.unscaledCoordOnBlock hpf (R.packetAddress m).1 (R.packetAddress m).2

/-- The chronological coordinate functionals are biorthogonal to the actual
unscaled reference vectors of the same run. -/
theorem unscaledCoord_unscaledVec (hpf : p ≠ ∞) (hpR : 0 < p.toReal) (m m' : ℕ) :
    R.unscaledCoord hpf m (R.unscaledVec m') = if m = m' then 1 else 0 := by
  classical
  unfold unscaledCoord unscaledVec
  rw [R.unscaledCoordOnBlock_unscaledOnBlock hpf hpR]
  change (if R.packetAddress m = R.packetAddress m' then (1 : ℂ) else 0) = _
  simp only [packetAddress, R.packetIndex.symm.injective.eq_iff]

end ShowcaseProofs.SignedRun
