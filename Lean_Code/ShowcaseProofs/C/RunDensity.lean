module

public import Lean_Code.ShowcaseProofs.C.RunBiorthogonal

@[expose] public section

/-! # Density of the actual chronological reference atoms -/

noncomputable section

open Filter MeasureTheory Finset
open scoped BigOperators ENNReal Topology

namespace ShowcaseProofs.SignedRun

open StructuredBases.PositiveTranslates.Forest

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {κ : ℝ} (R : SignedRun p κ)

private theorem exists_privateCell_of_marked_at (t c : ℕ)
    (hc : c < (R.state t).cells.length) (hm : R.rootCells.marked c = true) :
    ∃ a : Σ b, Fin (R.blockSize b), R.privateCell a.1 a.2 = c := by
  induction t with
  | zero =>
    have hc' := hc
    rw [R.cells_zero] at hc'
    by_cases hzero : c = 0
    · subst c
      exact ⟨⟨0, ⟨0, R.blockSize_pos 0⟩⟩, rfl⟩
    · have he : c = 1 := by omega
      subst c
      have ht : 0 < (R.state 0).cells.tail.length := by
        rw [List.length_tail, R.cells_zero]
        decide
      have htmem : (R.state 0).cells.tail[0]'ht ∈ (R.state 0).cells.tail :=
        List.getElem_mem ht
      have hcell : (R.state 0).cells.tail[0]'ht = R.cell 1 := by
        rw [List.getElem_tail]
        exact (R.cell_eq_at hc).symm
      rw [hcell] at htmem
      have hfalse := R.gap_zero _ htmem
      change (R.cell 1).coordinate = true at hm
      rw [hfalse] at hm
      contradiction
  | succ t ih =>
    by_cases hold : c < (R.state t).cells.length
    · exact ih hold
    · have hc' := hc
      rw [R.cells_length_succ] at hc'
      have hle : (R.state t).cells.length ≤ c := Nat.le_of_not_gt hold
      by_cases hrow : c < (R.state t).cells.length + (R.step t).packet.size
      · let i : Fin (R.blockSize (t + 1)) := ⟨c - (R.state t).cells.length, by
          rw [R.blockSize_succ]
          omega⟩
        exact ⟨⟨t + 1, i⟩, Nat.add_sub_of_le hle⟩
      · have hgap : c = (R.state t).cells.length + (R.step t).packet.size := by omega
        change (R.cell c).coordinate = true at hm
        rw [hgap, R.cell_at_gap_birth, (R.step t).gap_unmarked] at hm
        contradiction

/-- Every marked cell is the singleton cell or a row slot born in this run. -/
theorem exists_privateCell_of_marked (c : ℕ) (hm : R.rootCells.marked c = true) :
    ∃ a : Σ b, Fin (R.blockSize b), R.privateCell a.1 a.2 = c :=
  R.exists_privateCell_of_marked_at c c
    (Nat.lt_of_lt_of_le (by omega) (R.cells_length_ge c)) hm

private def unscaledSpan : Submodule ℂ (LebesgueLp ℂ p) :=
  Submodule.span ℂ (Set.range R.unscaledVec)

private theorem unscaledOnBlock_mem_span (t : ℕ) (i : Fin (R.blockSize t)) :
    R.unscaledOnBlock t i ∈ R.unscaledSpan := by
  apply Submodule.subset_span
  refine ⟨R.packetIndex ⟨t, i⟩, ?_⟩
  unfold unscaledVec
  have haddr : R.packetAddress (R.packetIndex ⟨t, i⟩) = ⟨t, i⟩ :=
    R.packetIndex.symm_apply_apply _
  rw [haddr]

private theorem root_and_visitRows_mem_closure (hpR : 2 ≤ p.toReal) (j : ℕ) :
    R.rootVec j ∈ R.unscaledSpan.topologicalClosure ∧
      ∀ n i, R.visitRow j n i ∈ R.unscaledSpan.topologicalClosure := by
  have hpos : 0 < p.toReal := by linarith
  have hfactors := signedRecursion_factors hpR
  let β := primalScale p.toReal 2
  let ρ : ℂ := dualScale p.toReal 2
  have hAvg :
      (fun l => rowSynthesis (R.visitRow j) l (blockUnit p.toReal (R.visitSize j l))) =
        R.visitAverage j := by
    funext l
    rw [rowSynthesis, Fintype.linearCombination_apply, R.visitAverage_eq_sum]
  have hnorm (n : ℕ) :
      ‖residual β (R.rootVec j)
        (fun l => rowSynthesis (R.visitRow j) l (blockUnit p.toReal (R.visitSize j l))) n‖ ≤ 1 := by
    rw [hAvg, ← R.visitTarget_eq_residual]
    exact (R.visitTarget_valid j n).2.1.le
  have hspan : Submodule.span ℂ (Set.range (fun z : Σ n, Fin (R.visitSize j n) =>
      signedRowAtom (R.visitRow j) (R.rootVec j) β p.toReal z.1 z.2)) ≤ R.unscaledSpan := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨n, i⟩, rfl⟩
    change signedRowAtom (R.visitRow j) (R.rootVec j) β p.toReal n i ∈ R.unscaledSpan
    unfold signedRowAtom
    rw [hAvg, ← R.visitTarget_eq_residual]
    change R.visitAtom j n i ∈ R.unscaledSpan
    rw [R.visitAtom_eq_unscaledOnBlock]
    exact R.unscaledOnBlock_mem_span _ _
  have hsub := Submodule.topologicalClosure_mono hspan
  obtain ⟨hf, he⟩ := signedRowAtom_closedSpan (R.visitRow j) (R.rootVec j) β
    hpos (R.visitSize_pos j) ρ hfactors.2.1 hfactors.1 hnorm
  exact ⟨hsub hf, fun n i => hsub (he n i)⟩

private theorem privateOnBlock_mem_closure (hpR : 2 ≤ p.toReal) (t : ℕ)
    (i : Fin (R.blockSize t)) : R.privateOnBlock t i ∈ R.unscaledSpan.topologicalClosure := by
  cases t with
  | zero =>
      have he : R.privateOnBlock 0 i = R.unscaledOnBlock 0 i := by
        simp only [unscaledOnBlock, blockResidual, smul_zero, add_zero]
      rw [he]
      exact Submodule.le_topologicalClosure _ (R.unscaledOnBlock_mem_span 0 i)
  | succ t =>
      have ht : ∃ j n, R.visitStage j n = t := ⟨_, _, R.visitStage_stageVisit t⟩
      obtain ⟨j, n, rfl⟩ := ht
      exact (R.root_and_visitRows_mem_closure hpR j).2 n i

/-- The unscaled signed atoms of the one chronological run have dense linear span. -/
theorem dense_unscaledVec (hpR : 2 ≤ p.toReal) (hpf : p ≠ ∞) :
    Dense (Submodule.span ℂ (Set.range R.unscaledVec) : Set (LebesgueLp ℂ p)) := by
  rw [dense_iff_closure_eq]
  apply Set.eq_univ_of_forall
  intro F
  change F ∈ closure (R.unscaledSpan : Set (LebesgueLp ℂ p))
  rw [← Submodule.topologicalClosure_coe]
  change F ∈ R.unscaledSpan.topologicalClosure
  let P := R.rootCells.projection hpf
  have hP (c : ℕ) :
      R.rootCells.markedCoord c F • R.rootCells.cellVec c 0 ∈ R.unscaledSpan.topologicalClosure := by
    by_cases hc : R.rootCells.marked c = true
    · obtain ⟨a, ha⟩ := R.exists_privateCell_of_marked c hc
      apply R.unscaledSpan.topologicalClosure.smul_mem
      rw [← ha, ← R.privateOnBlock_eq_cellVec]
      exact R.privateOnBlock_mem_closure hpR _ _
    · rw [RootCellSystem.markedCoord, ite_eq_right hc, zero_apply, zero_smul]
      exact R.unscaledSpan.topologicalClosure.zero_mem
  have hY : P F ∈ R.unscaledSpan.topologicalClosure := by
    have ht := (R.rootCells.projection_spec hpf).2.1 F
    rw [HasSum, SummationFilter.unconditional_filter] at ht
    exact R.unscaledSpan.isClosed_topologicalClosure.mem_of_tendsto ht
      (Eventually.of_forall fun s => R.unscaledSpan.topologicalClosure.sum_mem (fun c _ => hP c))
  have hx : P (F - P F) = 0 := by
    rw [map_sub, show P (P F) = P F from (R.rootCells.projection_spec hpf).2.2.2 F, sub_self]
  have hX := R.rootCells.mem_rootSpan_of_projection_zero hpf (F - P F) hx
  have hsub : Submodule.span ℂ (Set.range R.rootCells.rootVec) ≤ R.unscaledSpan.topologicalClosure := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    rw [R.rootCells_rootVec]
    exact (R.root_and_visitRows_mem_closure hpR j).1
  have hx' := Submodule.topologicalClosure_minimal _ hsub
    R.unscaledSpan.isClosed_topologicalClosure hX
  have hsum := R.unscaledSpan.topologicalClosure.add_mem hx' hY
  rwa [sub_add_cancel] at hsum

end ShowcaseProofs.SignedRun
