module

public import Lean_Code.ShowcaseProofs.C.RunEstimates
public import Lean_Code.ShowcaseProofs.C.RunCutoff
public import Lean_Code.ShowcaseProofs.C.RunBiorthogonal

@[expose] public section

/-! Global estimates on the chronological signed reference vectors. -/

noncomputable section

open Filter Finset MeasureTheory Set
open scoped ENNReal Topology
open SchauderTranslates.LpConstruction
open StructuredBases.PositiveTranslates.Forest
open StructuredBases

namespace ShowcaseProofs.SignedRun

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {κ : ℝ} (R : SignedRun p κ)

local notation "LpC" => LebesgueLp ℂ p
local notation "r" => p.toReal
local notation "β" => primalScale p.toReal 2
local notation "ρ" => (dualScale p.toReal 2 : ℂ)

private theorem norm_projection_complement (hpf : p ≠ ∞) (F : LpC) :
    ‖R.rootCells.projection hpf F‖ ≤ ‖F‖ ∧
    ‖F - R.rootCells.projection hpf F‖ ≤ 2 * ‖F‖ := by
  have h := (R.rootCells.projection hpf).le_opNorm F
  have hY : ‖R.rootCells.projection hpf F‖ ≤ ‖F‖ :=
    h.trans (by
      simpa only [one_mul] using
        (mul_le_mul_of_nonneg_right (R.rootCells.projection_spec hpf).1 (norm_nonneg F)))
  exact ⟨hY, by linarith [norm_sub_le F (R.rootCells.projection hpf F)]⟩

private theorem rootInput_prefix_le (hp0 : p ≠ 0) (hpf : p ≠ ∞) (F : LpC) (n : ℕ) :
    ‖∑ j ∈ range n, R.referenceRootScalar hpf j F • R.rootVec j‖ ≤
      ‖F - R.rootCells.projection hpf F‖ := by
  have hzero : R.rootCells.projection hpf (F - R.rootCells.projection hpf F) = 0 :=
    by rw [map_sub, (R.rootCells.projection_spec hpf).2.2.2 F, sub_self]
  simp_rw [R.referenceRootScalar_apply, ← R.rootCells_rootVec]
  exact R.rootCells.norm_rootPrefix_le hp0 hpf n _ hzero

private theorem rootInput_power_le (hp0 : p ≠ 0) (hpf : p ≠ ∞) (F : LpC) (n : ℕ) :
    ∑ j ∈ range n, ‖R.referenceRootScalar hpf j F‖ ^ r ≤
      ‖F - R.rootCells.projection hpf F‖ ^ r := by
  apply (R.rootCells.rootVec_lower hp0 hpf _ _).trans
  simp_rw [R.rootCells_rootVec]
  exact Real.rpow_le_rpow (norm_nonneg _) (R.rootInput_prefix_le hp0 hpf F n)
    ENNReal.toReal_nonneg

private theorem packetAddress_index (a : Σ t, Fin (R.blockSize t)) :
    R.packetAddress (R.packetIndex a) = a := R.packetIndex.symm_apply_apply a

theorem unscaledVec_at_index (t : ℕ) (i : Fin (R.blockSize t)) :
    R.unscaledVec (R.packetIndex ⟨t,i⟩) = R.unscaledOnBlock t i := by
  rw [unscaledVec, R.packetAddress_index]

theorem unscaledCoord_at_index (hpf : p ≠ ∞) (t : ℕ) (i : Fin (R.blockSize t)) :
    R.unscaledCoord hpf (R.packetIndex ⟨t,i⟩) = R.unscaledCoordOnBlock hpf t i := by
  rw [unscaledCoord, R.packetAddress_index]

private theorem visitAtom_eq_signedRowAtom (j n : ℕ) (i : Fin (R.visitSize j n)) :
    R.visitAtom j n i = signedRowAtom (R.visitRow j) (R.rootVec j) β r n i := by
  unfold visitAtom signedRowAtom
  rw [R.visitTarget_eq_residual]
  have h (funArg : ℕ) : R.visitAverage j funArg =
      rowSynthesis (R.visitRow j) funArg (blockUnit r (R.visitSize j funArg)) := by
    rw [rowSynthesis, Fintype.linearCombination_apply, R.visitAverage_eq_sum]
  rw [show R.visitAverage j = _ from funext h]

private theorem visitCoord_eq_rowCoord (hpf : p ≠ ∞) (F : LpC) (j n : ℕ)
    (i : Fin (R.visitSize j n)) :
    R.visitCoord hpf j n i F =
      rowCoord r ρ (R.referenceRootScalar hpf j F) (R.visitInput F j) n i :=
  R.visitCoord_apply hpf j n i F

private theorem unscaledVec_zero : R.unscaledVec 0 = R.rootCells.cellVec 0 0 := by
  let i : Fin (R.blockSize 0) := ⟨0, R.blockSize_pos 0⟩
  rw [← R.packetIndex_zero i, R.unscaledVec_at_index]
  exact R.unscaledOnBlock_zero_cellVec i

private theorem unscaledCoord_zero (hpf : p ≠ ∞) :
    R.unscaledCoord hpf 0 = R.rootCells.markedCoord 0 := by
  let i : Fin (R.blockSize 0) := ⟨0, R.blockSize_pos 0⟩
  rw [← R.packetIndex_zero i, R.unscaledCoord_at_index]
  rfl

private theorem reindex_visit_sum {M : Type*} [AddCommMonoid M]
    (g : (j n : ℕ) → Fin (R.visitSize j n) → M)
    (f : (t : ℕ) → Fin (R.blockSize (t + 1)) → M)
    (hf : ∀ j n i, f (R.visitStage j n) i = g j n i) (t k : ℕ) :
    (∑ i : Fin (R.blockSize (t + 1)), if i.val < k then f t i else 0) =
      ∑ i : Fin (R.visitSize (R.schedule.stageVisit t).1 (R.schedule.stageVisit t).2),
        if i.val < k then g (R.schedule.stageVisit t).1 (R.schedule.stageVisit t).2 i else 0 := by
  obtain ⟨⟨j,n⟩, rfl⟩ := R.schedule.stageVisit.symm.surjective t
  change _ = ∑ i : Fin (R.visitSize (R.schedule.stageVisit (R.visitStage j n)).1
    (R.schedule.stageVisit (R.visitStage j n)).2), if i.val < k then g _ _ i else 0
  rw [R.stageVisit_visitStage]
  exact sum_congr rfl (fun i _ => by
    change (if i.val < k then f (R.visitStage j n) i else 0) =
      (if i.val < k then g j n i else 0)
    split_ifs
    · exact hf j n i
    · rfl)

/-- A finite coefficient set of the unscaled reference is controlled by its ambient norm. -/
theorem unscaledCoord_power_le (hp0 : p ≠ 0) (hpf : p ≠ ∞) (hr : 2 ≤ r)
    (F : LpC) (s : Finset ℕ) :
    ∑ m ∈ s, ‖R.unscaledCoord hpf m F‖ ^ r ≤ (12 * ‖F‖) ^ r := by
  classical
  let X := F - R.rootCells.projection hpf F
  let Y := R.rootCells.projection hpf F
  let ξ (j : ℕ) := R.referenceRootScalar hpf j F
  let w (j : ℕ) := R.visitInputNorm F j
  let g (j n : ℕ) := ∑ i, ‖R.visitCoord hpf j n i F‖ ^ r
  let f (m : ℕ) := ‖R.unscaledCoord hpf m F‖ ^ r
  have hr0 : 0 < r := by linarith
  have hr1 : 1 ≤ r := by linarith
  obtain ⟨_, hρ, _, hρr, hroot, hgeom⟩ := signedRecursion_factors hr
  have hg (j n : ℕ) : ∑ l ∈ range n, g j l ≤ 4 ^ r * (‖ξ j‖ ^ r + w j ^ r) := by
    have hb : (∑ l ∈ range n, g j l) ^ (1 / r) ≤ ‖ξ j‖ + 3 * w j := by
      simp only [g, R.visitCoord_eq_rowCoord]
      exact row_coeff_bound hr1 (R.visitSize_pos j) ρ (ξ j) hρ
        (hρr.trans_lt (by norm_num)) hroot hgeom (R.visitInput F j) (R.visitInputNorm_nonneg F j)
        (R.visitInput_prefix_bound hp0 hpf F j) n
    let T := ‖ξ j‖ ^ r + w j ^ r
    have hT : 0 ≤ T := add_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_nonneg (R.visitInputNorm_nonneg F j) _)
    have hx : ‖ξ j‖ ≤ T ^ (1 / r) := by
      apply (Real.rpow_le_rpow_iff (norm_nonneg _) (Real.rpow_nonneg hT _) hr0).mp
      rw [← Real.rpow_mul hT, one_div_mul_cancel hr0.ne', Real.rpow_one]
      exact le_add_of_nonneg_right (Real.rpow_nonneg (R.visitInputNorm_nonneg F j) _)
    have hw : w j ≤ T ^ (1 / r) := by
      apply (Real.rpow_le_rpow_iff (R.visitInputNorm_nonneg F j) (Real.rpow_nonneg hT _) hr0).mp
      rw [← Real.rpow_mul hT, one_div_mul_cancel hr0.ne', Real.rpow_one]
      exact le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _)
    have he : (∑ l ∈ range n, g j l) ^ (1 / r) ≤ 4 * T ^ (1 / r) := hb.trans (by linarith)
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg
      (sum_nonneg (fun l _ => sum_nonneg (fun i _ => Real.rpow_nonneg (norm_nonneg _) _))) _) he hr0.le
    rwa [← Real.rpow_mul (sum_nonneg (fun l _ => sum_nonneg
      (fun i _ => Real.rpow_nonneg (norm_nonneg (R.visitCoord hpf j l i F)) _))),
      one_div_mul_cancel hr0.ne', Real.rpow_one, Real.mul_rpow (by norm_num) (Real.rpow_nonneg hT _),
      ← Real.rpow_mul hT, one_div_mul_cancel hr0.ne', Real.rpow_one] at hpow
  let t := s.sup id
  let b := (blockIndexEquiv R.schedule.roundSize_pos).symm t
  have ht : blockIndexEquiv R.schedule.roundSize_pos ⟨b.1, b.2⟩ = t :=
    (blockIndexEquiv R.schedule.roundSize_pos).apply_symm_apply _
  have hsub : s ⊆ range (blockOffset R.blockSize (t + 1)) := by
    intro i hi
    have hle : i ≤ t := le_sup (f := id) hi
    exact Finset.mem_range.mpr (hle.trans_lt (Nat.lt_of_succ_le
      ((blockOffset_strictMono R.blockSize_pos).id_le (t + 1))))
  have hst (t : ℕ) :
      (∑ i : Fin (R.blockSize (t + 1)), f (R.packetIndex ⟨t+1, i⟩)) =
        g (R.schedule.stageVisit t).1 (R.schedule.stageVisit t).2 := by
    have h := R.reindex_visit_sum
      (fun j n i => ‖R.visitCoord hpf j n i F‖ ^ r)
      (fun t i => f (R.packetIndex ⟨t+1,i⟩))
      (fun j n i => by
        change ‖R.unscaledCoord hpf (R.packetIndex ⟨R.visitStage j n + 1, i⟩) F‖ ^ r = _
        rw [R.unscaledCoord_at_index]
        exact congrArg (fun z : LpC →L[ℂ] ℂ => ‖z F‖ ^ r)
          (R.unscaledCoordOnBlock_visit hpf j n i))
      t (R.blockSize (t+1))
    simp only [Fin.isLt, ite_eq_left] at h
    simp only [show ∀ i : Fin (R.visitSize (R.schedule.stageVisit t).1
      (R.schedule.stageVisit t).2), i.val < R.blockSize (t + 1) from
      fun i => (R.visitSize_stageVisit t) ▸ i.isLt, ite_eq_left] at h
    exact h
  change ∑ m ∈ s, f m ≤ _
  apply (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => Real.rpow_nonneg (norm_nonneg _) _)).trans
  rw [R.sum_before_packet f t]
  simp_rw [hst]
  rw [← ht, R.schedule.sum_before_round_cut g, show f 0 = ‖R.rootCells.markedCoord 0 F‖ ^ r by
    change ‖R.unscaledCoord hpf 0 F‖ ^ r = _
    rw [R.unscaledCoord_zero]]
  let S := range (b.1 + 1)
  have hs := sum_le_sum (s := S) (fun j _ => hg j (R.schedule.visitsBefore b.1 b.2 j))
  have hX := R.rootInput_power_le hp0 hpf F (b.1 + 1)
  have hY := R.visitInputNorm_aggregate hp0 hpf F S
  have hfour : (1 : ℝ) ≤ 4 ^ r := Real.one_le_rpow (by norm_num) hr0.le
  calc
    _ ≤ 4 ^ r * (∑ j ∈ S, ‖ξ j‖ ^ r + (‖R.rootCells.markedCoord 0 F‖ ^ r +
        ∑ j ∈ S, w j ^ r)) := by
      have hsingle : ‖R.rootCells.markedCoord 0 F‖ ^ r ≤
          4 ^ r * ‖R.rootCells.markedCoord 0 F‖ ^ r :=
        le_mul_of_one_le_left (Real.rpow_nonneg (norm_nonneg _) _) hfour
      calc
        _ ≤ 4 ^ r * ‖R.rootCells.markedCoord 0 F‖ ^ r +
            ∑ j ∈ S, 4 ^ r * (‖ξ j‖ ^ r + w j ^ r) := add_le_add hsingle hs
        _ = _ := by rw [← mul_sum, sum_add_distrib]; ring
    _ ≤ 4 ^ r * (‖X‖ ^ r + ‖Y‖ ^ r) := mul_le_mul_of_nonneg_left
      (add_le_add hX hY) (by positivity)
    _ ≤ 4 ^ r * (‖X‖ + ‖Y‖) ^ r := mul_le_mul_of_nonneg_left
      (Real.add_rpow_le_rpow_add (norm_nonneg _) (norm_nonneg _) hr1) (by positivity)
    _ ≤ (12 * ‖F‖) ^ r := by
      rw [← Real.mul_rpow (by norm_num) (by positivity)]
      apply Real.rpow_le_rpow (by positivity) _ hr0.le
      obtain ⟨hY, hX⟩ := R.norm_projection_complement hpf F
      change ‖Y‖ ≤ ‖F‖ at hY
      change ‖X‖ ≤ 2 * ‖F‖ at hX
      linarith

private theorem packetSum_as_visit (hpf : p ≠ ∞) (F : LpC) (t k : ℕ) :
    (∑ i : Fin (R.blockSize (t + 1)), if i.val < k then
      R.unscaledCoord hpf (R.packetIndex ⟨t+1,i⟩) F • R.unscaledVec (R.packetIndex ⟨t+1,i⟩)
      else 0) =
      ∑ i : Fin (R.visitSize (R.schedule.stageVisit t).1 (R.schedule.stageVisit t).2),
        trunc k (rowCoord r ρ (R.referenceRootScalar hpf (R.schedule.stageVisit t).1 F)
          (R.visitInput F (R.schedule.stageVisit t).1) (R.schedule.stageVisit t).2) i •
          signedRowAtom (R.visitRow (R.schedule.stageVisit t).1)
            (R.rootVec (R.schedule.stageVisit t).1) β r (R.schedule.stageVisit t).2 i := by
  rw [R.reindex_visit_sum
    (fun j n i => rowCoord r ρ (R.referenceRootScalar hpf j F) (R.visitInput F j) n i •
      signedRowAtom (R.visitRow j) (R.rootVec j) β r n i)
    (fun s i => R.unscaledCoord hpf (R.packetIndex ⟨s+1,i⟩) F • R.unscaledVec (R.packetIndex ⟨s+1,i⟩))
    (fun j n i => by
      rw [R.unscaledCoord_at_index, R.unscaledVec_at_index]
      have hc : R.unscaledCoordOnBlock hpf (R.visitStage j n + 1) i F =
          rowCoord r ρ (R.referenceRootScalar hpf j F) (R.visitInput F j) n i :=
        (congrArg (fun z : LpC →L[ℂ] ℂ => z F) (R.unscaledCoordOnBlock_visit hpf j n i)).trans
          (R.visitCoord_eq_rowCoord hpf F j n i)
      have hv : R.unscaledOnBlock (R.visitStage j n + 1) i =
          signedRowAtom (R.visitRow j) (R.rootVec j) β r n i :=
        (R.visitAtom_eq_unscaledOnBlock j n i).symm.trans (R.visitAtom_eq_signedRowAtom j n i)
      exact congrArg₂ (fun (x : ℂ) (v : LpC) => x • v) hc hv) t k]
  exact sum_congr rfl (fun i _ => by rw [trunc_apply]; split_ifs <;> simp)

private theorem norm_visitParts_power (hp0 : p ≠ 0) (hpf : p ≠ ∞) (s : Finset ℕ)
    (v : ℕ → LpC) (hv : ∀ j, SupportedOn (v j) (R.visitRegion j)) :
    ‖∑ j ∈ s, v j‖ ^ r = ∑ j ∈ s, ‖v j‖ ^ r :=
  norm_finset_sum_rpow s _ hp0 hpf (fun j _ l _ hjl =>
    (hv j).ae_disjoint (hv l) (R.visitRegion_disjoint hjl))

private theorem norm_add_four_le (a b c d : LpC) :
    ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ :=
  (norm_add_le (a + b + c) d).trans (add_le_add
    ((norm_add_le (a + b) c).trans (add_le_add (norm_add_le a b) le_rfl)) le_rfl)

set_option maxHeartbeats 600000 in
/-- Chronological partial sums of the same biorthogonal functionals have a uniform bound. -/
theorem norm_unscaled_prefix_le (hp0 : p ≠ 0) (hpf : p ≠ ∞) (hr : 2 ≤ r)
    (F : LpC) (m : ℕ) :
    ‖∑ l ∈ range m, R.unscaledCoord hpf l F • R.unscaledVec l‖ ≤ 16 * ‖F‖ := by
  classical
  let X := F - R.rootCells.projection hpf F
  let Y := R.rootCells.projection hpf F
  let ξ (j : ℕ) := R.referenceRootScalar hpf j F
  let y := R.visitInput F
  let w (j : ℕ) := R.visitInputNorm F j
  let σ := R.rootCells.markedCoord 0 F
  let f (l : ℕ) := R.unscaledCoord hpf l F • R.unscaledVec l
  let a := R.packetAddress m
  have hm : R.packetIndex a = m := R.packetIndex.apply_symm_apply m
  rw [← hm]
  rcases a with ⟨t,i⟩
  cases t with
  | zero => simp only [R.packetIndex_zero, sum_range_zero, norm_zero]; positivity
  | succ t =>
    let b := (blockIndexEquiv R.schedule.roundSize_pos).symm t
    let J := b.1
    let I := b.2
    let S := range (J + 1)
    let j₀ := (R.schedule.roundVisit J I).1
    let n (j : ℕ) := R.schedule.visitsBefore J I j
    let k (j : ℕ) := if j = j₀ then i.val else 0
    let u := truncFrac r (R.visitSize j₀ (n j₀)) i.val
    let B (j : ℕ) := R.schedule.prefixWeight J I j u
    let A (j : ℕ) := rowCutRoot (N := R.visitSize j) β r ρ 0 (y j) (n j) (k j)
    let E (j : ℕ) := rowCutPart (R.visitRow j) (R.rootVec j) β r ρ (ξ j) 0 (n j) (k j)
    let D (j : ℕ) := rowCutPart (R.visitRow j) (R.rootVec j) β r ρ 0 (y j) (n j) (k j)
    let P₀ := σ • R.rootCells.cellVec 0 0
    let full (j l : ℕ) := ∑ z, rowCoord r ρ (ξ j) (y j) l z •
      signedRowAtom (R.visitRow j) (R.rootVec j) β r l z
    let part (j l d : ℕ) := ∑ z, trunc d (rowCoord r ρ (ξ j) (y j) l) z •
      signedRowAtom (R.visitRow j) (R.rootVec j) β r l z
    have ht : blockIndexEquiv R.schedule.roundSize_pos ⟨J, I⟩ = t :=
      (blockIndexEquiv R.schedule.roundSize_pos).apply_symm_apply _
    have hstage : R.schedule.stageVisit t = R.schedule.roundVisit J I := by
      rw [← ht, R.schedule.stageVisit_at_round]
    have hcount : n j₀ = (R.schedule.stageVisit t).2 := by
      have h := R.schedule.visitsBeforeStage_active t
      change R.schedule.visitsBefore J I (R.schedule.stageVisit t).1 = _ at h
      rw [← show (R.schedule.stageVisit t).1 = j₀ from congrArg Prod.fst hstage]
      exact h
    have hj₀ : j₀ ∈ S := Finset.mem_range.mpr (Nat.lt_succ_of_le
      (R.schedule.isVisit_root_le (R.schedule.isVisit_roundVisit J I)))
    have hr0 : 0 < r := by linarith
    have hβ0 : 0 ≤ β := (primalScale_pos r (by decide)).le
    have hβ1 : β ≤ 1 := by
      unfold primalScale
      calc
        (2 : ℝ) ^ (-1 / r) ≤ (2 : ℝ) ^ (0 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (div_nonpos_of_nonpos_of_nonneg (by norm_num) hr0.le)
        _ = 1 := Real.rpow_zero _
    obtain ⟨hβρ, hρ, hρq, _, _, _⟩ := signedRecursion_factors hr
    have hrcq : p.toReal.HolderConjugate (Real.conjExponent r) :=
      Real.HolderConjugate.conjExponent (show 1 < r by linarith)
    have hroot (j : ℕ) := interruptedRow_root_bounds (R.visitRow j) (R.rootVec j) β hr0
      (R.visitSize_pos j) ρ (ξ j) hρ.le hβρ (R.rowSynthesis_visit_norm hp0 hpf j)
      (R.norm_visitZeta_le hp0 hpf j) (n j) (k j)
    have hco (j : ℕ) := interruptedRow_coordinate_bounds (R.visitRow j) (R.rootVec j) β hrcq
      (R.visitSize_pos j) hβ0 ρ hρq.le (y j) (R.visitInputNorm_nonneg F j)
      (R.visitInput_prefix_bound hp0 hpf F j) (R.rowSynthesis_visit_norm hp0 hpf j)
      (R.rowSynthesis_visit_prefix_bound hp0 hpf F j) (R.norm_visitZeta_le hp0 hpf j) (n j) (k j)
    have hw (j : ℕ) :
        truncFrac r (R.visitSize j (n j)) (k j) = if j = j₀ then u else 0 := by
      by_cases h : j = j₀
      · subst j
        simp [k, u]
      · simp [k, h, truncFrac]
    have hcut (j : ℕ) : (∑ l ∈ range (n j), full j l) + part j (n j) (k j) =
        B j • (ξ j • R.rootVec j) + A j • R.rootVec j + E j + D j := by
      rw [show (∑ l ∈ range (n j), full j l) + part j (n j) (k j) =
        rowCutRoot β r ρ (ξ j) (y j) (n j) (k j) • R.rootVec j +
          rowCutPart (R.visitRow j) (R.rootVec j) β r ρ (ξ j) (y j) (n j) (k j) from
        interruptedRow_root_part (R.visitRow j) (R.rootVec j) β hr0 (R.visitSize_pos j)
          ρ (ξ j) hβρ (y j) (n j) (k j)]
      obtain ⟨h1,h2⟩ := rowCut_split (R.visitRow j) (R.rootVec j) β ρ (ξ j) (y j) (n j) (k j)
      have hB : rowCutRoot (N := R.visitSize j) β r ρ (ξ j) 0 (n j) (k j) =
          (B j : ℂ) * ξ j := by
        rw [(hroot j).1, hw]
        rfl
      have heq : ((B j : ℂ) * ξ j) • R.rootVec j = B j • (ξ j • R.rootVec j) := by
        rw [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
        rfl
      rw [h1, h2, hB, add_smul, heq]
      change B j • (ξ j • R.rootVec j) + A j • R.rootVec j + (E j + D j) = _
      abel
    have hcomp (s : ℕ) : (∑ z : Fin (R.blockSize (s+1)), f (R.packetIndex ⟨s+1,z⟩)) =
        full (R.schedule.stageVisit s).1 (R.schedule.stageVisit s).2 := by
      have h := R.packetSum_as_visit hpf F s (R.blockSize (s+1))
      simp only [Fin.isLt, ite_eq_left] at h
      simp only [trunc_apply, show
        ∀ z : Fin (R.visitSize (R.schedule.stageVisit s).1 (R.schedule.stageVisit s).2),
          z.val < R.blockSize (s+1) from fun z => (R.visitSize_stageVisit s) ▸ z.isLt, ite_eq_left] at h
      exact h
    have hpartial : (∑ z : Fin (R.blockSize (t+1)), if z.val < i.val then
        f (R.packetIndex ⟨t+1,z⟩) else 0) = part j₀ (n j₀) i.val := by
      have h := R.packetSum_as_visit hpf F t i.val
      change _ = part (R.schedule.stageVisit t).1 (R.schedule.stageVisit t).2 i.val at h
      rw [← hcount] at h
      have hj : (R.schedule.stageVisit t).1 = j₀ := congrArg Prod.fst hstage
      exact h.trans (congrArg (fun j => part j (n j₀) i.val) hj)
    have hpartSum :
        (∑ j ∈ S, part j (n j) (k j)) = part j₀ (n j₀) i.val := by
      rw [sum_eq_single_of_mem j₀ hj₀]
      · simp [k]
      · intro j _ hj
        simp [part, k, hj, trunc_apply]
    have halg : ∑ l ∈ range (R.packetIndex ⟨t+1,i⟩), f l =
        (∑ j ∈ S, B j • (ξ j • R.rootVec j)) + (∑ j ∈ S, A j • R.rootVec j) +
          (∑ j ∈ S, E j) + (P₀ + ∑ j ∈ S, D j) := by
      rw [R.sum_inside_packet f, hpartial]
      simp_rw [hcomp]
      have hfull := R.schedule.sum_before_round_cut full J I
      rw [ht] at hfull
      rw [hfull, ← hpartSum]
      change f 0 + (∑ j ∈ S, ∑ l ∈ range (n j), full j l) + (∑ j ∈ S, part j (n j) (k j)) = _
      rw [add_assoc, ← sum_add_distrib]
      simp_rw [hcut, sum_add_distrib]
      rw [show f 0 = P₀ by
        change R.unscaledCoord hpf 0 F • R.unscaledVec 0 = P₀
        rw [R.unscaledCoord_zero, R.unscaledVec_zero]]
      abel
    have hu0 := truncFrac_nonneg r (R.visitSize_pos j₀ (n j₀)) i.val
    have hu1 := truncFrac_le_one hr0 (R.visitSize_pos j₀ (n j₀)) i.val
    have hB : ‖∑ j ∈ S, B j • (ξ j • R.rootVec j)‖ ≤ ‖X‖ :=
      weighted_root_prefix_le (fun j => ξ j • R.rootVec j) B J (norm_nonneg _)
        (fun m _ => R.rootInput_prefix_le hp0 hpf F m)
        (fun j hj => R.schedule.prefixWeight_antitone J I hu0 hu1 (Nat.le_succ j) hj)
        (R.schedule.prefixWeight_bounds J I 0 hu0 hu1).2
        (R.schedule.prefixWeight_bounds J I J hu0 hu1).1
    have hY (s : Finset ℕ) : ‖σ‖ ^ r + ∑ j ∈ s, w j ^ r ≤ ‖Y‖ ^ r :=
      R.visitInputNorm_aggregate hp0 hpf F s
    have hwY (j : ℕ) : w j ≤ ‖Y‖ := by
      apply (Real.rpow_le_rpow_iff (R.visitInputNorm_nonneg F j) (norm_nonneg _) hr0).mp
      have h := hY {j}
      rw [sum_singleton] at h
      exact (le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg σ) _)).trans h
    have hA : ‖∑ j ∈ S, A j • R.rootVec j‖ ≤ 4 * ‖Y‖ := by
      apply (norm_sum_le _ _).trans
      have hn (j : ℕ) : ‖A j • R.rootVec j‖ ≤ (3 * β ^ n j) * ‖Y‖ := by
        rw [norm_smul, R.rootVec_norm, mul_one]
        exact (hco j).1.trans (mul_le_mul_of_nonneg_left (hwY j) (by positivity))
      apply (sum_le_sum (fun j _ => hn j)).trans
      rw [← sum_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      change ∑ j ∈ range (J + 1), 3 * β ^ n j ≤ 4
      rw [sum_range_succ, ← mul_sum]
      have hdecay := R.schedule.sum_olderRoot_decay hβ0 hβ1 J I
      have hnew := pow_le_one₀ hβ0 hβ1 (n := n J)
      linarith
    have hE : ‖∑ j ∈ S, E j‖ ≤ (3/2 : ℝ) * ‖X‖ := by
      apply (Real.rpow_le_rpow_iff (norm_nonneg _) (by positivity) hr0).mp
      rw [R.norm_visitParts_power hp0 hpf S E (fun j => R.rowCutPart_visit_supported ρ (ξ j) 0 _ _),
        Real.mul_rpow (by norm_num) (norm_nonneg _)]
      have hpow (j : ℕ) : ‖E j‖ ^ r ≤ (3 / 2 : ℝ) ^ r * ‖ξ j‖ ^ r := by
        rw [← Real.mul_rpow (by norm_num) (norm_nonneg _)]
        exact Real.rpow_le_rpow (norm_nonneg _) (hroot j).2 hr0.le
      apply (sum_le_sum (fun j _ => hpow j)).trans
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (R.rootInput_power_le hp0 hpf F (J+1)) (by positivity)
    have hsP₀ : SupportedOn P₀ (R.cell 0).region := by
      have h : SupportedOn (R.rootCells.cellVec 0 0) (R.cell 0).region :=
        ((R.cell 0).haar.basis 0).property
      filter_upwards [h, Lp.coeFn_smul σ (R.rootCells.cellVec 0 0)] with x hx hsm hnot
      change (σ • R.rootCells.cellVec 0 0) x = 0
      rw [hsm, Pi.smul_apply, hx hnot, smul_zero]
    have hDpart (j : ℕ) : SupportedOn (D j) (R.visitRegion j) :=
      R.rowCutPart_visit_supported ρ 0 (y j) (n j) (k j)
    have hD : ‖P₀ + ∑ j ∈ S, D j‖ ≤ 6 * ‖Y‖ := by
      apply (Real.rpow_le_rpow_iff (norm_nonneg _) (by positivity) hr0).mp
      have hdis := ae_disjoint_finset_sum S P₀ D (fun j _ =>
        hsP₀.ae_disjoint (hDpart j) (R.singleton_visitRegion_disjoint j))
      rw [norm_add_rpow_of_ae_disjoint _ _ hp0 hpf hdis, R.norm_visitParts_power hp0 hpf S D hDpart,
        Real.mul_rpow (by norm_num) (norm_nonneg _)]
      have hP : ‖P₀‖ = ‖σ‖ := by
        change ‖σ • R.rootCells.cellVec 0 0‖ = ‖σ‖
        rw [norm_smul, show ‖R.rootCells.cellVec 0 0‖ = 1 from (R.cell 0).haar.norm 0, mul_one]
      rw [hP]
      have hpow (j : ℕ) : ‖D j‖ ^ r ≤ 6 ^ r * w j ^ r := by
        rw [← Real.mul_rpow (by norm_num) (R.visitInputNorm_nonneg F j)]
        exact Real.rpow_le_rpow (norm_nonneg _) (hco j).2 hr0.le
      calc
        _ ≤ 6 ^ r * (‖σ‖ ^ r + ∑ j ∈ S, w j ^ r) := by
          rw [mul_add, mul_sum]
          exact add_le_add
            (le_mul_of_one_le_left (Real.rpow_nonneg (norm_nonneg _) _)
              (Real.one_le_rpow (by norm_num) hr0.le)) (sum_le_sum (fun j _ => hpow j))
        _ ≤ _ := mul_le_mul_of_nonneg_left (hY S) (by positivity)
    change ‖∑ l ∈ range (R.packetIndex ⟨t+1,i⟩), f l‖ ≤ _
    rw [halg]
    obtain ⟨hY', hX'⟩ := R.norm_projection_complement hpf F
    change ‖Y‖ ≤ ‖F‖ at hY'
    change ‖X‖ ≤ 2 * ‖F‖ at hX'
    calc
      _ ≤ ‖∑ j ∈ S, B j • (ξ j • R.rootVec j)‖ + ‖∑ j ∈ S, A j • R.rootVec j‖ +
          ‖∑ j ∈ S, E j‖ + ‖P₀ + ∑ j ∈ S, D j‖ :=
        norm_add_four_le (∑ j ∈ S, B j • (ξ j • R.rootVec j)) (∑ j ∈ S, A j • R.rootVec j)
          (∑ j ∈ S, E j) (P₀ + ∑ j ∈ S, D j)
      _ ≤ ‖X‖ + 4 * ‖Y‖ + (3 / 2 : ℝ) * ‖X‖ + 6 * ‖Y‖ :=
        add_le_add (add_le_add (add_le_add hB hA) hE) hD
      _ ≤ 16 * ‖F‖ := by linarith only [hX', hY', norm_nonneg F]

end ShowcaseProofs.SignedRun
