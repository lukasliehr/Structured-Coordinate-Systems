module

public import Lean_Code.ShowcaseProofs.C.CellBasis
public import Lean_Code.ShowcaseProofs.C.HistoryGeometry
public import Lean_Code.ShowcaseProofs.C.SignedStages
public import Lean_Code.PositiveTranslates.Forest.Blocks

@[expose] public section

/-! # Local cell data for one signed packet update -/

noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace ShowcaseProofs

open SchauderTranslates.LpConstruction
open StructuredBases.PositiveTranslates.Machine
open StructuredBases.PositiveTranslates.Forest (primalScale primalScale_pos card_mul_primalScale_rpow dualScale)

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The normalized average at a visit. -/
def packetVisitAverage {N : ℕ} (e : Fin N → LebesgueLp ℂ p) : LebesgueLp ℂ p :=
  primalScale p.toReal N • ∑ i, e i

/-- The residual after the visit, in terms of the target and its fresh row. -/
def packetNextResidual {N : ℕ} (h : LebesgueLp ℂ p) (e : Fin N → LebesgueLp ℂ p) :
    LebesgueLp ℂ p :=
  primalScale p.toReal 2 • (h - packetVisitAverage e)

private theorem norm_packetVisitAverage {N : ℕ} (hN : 0 < N) (hp0 : p ≠ 0) (hpfin : p ≠ ∞)
    (e : Fin N → LebesgueLp ℂ p) (henorm : ∀ i, ‖e i‖ = 1)
    (hdis : Pairwise fun i j => ∀ᵐ x ∂volume, e i x = 0 ∨ e j x = 0) :
    ‖packetVisitAverage e‖ = 1 := by
  have hpR := ENNReal.toReal_pos hp0 hpfin
  apply (Real.rpow_left_inj (norm_nonneg _) zero_le_one hpR.ne').mp
  rw [packetVisitAverage, norm_real_smul_rpow, abs_of_pos (primalScale_pos _ hN),
    norm_finset_sum_rpow Finset.univ e hp0 hpfin (fun i _ j _ hij => hdis hij)]
  simp only [henorm, Real.one_rpow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  rw [mul_comm, card_mul_primalScale_rpow hpR hN]

private theorem norm_packetNextResidual {N : ℕ} (hp0 : p ≠ 0) (hpfin : p ≠ ∞)
    (h : LebesgueLp ℂ p) (e : Fin N → LebesgueLp ℂ p)
    (hhnorm : ‖h‖ = 1) (hunorm : ‖packetVisitAverage e‖ = 1)
    (hdis : ∀ᵐ x ∂volume, h x = 0 ∨ packetVisitAverage e x = 0) :
    ‖packetNextResidual h e‖ = 1 := by
  have hpR := ENNReal.toReal_pos hp0 hpfin
  have hpow : (primalScale p.toReal 2) ^ p.toReal * 2 = 1 := by
    simpa only [Nat.cast_ofNat, mul_comm] using card_mul_primalScale_rpow hpR (n := 2) (by decide)
  have hdis' : ∀ᵐ x ∂volume, h x = 0 ∨ (-packetVisitAverage e : LebesgueLp ℂ p) x = 0 := by
    simpa only [neg_one_smul] using ae_disjoint_real_smul_right h (packetVisitAverage e) (-1) hdis
  apply (Real.rpow_left_inj (norm_nonneg _) zero_le_one hpR.ne').mp
  rw [packetNextResidual, norm_real_smul_rpow, abs_of_pos (primalScale_pos _ (by decide : 0 < 2)),
    sub_eq_add_neg, norm_add_rpow_of_ae_disjoint _ _ hp0 hpfin hdis',
    norm_neg, hhnorm, hunorm, Real.one_rpow, one_add_one_eq_two, hpow]

/-- One packet and its local bases, with all supports in the new half-open window. -/
structure PacketCellsData (p : ℝ≥0∞) [Fact (1 ≤ p)] (v h : LebesgueLp ℂ p)
    (R : ℝ) (Nold : ℕ) (old : Finset ℝ) (η minRadius : ℝ) where
  size : ℕ
  size_ge : 2 * Nold ≤ size
  shift : Fin size → ℝ
  shift_injective : Function.Injective shift
  shift_fresh : ∀ i, 0 < shift i ∧ shift i ∉ old
  scale : ℝ
  scale_lower : 1 / 2 ≤ scale
  scale_upper : scale ≤ 4
  generator : LebesgueLp ℂ p
  generator_step : IsCompactStep p generator
  edit_norm_le : ‖generator - v‖ ≤ η
  edit_outside : SupportedOn (generator - v) (Set.Icc (-R) R)ᶜ
  generator_norm_rpow : ‖generator‖ ^ p.toReal = ‖v‖ ^ p.toReal + ‖generator - v‖ ^ p.toReal
  row : Fin size → LebesgueLp ℂ p
  row_data : ∀ i, DisjointStepData p (row i)
  row_norm : ∀ i, ‖row i‖ = 1
  translate_eq : ∀ i, ShowcaseProofs.translate (shift i) generator =
    scale • (row i + dualScale p.toReal size • h)
  cell_basis : ∀ i, CellHaarData p (row_data i).supportSet
  cell_basis_first : ∀ i, ((cell_basis i).basis 0).val = row i
  carrier_disjoint : Pairwise fun i j => Disjoint (row_data i).supportSet (row_data j).supportSet
  carrier_outside : ∀ i, Disjoint (row_data i).supportSet (Set.Icc (-R) R)
  radius : ℝ
  radius_gt_old : R < radius
  radius_gt_min : minRadius < radius
  old_in_window : Set.Ico (-R) R ⊆ Set.Ico (-radius) radius
  carrier_in_window : ∀ i, (row_data i).supportSet ⊆ Set.Ico (-radius) radius
  generator_supported : SupportedOn generator (Set.Ico (-radius) radius)
  gap_basis : CellHaarData p (Set.Ico (-radius) radius \
    (Set.Ico (-R) R ∪ ⋃ i, (row_data i).supportSet))
  gap_geometry : GapList (Set.Ico (-radius) radius \
    (Set.Ico (-R) R ∪ ⋃ i, (row_data i).supportSet))
  gap_margin : Set.Ico (radius - 1) radius ⊆ Set.Ico (-radius) radius \
    (Set.Ico (-R) R ∪ ⋃ i, (row_data i).supportSet)
  average_norm : ‖packetVisitAverage row‖ = 1
  next_norm : ‖packetNextResidual h row‖ = 1
  next_step : IsCompactStep p (packetNextResidual h row)
  next_supported : SupportedOn (packetNextResidual h row) (Set.Ico (-radius) radius)

namespace PacketCellsData

variable {v h : LebesgueLp ℂ p} {R : ℝ} {Nold : ℕ} {old : Finset ℝ} {η minRadius : ℝ}

/-- The exact nonzero region of a row. -/
def carrier (D : PacketCellsData p v h R Nold old η minRadius) (i : Fin D.size) : Set ℝ :=
  (D.row_data i).supportSet

/-- The region left over after appending the coordinate cells. -/
def gap (D : PacketCellsData p v h R Nold old η minRadius) : Set ℝ :=
  Set.Ico (-D.radius) D.radius \ (Set.Ico (-R) R ∪ ⋃ i, D.carrier i)

theorem gap_disjoint_old (D : PacketCellsData p v h R Nold old η minRadius) :
    Disjoint D.gap (Set.Ico (-R) R) :=
  Set.disjoint_left.mpr fun _ hg hx => hg.2 (Or.inl hx)

theorem gap_disjoint_carrier (D : PacketCellsData p v h R Nold old η minRadius) (i : Fin D.size) :
    Disjoint D.gap (D.carrier i) :=
  Set.disjoint_left.mpr fun _ hg hx => hg.2 (Or.inr (Set.mem_iUnion.mpr ⟨i, hx⟩))

theorem window_cover (D : PacketCellsData p v h R Nold old η minRadius) :
    (Set.Ico (-R) R ∪ (⋃ i, D.carrier i)) ∪ D.gap = Set.Ico (-D.radius) D.radius := by
  rw [gap, Set.union_sdiff_self]
  exact Set.union_eq_right.mpr (Set.union_subset D.old_in_window
    (Set.iUnion_subset D.carrier_in_window))

theorem gap_volume_pos (D : PacketCellsData p v h R Nold old η minRadius) :
    0 < volume D.gap :=
  volume_pos_of_unit_margin D.gap_margin

theorem row_supported (D : PacketCellsData p v h R Nold old η minRadius) (i : Fin D.size) :
    SupportedOn (D.row i) (D.carrier i) :=
  (D.cell_basis_first i) ▸ ((D.cell_basis i).basis 0).property

theorem average_supported (D : PacketCellsData p v h R Nold old η minRadius) :
    SupportedOn (packetVisitAverage D.row) (⋃ i, D.carrier i) :=
  (SupportedOn.finset_sum Finset.univ _ fun i _ =>
    (D.row_supported i).mono (Set.subset_iUnion D.carrier i)).real_smul _

end PacketCellsData

/-- Choose the signed packet, enlarge the window, and supply local Haar bases for
each new coordinate region and the remaining gap. -/
theorem exists_packetCellsData (hp : 2 < p) (hpfin : p ≠ ∞) {R : ℝ} (hR : 0 ≤ R)
    (v h : LebesgueLp ℂ p) (hvstep : IsCompactStep p v) (hhstep : IsCompactStep p h)
    (hv₁ : 1 / 2 ≤ ‖v‖) (hv₂ : ‖v‖ ≤ 2) (hhnorm : ‖h‖ = 1)
    (hv : SupportedOn v (Set.Icc (-R) R)) (hh : SupportedOn h (Set.Icc (-R) R))
    {Nold : ℕ} (hNold : 1 ≤ Nold) (old : Finset ℝ) {η : ℝ} (hη : 0 < η) (minRadius : ℝ) :
    Nonempty (PacketCellsData p v h R Nold old η minRadius) := by
  classical
  have hpR := StructuredBases.PositiveTranslates.two_lt_toReal hp hpfin
  have hp0 : p ≠ 0 := ne_of_gt ((by norm_num : (0 : ℝ≥0∞) < 2).trans hp)
  obtain ⟨N, Λ, d, V, e, hN, hd₁, hd₂, hinj, hfresh, hVstep, hedit, hedit_out, hVnorm,
    herow, hbase, hpair, heq⟩ :=
      exists_signed_packet hp hpfin hR v h hvstep hhstep hv₁ hv₂ hhnorm hv hh hNold old hη
  have hex (i : Fin N) : Nonempty (DisjointStepData p (e i)) := (herow i).1.disjoint_data
  let D (i : Fin N) := Classical.choice (hex i)
  have hprivate (i : Fin N) : (D i).supportSet ⊆ modesRegion R Λ (privateModes i) :=
    (D i).supportSet_subset_of_isClosed (isClosed_modesRegion _ _ _) (herow i).2.2
  have hout (i : Fin N) : Disjoint (D i).supportSet (Set.Icc (-R) R) :=
    (hbase i).mono_left (hprivate i)
  have hdis : Pairwise fun i j => Disjoint (D i).supportSet (D j).supportSet :=
    fun i j hij => (hpair i j hij).mono (hprivate i) (hprivate j)
  have hcells (i : Fin N) : ∃ B : CellHaarData p (D i).supportSet, (B.basis 0).val = e i :=
    exists_cellHaarData_of_step hpR.le hpfin (D i) (herow i).2.1
  choose B hB using hcells
  obtain ⟨RV, _, hVsupp⟩ := hVstep.bounded_support
  obtain ⟨R', hR', hmin, hold, hcar, hgap, hmargin⟩ :=
    exists_enlarged_step_window D R (max minRadius RV + 1)
  have hRV : RV < R' := (lt_add_one _).trans_le ((add_le_add_left (le_max_right minRadius RV) 1).trans hmin)
  have hmin' : minRadius < R' :=
    (lt_add_one _).trans_le ((add_le_add_left (le_max_left minRadius RV) 1).trans hmin)
  let A := Set.Ico (-R') R' \ (Set.Ico (-R) R ∪ ⋃ i, (D i).supportSet)
  have hne : A.Nonempty := ⟨R' - 1, hmargin ⟨le_rfl, by linarith⟩⟩
  obtain ⟨G⟩ := exists_cellHaarData_of_gap hpR.le hpfin hgap hne
  have he_supp (i : Fin N) : SupportedOn (e i) (D i).supportSet :=
    Eq.mp (congrArg (fun f : LebesgueLp ℂ p => SupportedOn f (D i).supportSet) (hB i))
      ((B i).basis 0).property
  have hu_supp : SupportedOn (packetVisitAverage e) (⋃ i, (D i).supportSet) :=
    (SupportedOn.finset_sum Finset.univ _ fun i _ =>
      (he_supp i).mono (Set.subset_iUnion (fun i => (D i).supportSet) i)).real_smul _
  have hrow_ae : Pairwise fun i j => ∀ᵐ x ∂volume, e i x = 0 ∨ e j x = 0 :=
    fun i j hij => (he_supp i).ae_disjoint (he_supp j) (hdis hij)
  have hhu : Disjoint (Set.Icc (-R) R) (⋃ i, (D i).supportSet) :=
    Set.disjoint_iUnion_right.mpr fun i => (hout i).symm
  have hunorm := norm_packetVisitAverage (by omega : 0 < N) hp0 hpfin e (fun i => (herow i).2.1) hrow_ae
  have hnext_norm := norm_packetNextResidual hp0 hpfin h e hhnorm hunorm (hh.ae_disjoint hu_supp hhu)
  have hu_step : IsCompactStep p (packetVisitAverage e) :=
    (IsCompactStep.finset_sum Finset.univ _ fun i _ => (herow i).1).smul _
  have hnext_step : IsCompactStep p (packetNextResidual h e) :=
    ((stepSpace p).smul_mem _ ((stepSpace p).sub_mem hhstep hu_step))
  have hh' : SupportedOn h (Set.Ico (-R') R') :=
    hh.mono (fun _ hx => ⟨by linarith [hx.1], hx.2.trans_lt hR'⟩)
  have hu' : SupportedOn (packetVisitAverage e) (Set.Ico (-R') R') :=
    hu_supp.mono (Set.iUnion_subset hcar)
  have hnext_supp : SupportedOn (packetNextResidual h e) (Set.Ico (-R') R') := by
    rw [packetNextResidual, sub_eq_add_neg, ← neg_one_smul ℝ]
    exact (hh'.add (hu'.real_smul (-1))).real_smul _
  exact ⟨{
    size := N
    size_ge := hN
    shift := Λ
    shift_injective := hinj
    shift_fresh := hfresh
    scale := d
    scale_lower := hd₁
    scale_upper := hd₂
    generator := V
    generator_step := hVstep
    edit_norm_le := hedit
    edit_outside := hedit_out
    generator_norm_rpow := hVnorm
    row := e
    row_data := D
    row_norm := fun i => (herow i).2.1
    translate_eq := heq
    cell_basis := B
    cell_basis_first := hB
    carrier_disjoint := hdis
    carrier_outside := hout
    radius := R'
    radius_gt_old := hR'
    radius_gt_min := hmin'
    old_in_window := hold
    carrier_in_window := hcar
    generator_supported := hVsupp.mono (fun _ hx => ⟨by linarith [hx.1], hx.2.trans_lt hRV⟩)
    gap_basis := G
    gap_geometry := hgap
    gap_margin := hmargin
    average_norm := hunorm
    next_norm := hnext_norm
    next_step := hnext_step
    next_supported := hnext_supp }⟩

end ShowcaseProofs
