module

public import Lean_Code.ShowcaseProofs.C.PacketCells
public import Lean_Code.ShowcaseProofs.C.Schedule
public import Lean_Code.ShowcaseProofs.C.SignedStages

@[expose] public section

/-! The finite history of the signed construction. -/

noncomputable section

open Finset MeasureTheory Set
open scoped ENNReal
open SchauderTranslates.LpConstruction
open StructuredBases.PositiveTranslates.Machine

namespace ShowcaseProofs

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {β : ℝ}

/-- The local data stored when a region is born. -/
structure SignedCell (p : ℝ≥0∞) [Fact (1 ≤ p)] where
  region : Set ℝ
  meas : MeasurableSet region
  removable : Removable region
  haar : CellHaarData p region
  coordinate : Bool

namespace SignedCell

variable (C : SignedCell p)

/-- Start at local index one on a coordinate cell and zero on a gap. -/
def rootVec (k : ℕ) : LebesgueLp ℂ p :=
  (C.haar.basis (k + if C.coordinate then 1 else 0)).val

theorem rootVec_supported (k : ℕ) : SupportedOn (C.rootVec k) C.region :=
  (C.haar.basis (k + if C.coordinate then 1 else 0)).property

theorem rootVec_norm (k : ℕ) : ‖C.rootVec k‖ = 1 :=
  C.haar.norm _

theorem rootVec_step (k : ℕ) : IsCompactStep p (C.rootVec k) :=
  C.haar.step _

end SignedCell

/-- A root has been assigned once its first scheduled visit is over. -/
def Assigned (D : VisitDepths β) (t : ℕ) : Set ℕ :=
  {j | D.stageVisit.symm (j, 0) < t}

theorem assigned_mono (D : VisitDepths β) {t t' : ℕ} (h : t ≤ t') :
    Assigned D t ⊆ Assigned D t' := fun _ hj => hj.trans_le h

theorem assigned_of_prior_visit (D : VisitDepths β) {s t : ℕ} (hst : s < t) :
    (D.stageVisit s).1 ∈ Assigned D t := by
  unfold Assigned
  have h := (D.stageIndex_root_strictMono (D.stageVisit s).1).monotone
    (Nat.zero_le (D.stageVisit s).2)
  exact h.trans_lt (by simpa only [Prod.eta, Equiv.symm_apply_apply] using hst)

theorem assigned_succ_iff (D : VisitDepths β) (t j : ℕ) :
    j ∈ Assigned D (t + 1) ↔ j ∈ Assigned D t ∨ D.stageVisit t = (j, 0) := by
  change D.stageVisit.symm (j, 0) < t + 1 ↔ D.stageVisit.symm (j, 0) < t ∨ _
  have he : D.stageVisit t = (j, 0) ↔ D.stageVisit.symm (j, 0) = t :=
    ⟨fun h => D.stageVisit.symm_apply_eq.mpr h.symm, fun h => (D.stageVisit.symm_apply_eq.mp h).symm⟩
  rw [he]
  omega

/-- One committed state stores the window, all local bases, and the current residual
of every root whose first visit has occurred. -/
structure SignedHistoryState (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (D : VisitDepths β) (κ : ℝ) (t : ℕ) where
  radius : ℝ
  radius_bound : (t : ℝ) ≤ radius
  cells : List (SignedCell p)
  cells_nonempty : cells ≠ []
  singleton_cell : ∃ C, cells.head? = some C ∧ C.coordinate = true ∧
    (C.haar.basis 0).val = intervalAtom p (0, 1)
  cells_disjoint : cells.Pairwise (fun C C' => Disjoint C.region C'.region)
  cells_cover : (⋃ C ∈ cells, C.region) = Set.Ico (-radius) radius
  generator : LebesgueLp ℂ p
  generator_step : IsCompactStep p generator
  generator_supported : SupportedOn generator (Set.Icc (-radius) radius)
  generator_error : ‖generator - intervalAtom p (0, 1)‖ ≤ κ * (1 - (1 / 2 : ℝ) ^ t)
  lastSize : ℕ
  lastSize_pos : 0 < lastSize
  count : ℕ
  count_pos : 0 < count
  oldShifts : Finset ℝ
  zeroShift : 0 ∈ oldShifts
  rootCode : ℕ → ℕ
  rootCode_injective : Set.InjOn rootCode (Assigned D t)
  rootCode_available : ∀ j ∈ Assigned D t, (Nat.unpair (rootCode j)).1 < cells.length
  rootResidual : ℕ → LebesgueLp ℂ p
  rootResidual_valid : ∀ j ∈ Assigned D t,
    IsCompactStep p (rootResidual j) ∧ ‖rootResidual j‖ = 1 ∧
      SupportedOn (rootResidual j) (Set.Icc (-radius) radius)

namespace SignedHistoryState

variable {D : VisitDepths β} {κ : ℝ} {t : ℕ} (S : SignedHistoryState p D κ t)

theorem radius_nonneg : 0 ≤ S.radius := (Nat.cast_nonneg _).trans S.radius_bound

theorem cell_subset {C : SignedCell p} (hC : C ∈ S.cells) :
    C.region ⊆ Set.Ico (-S.radius) S.radius := by
  rw [← S.cells_cover]
  exact subset_biUnion_of_mem (u := fun C : SignedCell p => C.region) hC

theorem cell_root_valid (k : ℕ) (hk : (Nat.unpair k).1 < S.cells.length) :
    let v := (S.cells[(Nat.unpair k).1]'hk).rootVec (Nat.unpair k).2
    IsCompactStep p v ∧ ‖v‖ = 1 ∧ SupportedOn v (Set.Icc (-S.radius) S.radius) := by
  let C := S.cells[(Nat.unpair k).1]'hk
  have hC : C ∈ S.cells := List.getElem_mem hk
  exact ⟨C.rootVec_step _, C.rootVec_norm _, (C.rootVec_supported _).mono
    ((S.cell_subset hC).trans Ico_subset_Icc_self)⟩

/-- The priorities already taken, as a finite set. -/
def usedCodes : Finset ℕ :=
  (range t).image (fun s => S.rootCode (D.stageVisit s).1)

theorem mem_usedCodes (k : ℕ) :
    k ∈ S.usedCodes ↔ ∃ j ∈ Assigned D t, S.rootCode j = k := by
  constructor
  · intro hk
    obtain ⟨s, hs, he⟩ := Finset.mem_image.mp hk
    exact ⟨(D.stageVisit s).1, assigned_of_prior_visit D (mem_range.mp hs), he⟩
  · rintro ⟨j, hj, rfl⟩
    apply Finset.mem_image.mpr
    refine ⟨D.stageVisit.symm (j, 0), mem_range.mpr hj, ?_⟩
    simp

theorem exists_unusedCode :
    ∃ k, (Nat.unpair k).1 < S.cells.length ∧ k ∉ S.usedCodes := by
  obtain ⟨M, hM⟩ := S.usedCodes.bddAbove
  refine ⟨Nat.pair 0 (M + 1), ?_, ?_⟩
  · rw [Nat.unpair_pair]
    exact List.length_pos_iff.mpr S.cells_nonempty
  · intro h
    have hle := hM h
    have hge := Nat.right_le_pair 0 (M + 1)
    omega

/-- At a first visit take the least unused priority in an existing cell. -/
def nextRootCode : ℕ := Nat.find S.exists_unusedCode

theorem nextRootCode_available :
    (Nat.unpair S.nextRootCode).1 < S.cells.length :=
  (Nat.find_spec S.exists_unusedCode).1

theorem nextRootCode_unused : S.nextRootCode ∉ S.usedCodes :=
  (Nat.find_spec S.exists_unusedCode).2

theorem nextRootCode_le {k : ℕ} (hk : (Nat.unpair k).1 < S.cells.length)
    (hu : k ∉ S.usedCodes) : S.nextRootCode ≤ k :=
  Nat.find_min' S.exists_unusedCode ⟨hk, hu⟩

/-- The target at this time is either a newly chosen local Haar vector or the stored
residual from the preceding visit to this root. -/
def target : LebesgueLp ℂ p :=
  if (D.stageVisit t).2 = 0 then
    (S.cells[(Nat.unpair S.nextRootCode).1]'S.nextRootCode_available).rootVec
      (Nat.unpair S.nextRootCode).2
  else S.rootResidual (D.stageVisit t).1

theorem target_valid :
    IsCompactStep p S.target ∧ ‖S.target‖ = 1 ∧
      SupportedOn S.target (Set.Icc (-S.radius) S.radius) := by
  unfold target
  split_ifs with h
  · exact S.cell_root_valid _ S.nextRootCode_available
  · apply S.rootResidual_valid
    change D.stageVisit.symm ((D.stageVisit t).1, 0) < t
    have hlt := D.stageIndex_root_strictMono (D.stageVisit t).1 (Nat.pos_of_ne_zero h)
    simpa only [Prod.eta, Equiv.symm_apply_apply] using hlt

/-- The edit cost counts the singleton and all previously born vectors. -/
def tolerance : ℝ := κ * (1 / 2 : ℝ) ^ (t + 1) / S.count

theorem tolerance_pos (hκ : 0 < κ) : 0 < S.tolerance :=
  div_pos (by positivity) (Nat.cast_pos.mpr S.count_pos)

theorem tolerance_budget : (S.count : ℝ) * S.tolerance = κ * (1 / 2 : ℝ) ^ (t + 1) := by
  have hn : (S.count : ℝ) ≠ 0 := (Nat.cast_pos.mpr S.count_pos).ne'
  unfold tolerance
  rw [mul_comm, div_mul_cancel₀ _ hn]

theorem error_next (hκ : 0 ≤ κ) {V : LebesgueLp ℂ p}
    (hV : ‖V - S.generator‖ ≤ S.tolerance) :
    ‖V - intervalAtom p (0, 1)‖ ≤ κ * (1 - (1 / 2 : ℝ) ^ (t + 1)) := by
  have hcount : (1 : ℝ) ≤ S.count := by exact_mod_cast S.count_pos
  have ht : S.tolerance ≤ κ * (1 / 2 : ℝ) ^ (t + 1) :=
    div_le_self (by positivity) hcount
  calc
    _ = ‖(V - S.generator) + (S.generator - intervalAtom p (0, 1))‖ := by
      rw [sub_add_sub_cancel]
    _ ≤ ‖V - S.generator‖ + ‖S.generator - intervalAtom p (0, 1)‖ := norm_add_le _ _
    _ ≤ S.tolerance + κ * (1 - (1 / 2 : ℝ) ^ t) := add_le_add hV S.generator_error
    _ ≤ _ := by
      rw [pow_succ] at ht ⊢
      linarith

theorem generator_norm_bounds (hp0 : p ≠ 0) (hpf : p ≠ ∞) (hκ : 0 ≤ κ) (hκ' : κ ≤ 1 / 2) :
    1 / 2 ≤ ‖S.generator‖ ∧ ‖S.generator‖ ≤ 2 := by
  have hunit : ‖intervalAtom p (0, 1)‖ = 1 := by
    rw [norm_intervalAtom p hp0 hpf]
    simp
  have hbound : ‖S.generator - intervalAtom p (0, 1)‖ ≤ κ := S.generator_error.trans
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (sub_le_self 1 (by positivity)) hκ)
  constructor
  · have h := norm_sub_norm_le (intervalAtom p (0, 1)) S.generator
    rw [hunit, norm_sub_rev] at h
    linarith
  · have h := norm_sub_norm_le S.generator (intervalAtom p (0, 1))
    rw [hunit] at h
    linarith


/-- Assign exactly the root whose first visit occurs now. -/
def updatedRootCode (j : ℕ) : ℕ :=
  if D.stageVisit t = (j, 0) then S.nextRootCode else S.rootCode j

theorem updatedRootCode_of_assigned {j : ℕ} (hj : j ∈ Assigned D t) :
    S.updatedRootCode j = S.rootCode j := by
  apply ite_eq_right
  intro he
  have he' : D.stageVisit.symm (j, 0) = t := D.stageVisit.symm_apply_eq.mpr he.symm
  exact (not_lt_of_ge he'.ge) hj

theorem updatedRootCode_available {j : ℕ} (hj : j ∈ Assigned D (t + 1)) :
    (Nat.unpair (S.updatedRootCode j)).1 < S.cells.length := by
  rcases (assigned_succ_iff D t j).mp hj with h | h
  · rw [S.updatedRootCode_of_assigned h]
    exact S.rootCode_available j h
  · rw [updatedRootCode, ite_eq_left h]
    exact S.nextRootCode_available

theorem updatedRootCode_injective : Set.InjOn S.updatedRootCode (Assigned D (t + 1)) := by
  intro i hi j hj he
  rcases (assigned_succ_iff D t i).mp hi with hi | hi
  · rw [S.updatedRootCode_of_assigned hi] at he
    rcases (assigned_succ_iff D t j).mp hj with hj | hj
    · rw [S.updatedRootCode_of_assigned hj] at he
      exact S.rootCode_injective hi hj he
    · rw [updatedRootCode, ite_eq_left hj] at he
      exact (S.nextRootCode_unused ((S.mem_usedCodes _).mpr ⟨i, hi, he⟩)).elim
  · rw [updatedRootCode, ite_eq_left hi] at he
    rcases (assigned_succ_iff D t j).mp hj with hj | hj
    · rw [S.updatedRootCode_of_assigned hj] at he
      exact (S.nextRootCode_unused ((S.mem_usedCodes _).mpr ⟨j, hj, he.symm⟩)).elim
    · exact congrArg Prod.fst (hi.symm.trans hj)

end SignedHistoryState

/-- The singleton generator and the two initial cells of the history. -/
theorem exists_initialSignedHistoryState (hp2 : 2 ≤ p.toReal) (hpf : p ≠ ∞)
    (D : VisitDepths β) (κ : ℝ) :
    ∃ S : SignedHistoryState p D κ 0,
      S.generator = intervalAtom p (0, 1) ∧ S.lastSize = 1 ∧ S.count = 1 ∧ S.cells.length = 2 ∧
      ∀ c ∈ S.cells.tail, c.coordinate = false := by
  let U := supportedLpSubmodule p volume (Set.Ico (0 : ℝ) 1)
  obtain ⟨B, hB⟩ := exists_cellHaarData hp2 hpf (LinearIsometryEquiv.refl ℂ U)
    (fun _ h => h) (intervalAtom p (0, 1)) (fun _ h => h)
  obtain ⟨G⟩ := exists_cellHaarData_of_gap (p := p) hp2 hpf (gapList_Ico (-1) 0)
    ⟨-1, by norm_num⟩
  let C : SignedCell p := ⟨Set.Ico 0 1, measurableSet_Ico, removable_Ico 0 1, B, true⟩
  let C' : SignedCell p := ⟨Set.Ico (-1) 0, measurableSet_Ico, removable_Ico (-1) 0, G, false⟩
  refine ⟨{ radius := 1
            radius_bound := by norm_num
            cells := [C, C']
            cells_nonempty := by simp
            singleton_cell := ⟨C, rfl, rfl, hB⟩
            cells_disjoint := ?_
            cells_cover := ?_
            generator := intervalAtom p (0, 1)
            generator_step := intervalAtom_isCompactStep p (0, 1)
            generator_supported := (intervalAtom_supported_cell p (0, 1)).mono
              (fun x hx => ⟨by linarith [hx.1], hx.2.le⟩)
            generator_error := by simp
            lastSize := 1
            lastSize_pos := Nat.one_pos
            count := 1
            count_pos := Nat.one_pos
            oldShifts := {0}
            zeroShift := by simp
            rootCode := fun _ => 0
            rootCode_injective := fun _ h => by simp [Assigned] at h
            rootCode_available := fun _ h => by simp [Assigned] at h
            rootResidual := fun _ => 0
            rootResidual_valid := fun _ h => by simp [Assigned] at h }, rfl, rfl, rfl, rfl, ?_⟩
  · have hd : Disjoint C.region C'.region := by
      rw [Set.disjoint_left]
      intro x hx hx'
      exact (not_lt_of_ge hx.1) hx'.2
    simpa using hd
  · ext x
    constructor
    · intro hx
      obtain ⟨c, hx⟩ := Set.mem_iUnion.mp hx
      obtain ⟨hc, hx⟩ := Set.mem_iUnion.mp hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact ⟨by linarith [hx.1], hx.2⟩
      · exact ⟨hx.1, by linarith [hx.2]⟩
    · intro hx
      by_cases h : 0 ≤ x
      · exact Set.mem_iUnion.mpr ⟨C, Set.mem_iUnion.mpr ⟨by simp, ⟨h, hx.2⟩⟩⟩
      · exact Set.mem_iUnion.mpr ⟨C', Set.mem_iUnion.mpr ⟨by simp, ⟨hx.1, lt_of_not_ge h⟩⟩⟩


  · intro c hc
    have he : c = C' := List.mem_singleton.mp hc
    subst c
    rfl

open StructuredBases.PositiveTranslates.Forest (primalScale)

/-- The data committed by one actual successor, including the packet that was born. -/
structure SignedHistoryStep {D : VisitDepths (primalScale p.toReal 2)} {κ : ℝ} {t : ℕ}
    (S : SignedHistoryState p D κ t) (S' : SignedHistoryState p D κ (t + 1)) where
  packet : PacketCellsData p S.generator S.target S.radius S.lastSize S.oldShifts S.tolerance (t + 1 : ℕ)
  generator_eq : S'.generator = packet.generator
  size_eq : S'.lastSize = packet.size
  count_eq : S'.count = S.count + packet.size
  coordinateCell : Fin packet.size → SignedCell p
  gapCell : SignedCell p
  appended : S'.cells = S.cells ++ (List.ofFn coordinateCell ++ [gapCell])
  coordinate_region : ∀ i, (coordinateCell i).region = packet.carrier i
  coordinate_first : ∀ i, ((coordinateCell i).haar.basis 0).val = packet.row i
  coordinate_marked : ∀ i, (coordinateCell i).coordinate = true
  gap_unmarked : gapCell.coordinate = false
  rootCode_eq : S'.rootCode = S.updatedRootCode
  rootResidual_eq : ∀ j, S'.rootResidual j =
    if j = (D.stageVisit t).1 then packetNextResidual S.target packet.row else S.rootResidual j

private theorem gapList_removable {A : Set ℝ} (h : GapList A) : Removable A := by
  induction h with
  | empty => exact removable_empty
  | cons a b _ _ _ _ ih => exact (removable_Ico a b).union ih

theorem exists_signedHistoryStep (hp : 2 < p) (hpf : p ≠ ∞) {κ : ℝ} (hκ : 0 < κ)
    (hκ' : κ ≤ 1 / 2) {D : VisitDepths (primalScale p.toReal 2)} {t : ℕ}
    (S : SignedHistoryState p D κ t) :
    ∃ S' : SignedHistoryState p D κ (t + 1), Nonempty (SignedHistoryStep S S') := by
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le (Fact.out : 1 ≤ p))
  obtain ⟨h₁, h₂⟩ := S.generator_norm_bounds hp0 hpf hκ.le hκ'
  obtain ⟨htstep, htnorm, htsupp⟩ := S.target_valid
  obtain ⟨P⟩ := exists_packetCellsData hp hpf S.radius_nonneg S.generator S.target
    S.generator_step htstep h₁ h₂ htnorm S.generator_supported htsupp S.lastSize_pos
    S.oldShifts (S.tolerance_pos hκ) (t + 1 : ℕ)
  let C (i : Fin P.size) : SignedCell p :=
    ⟨P.carrier i, (P.row_data i).supportSet_measurable, (P.row_data i).supportSet_removable,
      P.cell_basis i, true⟩
  let G : SignedCell p :=
    ⟨P.gap, measurableSet_Ico.diff (measurableSet_Ico.union
      (MeasurableSet.iUnion (fun i => (C i).meas))),
      gapList_removable P.gap_geometry,
      P.gap_basis, false⟩
  let H := List.ofFn C ++ [G]
  have hmem (c : SignedCell p) : c ∈ H ↔ (∃ i, C i = c) ∨ c = G := by
    simp [H, List.mem_ofFn]
  have hdisNew : H.Pairwise (fun C C' => Disjoint C.region C'.region) := by
    rw [List.pairwise_append]
    refine ⟨List.pairwise_ofFn.mpr (fun i j hij => P.carrier_disjoint hij.ne),
      by simp, ?_⟩
    intro c hc d hd
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
    obtain rfl := List.mem_singleton.mp hd
    exact (P.gap_disjoint_carrier i).symm
  have hdisOld (c : SignedCell p) (hc : c ∈ S.cells) (d : SignedCell p) (hd : d ∈ H) :
      Disjoint c.region d.region := by
    rcases (hmem d).mp hd with ⟨i, rfl⟩ | rfl
    · exact (P.carrier_outside i).symm.mono_left ((S.cell_subset hc).trans Ico_subset_Icc_self)
    · exact P.gap_disjoint_old.symm.mono_left (S.cell_subset hc)
  have hcover : (⋃ c ∈ S.cells ++ H, c.region) = Set.Ico (-P.radius) P.radius := by
    rw [← P.window_cover, ← S.cells_cover]
    ext x
    simp only [Set.mem_iUnion, Set.mem_union]
    constructor
    · rintro ⟨c, hc, hx⟩
      rcases List.mem_append.mp hc with hc | hc
      · exact Or.inl (Or.inl ⟨c, hc, hx⟩)
      · rcases (hmem c).mp hc with ⟨i,rfl⟩ | rfl
        · exact Or.inl (Or.inr ⟨i, hx⟩)
        · exact Or.inr hx
    · rintro ((⟨c,hc,hx⟩ | ⟨i,hx⟩) | hx)
      · exact ⟨c, List.mem_append_left _ hc, hx⟩
      · exact ⟨C i, List.mem_append_right _ ((hmem _).mpr (Or.inl ⟨i,rfl⟩)), hx⟩
      · exact ⟨G, List.mem_append_right _ ((hmem _).mpr (Or.inr rfl)), hx⟩
  let j := (D.stageVisit t).1
  let res (k : ℕ) := if k = j then packetNextResidual S.target P.row else S.rootResidual k
  have hres (k : ℕ) (hk : k ∈ Assigned D (t + 1)) :
      IsCompactStep p (res k) ∧ ‖res k‖ = 1 ∧ SupportedOn (res k) (Set.Icc (-P.radius) P.radius) := by
    by_cases he : k = j
    · simpa only [res, ite_eq_left he] using And.intro P.next_step
        (And.intro P.next_norm (P.next_supported.mono Ico_subset_Icc_self))
    · have hkold : k ∈ Assigned D t := ((assigned_succ_iff D t k).mp hk).resolve_right
        (fun h => he (congrArg Prod.fst h).symm)
      obtain ⟨hs, hn, hb⟩ := S.rootResidual_valid k hkold
      simp only [res, ite_eq_right he]
      exact ⟨hs, hn, hb.mono (Icc_subset_Icc (neg_le_neg P.radius_gt_old.le) P.radius_gt_old.le)⟩
  let S' : SignedHistoryState p D κ (t + 1) :=
    { radius := P.radius
      radius_bound := by exact_mod_cast P.radius_gt_min.le
      cells := S.cells ++ H
      cells_nonempty := by simp [S.cells_nonempty]
      singleton_cell := by
        rw [List.head?_append_of_ne_nil _ S.cells_nonempty]
        exact S.singleton_cell
      cells_disjoint := List.pairwise_append.mpr ⟨S.cells_disjoint, hdisNew, hdisOld⟩
      cells_cover := hcover
      generator := P.generator
      generator_step := P.generator_step
      generator_supported := P.generator_supported.mono Ico_subset_Icc_self
      generator_error := S.error_next hκ.le P.edit_norm_le
      lastSize := P.size
      lastSize_pos := (Nat.mul_pos (by decide) S.lastSize_pos).trans_le P.size_ge
      count := S.count + P.size
      count_pos := Nat.add_pos_left S.count_pos _
      oldShifts := S.oldShifts ∪ (Finset.univ.image P.shift)
      zeroShift := Finset.mem_union.mpr (Or.inl S.zeroShift)
      rootCode := S.updatedRootCode
      rootCode_injective := S.updatedRootCode_injective
      rootCode_available := fun j hj => (S.updatedRootCode_available hj).trans_le
        (by simp only [List.length_append]; omega)
      rootResidual := res
      rootResidual_valid := hres }
  exact ⟨S', ⟨⟨P, rfl, rfl, rfl, C, G, rfl, fun _ => rfl, P.cell_basis_first,
    fun _ => rfl, rfl, rfl, fun _ => rfl⟩⟩⟩


/-- One infinite run of persistent histories. Its atom data always refer to the
packet chosen at the corresponding successor. -/
structure SignedRun (p : ℝ≥0∞) [Fact (1 ≤ p)] (κ : ℝ) where
  schedule : VisitDepths (primalScale p.toReal 2)
  state : (t : ℕ) → SignedHistoryState p schedule κ t
  step : ∀ t, SignedHistoryStep (state t) (state (t + 1))
  generator_zero : (state 0).generator = intervalAtom p (0, 1)
  size_zero : (state 0).lastSize = 1
  count_zero : (state 0).count = 1
  cells_zero : (state 0).cells.length = 2
  gap_zero : ∀ c ∈ (state 0).cells.tail, c.coordinate = false

theorem exists_signedRun (hp : 2 < p) (hpf : p ≠ ∞) {κ : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ 1 / 2) :
    Nonempty (SignedRun p κ) := by
  have hpR := StructuredBases.PositiveTranslates.two_lt_toReal hp hpf
  have hr : 0 < p.toReal := by linarith
  have hβ₀ : 0 ≤ primalScale p.toReal 2 :=
    (StructuredBases.PositiveTranslates.Forest.primalScale_pos _ (by decide)).le
  have hβ₁ : primalScale p.toReal 2 < 1 := by
    change (2 : ℝ) ^ (-1 / p.toReal) < 1
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (div_neg_of_neg_of_pos (by norm_num) hr)
  obtain ⟨D⟩ := exists_visitDepths hβ₀ hβ₁
  obtain ⟨S, hSgen, hSsize, hSct, hScells, hSgap⟩ := exists_initialSignedHistoryState hpR.le hpf D κ
  let advance {t : ℕ} (s : SignedHistoryState p D κ t) :
      Σ next : SignedHistoryState p D κ (t + 1), SignedHistoryStep s next :=
    let h := exists_signedHistoryStep hp hpf hκ hκ' s
    ⟨Classical.choose h, Classical.choice (Classical.choose_spec h)⟩
  let states : (t : ℕ) → SignedHistoryState p D κ t :=
    Nat.rec S (fun _ s => (advance s).1)
  exact ⟨⟨D, states, fun t => (advance (states t)).2, hSgen, hSsize, hSct, hScells, hSgap⟩⟩

end ShowcaseProofs
