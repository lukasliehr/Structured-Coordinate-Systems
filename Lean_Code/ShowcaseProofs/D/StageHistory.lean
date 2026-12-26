module

public import Lean_Code.ShowcaseProofs.D.StageHistoryGeometry
public import Lean_Code.ShowcaseProofs.D.Selection
public import Lean_Code.ShowcaseProofs.D.StageBudget

@[expose] public section

/-! Recursive histories driven by the uniform finite-stage interface. -/

noncomputable section
open Finset Set MeasureTheory
open scoped ENNReal

namespace ShowcaseProofs.D

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

def historyRegionCount (j : ℕ) : ℕ := 1 + 3*j

def historySelection : ℕ → ℕ × ℕ :=
  selectionSchedule historyRegionCount (fun j => by unfold historyRegionCount; omega)

theorem historySelection_eligible (j : ℕ) : (historySelection j).1 < historyRegionCount j :=
  (selectionSchedule_spec j).1

theorem historySelection_bijective : Function.Bijective historySelection := by
  apply selectionSchedule_bijective
  intro row
  exact ⟨row, fun j hj => by change row < 1+3*j; omega⟩

theorem historySelection_row_increasing {i j : ℕ} (hij : i < j)
    (hrow : (historySelection i).1 = (historySelection j).1) :
    (historySelection i).2 < (historySelection j).2 :=
  selectionSchedule_snd_lt_snd hij hrow

def InitialStageGenerator (p : ℝ≥0∞) [Fact (1 ≤ p)] : RealLp p :=
  indicatorConstLp p measurableSet_Ioo
    (show (volume : Measure ℝ) (Ioo 0 1) ≠ ∞ by simp [Real.volume_Ioo]) (1 : ℝ)

theorem norm_initialStageGenerator (hp : p ≠ ∞) : ‖InitialStageGenerator p‖ = 1 := by
  unfold InitialStageGenerator
  rw [norm_indicatorConstLp (zero_lt_one.trans_le Fact.out).ne' hp]
  simp

theorem initialStageGenerator_supported : HasBoundedSupport (InitialStageGenerator p) := by
  refine ⟨0,1,?_⟩
  change ∀ᵐ x ∂volume, x ∉ Icc (0 : ℝ) 1 → InitialStageGenerator p x = 0
  have h : (InitialStageGenerator p : ℝ → ℝ) =ᵐ[volume] (Ioo (0 : ℝ) 1).indicator (fun _ => 1) :=
    indicatorConstLp_coeFn
  filter_upwards [h] with x hx hxout
  rw [hx, Set.indicator_of_notMem (fun hi => hxout (Ioo_subset_Icc_self hi))]

def historyEditEnvelope (ε C : ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ range j, ε / (16 * stageWholePrefixBound C) * (1/2 : ℝ)^i

theorem stageWholePrefixBound_one_le {C : ℝ} (hC : 1 ≤ C) : 1 ≤ stageWholePrefixBound C := by
  have h : 0 ≤ stageRegionBasisBound C * (1+C) := by unfold stageRegionBasisBound; positivity
  unfold stageWholePrefixBound
  linarith

private theorem historyEditEnvelope_le {ε C : ℝ} (hε : 0 < ε) (hC : 1 ≤ C) (j : ℕ) :
    historyEditEnvelope ε C j ≤ ε / (8 * stageWholePrefixBound C) := by
  simpa [historyEditEnvelope, stageTolerance] using
    sum_stageTolerance_weighted_le (K := stageWholePrefixBound C) hε
      (zero_lt_one.trans_le (stageWholePrefixBound_one_le hC)) (c := fun _ => 0) (fun _ => le_rfl) j

/-- A complete finite state immediately before stage j. -/
structure StageHistoryState (p : ℝ≥0∞) [Fact (1 ≤ p)] (C ε : ℝ) (j : ℕ) where
  left : ℝ
  right : ℝ
  nonempty : left < right
  exhaust : Ioo (-(j : ℝ)) (j : ℝ) ⊆ Ioo left right
  regions : ℕ → HistoryRegion p C
  regions_disjoint : ∀ i < historyRegionCount j, ∀ k < historyRegionCount j, i ≠ k →
    Disjoint (regions i).set (regions k).set
  regions_cover : ∀ x, x ∈ Ioo left right ↔ ∃ i < historyRegionCount j, x ∈ (regions i).set
  generator : RealLp p
  support : HasBoundedSupport generator
  generator_close : ‖generator - InitialStageGenerator p‖ ≤ historyEditEnvelope ε C j
  weight : ℝ
  weight_nonneg : 0 ≤ weight
  cutoff : ℝ
  cutoff_pos : 0 < cutoff

namespace StageHistoryState

variable {C ε : ℝ} {j : ℕ} (S : StageHistoryState p C ε j)

abbrev window := Ioo S.left S.right

def selectedRegion : HistoryRegion p C := S.regions (historySelection j).1

def target : RealLp p := (S.selectedRegion.basis (historySelection j).2).val

theorem target_norm : ‖S.target‖ = 1 := S.selectedRegion.norm_basis _

theorem target_supported : S.target ∈ supportedSubmodule S.window := by
  have hmem : S.target ∈ supportedSubmodule S.selectedRegion.set :=
    S.selectedRegion.supported (S.selectedRegion.basis (historySelection j).2).property
  change ∀ᵐ x ∂volume, x ∉ S.window → S.target x = 0
  filter_upwards [hmem] with x hx hxo
  exact hx (fun hi => hxo ((S.regions_cover x).mpr ⟨_,historySelection_eligible j,hi⟩))

def tolerance : ℝ :=
  ε / (16 * stageWholePrefixBound C) * (1/2 : ℝ)^j / (1+S.weight)

theorem tolerance_pos (hε : 0 < ε) (hC : 1 ≤ C) : 0 < S.tolerance := by
  have hK := zero_lt_one.trans_le (stageWholePrefixBound_one_le hC)
  have hw := S.weight_nonneg
  unfold tolerance
  positivity

theorem generator_norm_bounds (hp : p ≠ ∞) (hε : 0 < ε) (hε' : ε < 1) (hC : 1 ≤ C) :
    1/2 ≤ ‖S.generator‖ ∧ ‖S.generator‖ ≤ 2 := by
  have hK := stageWholePrefixBound_one_le hC
  have he := (S.generator_close.trans (historyEditEnvelope_le hε hC j)).trans
    ((div_le_iff₀ (by positivity : 0 < 8 * stageWholePrefixBound C)).mpr (by linarith) :
      ε / (8 * stageWholePrefixBound C) ≤ 1/8)
  have hupper : ‖S.generator‖ ≤ ‖S.generator - InitialStageGenerator p‖ + 1 := by
    simpa only [sub_add_cancel, norm_initialStageGenerator hp] using
      norm_add_le (S.generator - InitialStageGenerator p) (InitialStageGenerator p)
  have hlower : 1 ≤ ‖S.generator - InitialStageGenerator p‖ + ‖S.generator‖ := by
    simpa only [sub_add_cancel, norm_initialStageGenerator hp, norm_sub_rev] using
      norm_add_le (InitialStageGenerator p - S.generator) S.generator
  constructor <;> linarith

end StageHistoryState

def initialStageState (hp : p ≠ ∞) {ε C : ℝ} (hC : 1 ≤ C) : StageHistoryState p C ε 0 :=
  let A := HistoryRegion.full hp hC (Ioo 0 1) measurableSet_Ioo zero_le_one Ioo_subset_Icc_self
    (by simp [Real.volume_Ioo])
  { left := 0
    right := 1
    nonempty := zero_lt_one
    exhaust := by simp
    regions := fun _ => A
    regions_disjoint := fun i hi k hk hik => (hik (by
      change i < 1 at hi
      change k < 1 at hk
      omega)).elim
    regions_cover := fun x => ⟨fun hx => ⟨0,by decide,hx⟩,fun ⟨_,_,hx⟩ => hx⟩
    generator := InitialStageGenerator p
    support := initialStageGenerator_supported
    generator_close := by simp [historyEditEnvelope]
    weight := 0
    weight_nonneg := le_rfl
    cutoff := 1
    cutoff_pos := zero_lt_one }

def StageContract (p : ℝ≥0∞) [Fact (1 ≤ p)] (C : ℝ) : Prop :=
  ∀ (a b : ℝ) (v h : RealLp p) (ε cutoff : ℝ),
    a < b → HasBoundedSupport v → 1 / 2 ≤ ‖v‖ → ‖v‖ ≤ 2 →
    h ∈ supportedSubmodule (Ioo a b) → ‖h‖ = 1 → 0 < ε → 0 < cutoff →
    Nonempty (StageResult C (Ioo a b) v h ε cutoff)

structure StageHistoryStep {C ε : ℝ} {j : ℕ} (S : StageHistoryState p C ε j) where
  result : StageResult C S.window S.generator S.target S.tolerance S.cutoff
  coeff : ℝ
  coeff_pos : 0 < coeff
  coeff_bound : ∀ (b : Fin result.size → ℝ) i, |b i| ≤ coeff * ‖result.synth b‖

def chooseStageHistoryStep {C ε : ℝ} {j : ℕ} (hp : p ≠ ∞)
    (hC : 1 ≤ C) (hε : 0 < ε) (hε' : ε < 1)
    (H : StageContract p C) (S : StageHistoryState p C ε j) : StageHistoryStep S := by
  let hn := S.generator_norm_bounds hp hε hε' hC
  let R := Classical.choice (H S.left S.right S.generator S.target S.tolerance S.cutoff
    S.nonempty S.support hn.1 hn.2 S.target_supported S.target_norm (S.tolerance_pos hε hC) S.cutoff_pos)
  let hk := R.exists_coefficientBound
  exact ⟨R, Classical.choose hk, (Classical.choose_spec hk).1, (Classical.choose_spec hk).2⟩

def appendHistoryRegions {C : ℝ} (n : ℕ) (old : ℕ → HistoryRegion p C)
    (fresh : Fin 3 → HistoryRegion p C) (i : ℕ) : HistoryRegion p C :=
  if i < n then old i else fresh ⟨(i-n)%3, Nat.mod_lt _ (by decide)⟩

theorem appendHistoryRegions_old {C : ℝ} {n i : ℕ} (old : ℕ → HistoryRegion p C)
    (fresh : Fin 3 → HistoryRegion p C) (hi : i < n) :
    appendHistoryRegions n old fresh i = old i := ite_eq_left hi

theorem appendHistoryRegions_new {C : ℝ} (n : ℕ) (old : ℕ → HistoryRegion p C)
    (fresh : Fin 3 → HistoryRegion p C) (i : Fin 3) :
    appendHistoryRegions n old fresh (n+i) = fresh i := by
  rw [appendHistoryRegions, ite_eq_right (by omega)]
  apply congrArg fresh
  apply Fin.ext
  change (n + i.val - n)%3 = i.val
  rw [Nat.add_sub_cancel_left, Nat.mod_eq_of_lt i.isLt]

namespace StageHistoryStep

variable {C ε : ℝ} {j : ℕ} {S : StageHistoryState p C ε j} (A : StageHistoryStep S)

def blockWeight : ℝ := (A.result.size : ℝ) * A.coeff

theorem blockWeight_nonneg : 0 ≤ A.blockWeight :=
  mul_nonneg (Nat.cast_nonneg _) A.coeff_pos.le

theorem sum_coeff_bound (b : Fin A.result.size → ℝ) : ∑ i, |b i| ≤ A.blockWeight * ‖A.result.synth b‖ := by
  calc
    _ ≤ ∑ _ : Fin A.result.size, A.coeff * ‖A.result.synth b‖ :=
      sum_le_sum fun i _ => A.coeff_bound b i
    _ = _ := by simp [blockWeight, mul_assoc]

def newCutoff : ℝ := S.cutoff + 1 + ∑ i, |A.result.shift i|

theorem cutoff_lt_newCutoff : S.cutoff < A.newCutoff := by
  unfold newCutoff
  have hs : 0 ≤ ∑ i, |A.result.shift i| := sum_nonneg fun _ _ => abs_nonneg _
  linarith

theorem shift_lt_newCutoff (i : Fin A.result.size) : |A.result.shift i| < A.newCutoff := by
  unfold newCutoff
  linarith [S.cutoff_pos, single_le_sum (f := fun i => |A.result.shift i|)
    (fun k _ => abs_nonneg _) (mem_univ i)]

def next (hp : p ≠ ∞) (hC : 1 ≤ C) (hε : 0 < ε) : StageHistoryState p C ε (j+1) := by
  let R := A.result
  let n := historyRegionCount j
  let fresh := historyFreshRegion R j hp hC measurableSet_Ioo
  let reg := appendHistoryRegions n S.regions fresh
  have hc : historyRegionCount (j+1) = n+3 := by unfold n historyRegionCount; omega
  have hnew (i : Fin 3) : (reg (n+i)).set = historyFreshSet R j i := by
    rw [show reg (n+i) = fresh i from appendHistoryRegions_new n S.regions fresh i,
      historyFreshRegion_set]
  have hold (i : ℕ) (hi : i < n) : (reg i).set = (S.regions i).set :=
    congrArg HistoryRegion.set (appendHistoryRegions_old S.regions fresh hi)
  have hsplit (i : ℕ) (hi : i < historyRegionCount (j+1)) : i < n ∨ ∃ k : Fin 3, i = n+k := by
    by_cases hh : i < n
    · exact Or.inl hh
    · exact Or.inr ⟨⟨i-n,by omega⟩, by change i = n+(i-n); omega⟩
  refine {
    left := historyNextLeft R j
    right := historyNextRight R j
    nonempty := (historyNextLeft_lt R j).trans (R.interval_nonempty.trans (by linarith [historyNextRight_gt R j]))
    exhaust := historyNextWindow_exhausts R j
    regions := reg
    regions_disjoint := ?_
    regions_cover := ?_
    generator := R.next
    support := R.next_support
    generator_close := ?_
    weight := S.weight + A.blockWeight
    weight_nonneg := add_nonneg S.weight_nonneg A.blockWeight_nonneg
    cutoff := A.newCutoff
    cutoff_pos := S.cutoff_pos.trans A.cutoff_lt_newCutoff }
  · intro i hi k hk hik
    rcases hsplit i hi with hi | ⟨i',rfl⟩ <;> rcases hsplit k hk with hk | ⟨k',rfl⟩
    · rw [hold i hi, hold k hk]
      exact S.regions_disjoint i hi k hk hik
    · rw [hold i hi, hnew k']
      exact (historyFreshSet_disjoint_old R j k').mono_left (fun x hx => (S.regions_cover x).mpr ⟨i,hi,hx⟩)
    · rw [hnew i', hold k hk]
      exact (historyFreshSet_disjoint_old R j i').symm.mono_right (fun x hx => (S.regions_cover x).mpr ⟨k,hk,hx⟩)
    · rw [hnew i', hnew k']
      exact historyFreshSet_pairwise R j (fun hh => hik (by rw [hh]))
  · intro x
    change x ∈ historyNextWindow R j ↔ _
    rw [historyNextWindow_cover]
    constructor
    · rintro (hx | ⟨i,hi⟩)
      · obtain ⟨i,hi,hx⟩ := (S.regions_cover x).mp hx
        exact ⟨i,by omega, (hold i hi).symm ▸ hx⟩
      · refine ⟨n+i, ?_, (hnew i).symm ▸ hi⟩
        have := i.isLt
        omega
    · rintro ⟨i,hi,hx⟩
      rcases hsplit i hi with hi | ⟨i',rfl⟩
      · exact Or.inl ((S.regions_cover x).mpr ⟨i,hi,hold i hi ▸ hx⟩)
      · exact Or.inr ⟨i',hnew i' ▸ hx⟩
  · have hK : 0 < stageWholePrefixBound C := zero_lt_one.trans_le (stageWholePrefixBound_one_le hC)
    have hle : S.tolerance ≤ ε / (16 * stageWholePrefixBound C) * (1/2 : ℝ)^j := by
      exact div_le_self (by positivity) (by linarith [S.weight_nonneg])
    unfold historyEditEnvelope
    rw [sum_range_succ]
    calc
      _ = ‖(R.next-S.generator) + (S.generator-InitialStageGenerator p)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖R.next-S.generator‖ + ‖S.generator-InitialStageGenerator p‖ := norm_add_le _ _
      _ ≤ _ := by
        rw [add_comm]
        exact add_le_add S.generator_close (R.next_close.trans hle)

end StageHistoryStep

def stageHistoryStates {C ε : ℝ} (hp : p ≠ ∞) (hC : 1 ≤ C) (hε : 0 < ε) (hε' : ε < 1)
    (H : StageContract p C) : ∀ j, StageHistoryState p C ε j
  | 0 => initialStageState hp hC
  | j+1 => (chooseStageHistoryStep hp hC hε hε' H (stageHistoryStates hp hC hε hε' H j)).next hp hC hε

def stageHistorySteps {C ε : ℝ} (hp : p ≠ ∞) (hC : 1 ≤ C) (hε : 0 < ε) (hε' : ε < 1)
    (H : StageContract p C) (j : ℕ) : StageHistoryStep (stageHistoryStates hp hC hε hε' H j) :=
  chooseStageHistoryStep hp hC hε hε' H (stageHistoryStates hp hC hε hε' H j)

end ShowcaseProofs.D
