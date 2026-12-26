module

public import Lean_Code.Update.Positive

@[expose] public section

/-!
# Paired construction with decreasing batch errors

This adapts the stage and index recursion from PositiveBiorthogonal.Stages,
StageMesh and Flatten. At stage k the same auxiliary family supplies the splitting
threshold, both columns, and the two local corrections. The batch error tends to
zero while a separate summable budget controls the perturbation.
-/
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators ComplexOrder
namespace PositiveBiorthogonal

structure VaryingData (𝕜 : Type*) [RCLike 𝕜] (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q] where
  hpfin : p ≠ ∞
  ρ : ℝ
  ρ_pos : 0 < ρ
  ρ_lt_one : ρ < 1

namespace VaryingData
variable {𝕜 : Type*} [RCLike 𝕜] {p q : ℝ≥0∞}
  [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q]
  (C : VaryingData 𝕜 p q)

/-- Use this tolerance for each of the two error terms in the batch estimate. -/
def δ (k : ℕ) : ℝ := C.ρ / 2 / (k + 1 : ℝ)

theorem δ_pos (k : ℕ) : 0 < C.δ k := by
  have := C.ρ_pos
  unfold δ
  positivity

theorem δ_le (k : ℕ) : C.δ k ≤ C.ρ / 2 :=
  div_le_self (half_pos C.ρ_pos).le (by simp)

theorem δ_tendsto_zero : Tendsto C.δ atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)

def aux (k : ℕ) : AuxiliaryFamily 𝕜 p q (C.δ k) :=
  auxiliaryFamily C.hpfin (C.δ k) (C.δ_pos k)

def tolerance (k : ℕ) : ℝ := C.ρ * (1 / 2 : ℝ) ^ (k + 1)

theorem tolerance_pos (k : ℕ) : 0 < C.tolerance k :=
  mul_pos C.ρ_pos (pow_pos (by norm_num) _)

def chooseSteps (P : ActivePartition) (k : ℕ) : ℕ :=
  Nat.find ((C.aux k).exists_small_splitting P (C.δ k) (C.tolerance k) (C.tolerance_pos k))

theorem chooseSteps_spec (P : ActivePartition) (k : ℕ) :
    2 ≤ C.chooseSteps P k ∧ (C.aux k).correctionSize P (C.δ k) (C.chooseSteps P k) < C.tolerance k :=
  Nat.find_spec ((C.aux k).exists_small_splitting P (C.δ k) (C.tolerance k) (C.tolerance_pos k))

def nextState (k : ℕ) (S : StageState) : StageState :=
  S.extendAfter (splittingSchedule S.part (C.chooseSteps S.part k) (C.chooseSteps_spec S.part k).1) rfl

def stage : ℕ → StageState
  | 0 => initialStage
  | k + 1 => C.nextState k (stage k)

def steps (k : ℕ) : ℕ := C.chooseSteps (C.stage k).part k
def batchSize (k : ℕ) : ℕ := (C.stage k).part.R * C.steps k

theorem steps_ge_two (k : ℕ) : 2 ≤ C.steps k := (C.chooseSteps_spec _ _).1

theorem batchSize_ge_two (k : ℕ) : 2 ≤ C.batchSize k := by
  have hR := (C.stage k).part.R_pos
  have hL := C.steps_ge_two k
  unfold batchSize
  nlinarith

def trace (k : ℕ) : RefinementTrace (C.batchSize k) :=
  splittingSchedule (C.stage k).part (C.steps k) (C.steps_ge_two k)

@[simp] theorem trace_initial (k : ℕ) : (C.trace k).state 0 = (C.stage k).part := rfl

def fresh (k : ℕ) : UnitBlock (2 * C.batchSize k) := (C.stage k).fresh (2 * C.batchSize k)
def scale (k : ℕ) : ℝ := (C.aux k).batchScale (C.stage k).part (C.steps k) (C.δ k)

theorem scale_pos (k : ℕ) : 0 < C.scale k :=
  (C.aux k).batchScale_pos _ _ (C.steps_ge_two k) _ (C.δ_pos k)

theorem fresh_disjoint (k : ℕ) : Disjoint (C.fresh k).carrier (C.stage k).part.active :=
  (C.stage k).fresh_disjoint _

@[simp] theorem stage_activeCount_zero : (C.stage 0).activeCount = 1 := rfl
@[simp] theorem stage_totalCount_zero : (C.stage 0).totalCount = 1 := rfl

theorem stage_activeCount_succ (k : ℕ) :
    (C.stage (k + 1)).activeCount = (C.stage k).activeCount + 2 * C.batchSize k := rfl

theorem stage_totalCount_succ (k : ℕ) :
    (C.stage (k + 1)).totalCount = (C.stage k).totalCount + 3 * C.batchSize k := rfl

theorem stage_activeCount_strictMono : StrictMono (fun k => (C.stage k).activeCount) := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [C.stage_activeCount_succ]
  have h := C.batchSize_ge_two k
  omega

theorem stage_totalCount_strictMono : StrictMono (fun k => (C.stage k).totalCount) := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [C.stage_totalCount_succ]
  have h := C.batchSize_ge_two k
  omega

theorem stage_activeCount_lower (k : ℕ) : k + 1 ≤ (C.stage k).activeCount := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [C.stage_activeCount_succ]
    have h := C.batchSize_ge_two k
    omega

theorem stage_totalCount_lower (k : ℕ) : k + 1 ≤ (C.stage k).totalCount := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [C.stage_totalCount_succ]
    have h := C.batchSize_ge_two k
    omega

theorem stage_unit_eventually (z : ℤ) : ∀ᶠ k in atTop, z ∈ (C.stage k).part.units := by
  obtain ⟨i, rfl⟩ := gridEnumeration_surjective z
  filter_upwards [eventually_ge_atTop i] with k hk
  rw [(C.stage k).units_eq]
  apply Finset.mem_image.mpr
  exact ⟨i, Finset.mem_range.mpr (by have h := C.stage_activeCount_lower k; omega), rfl⟩

theorem fresh_pairwise_disjoint : Pairwise (fun k l => Disjoint (C.fresh k).carrier (C.fresh l).carrier) := by
  intro k l hkl
  rcases lt_or_gt_of_ne hkl with h | h
  · apply enumerated_blocks_disjoint
    rw [← C.stage_activeCount_succ]
    exact C.stage_activeCount_strictMono.monotone h
  · apply Disjoint.symm
    apply enumerated_blocks_disjoint
    rw [← C.stage_activeCount_succ]
    exact C.stage_activeCount_strictMono.monotone h

theorem stage_cell_count_succ (k : ℕ) :
    (C.stage (k + 1)).part.R = (C.stage k).part.R * (C.steps k + 1) + 2 * C.batchSize k := by
  exact congrArg (fun n : ℕ => n + 2 * C.batchSize k)
    (splittingSchedule_final_count (C.stage k).part (C.steps k) (C.steps_ge_two k))

def localS (k : ℕ) : L 𝕜 p →L[𝕜] L 𝕜 p :=
  PositiveBiorthogonal.localS (q := q) (C.stage k).part ((C.fresh k).transfer ((C.aux k).z (C.batchSize k)))
    (C.scale k * splitTheta (C.steps k))

def localR (k : ℕ) : L 𝕜 q →L[𝕜] L 𝕜 q :=
  PositiveBiorthogonal.localR (C.stage k).part ((C.fresh k).transfer ((C.aux k).z (C.batchSize k)))
    (C.scale k * splitTheta (C.steps k))

theorem local_norms_lt (k : ℕ) : ‖C.localS k‖ < C.tolerance k ∧ ‖C.localR k‖ < C.tolerance k := by
  have hnorm := (C.aux k).local_correction_norms (C.stage k).part (C.δ k) (C.δ_pos k) (C.steps k)
    (C.steps_ge_two k) (C.fresh k)
  have hb := (C.chooseSteps_spec (C.stage k).part k).2
  exact ⟨hnorm.1.trans_lt hb, hnorm.2.trans_lt hb⟩

theorem local_paired (k : ℕ) (f : L 𝕜 p) (g : L 𝕜 q) :
    pairing (C.localS k f) g = pairing f (C.localR k g) :=
  local_corrections_paired _ _ _ f g

def batchVectors (k : ℕ) : Fin (3 * C.batchSize k) → L 𝕜 p :=
  (C.aux k).batchVectors (C.trace k) (C.fresh k) (C.scale k : 𝕜)

def batchCoefficients (k : ℕ) : Fin (3 * C.batchSize k) → L 𝕜 q :=
  (C.aux k).batchCoefficients (C.trace k) (C.fresh k) (C.scale k : 𝕜)

theorem batch_bound (k t : ℕ) (ht : t ≤ 3 * C.batchSize k) :
    ‖(C.stage k).part.averageCLM (q := q) + lpPrefix (C.batchVectors k) (C.batchCoefficients k) t‖ ≤
      1 + C.δ k + C.δ k :=
  (C.aux k).scheduled_batch_bound C.hpfin (C.δ_pos k).le (C.stage k).part (C.steps k) (C.steps_ge_two k)
    (C.fresh k) (C.fresh_disjoint k) (C.δ k) (C.δ_pos k) t ht

theorem stage_units_mono : Monotone (fun k => (C.stage k).part.units) := by
  intro k l hkl
  change (C.stage k).part.units ⊆ (C.stage l).part.units
  rw [(C.stage k).units_eq, (C.stage l).units_eq]
  exact prefixUnits_mono (C.stage_activeCount_strictMono.monotone hkl)

theorem stage_mesh_step (k : ℕ) (z : ℤ) (hz : z ∈ (C.stage k).part.units) (B : ℝ)
    (hB : ∀ i : Fin (C.stage k).part.R, ((C.stage k).part.cell i).carrier ⊆ (gridUnit z).carrier →
      ((C.stage k).part.cell i).length ≤ B)
    (i : Fin (C.stage (k + 1)).part.R)
    (hi : ((C.stage (k + 1)).part.cell i).carrier ⊆ (gridUnit z).carrier) :
    ((C.stage (k + 1)).part.cell i).length ≤ (2 / 3 : ℝ) * B := by
  have hcases := StageState.extendAfter_old_cell (S := C.stage k) (C.trace k) rfl i
  change (∃ j : Fin ((C.trace k).state (Fin.last (C.batchSize k))).R,
      (C.stage (k + 1)).part.cell i = ((C.trace k).state (Fin.last (C.batchSize k))).cell j) ∨
    ∃ j : Fin (2 * C.batchSize k), (C.stage (k + 1)).part.cell i = (C.fresh k).cell j at hcases
  rcases hcases with ⟨j, hj⟩ | ⟨j, hj⟩
  · have hfinal := splittingSchedule_final_cells (C.stage k).part (C.steps k) (C.steps_ge_two k) j
    change ∃ l : Fin (C.stage k).part.R,
      (((C.trace k).state (Fin.last (C.batchSize k))).cell j).carrier ⊆ ((C.stage k).part.cell l).carrier ∧
      (((C.trace k).state (Fin.last (C.batchSize k))).cell j).length ≤
        (2 / 3 : ℝ) * ((C.stage k).part.cell l).length at hfinal
    obtain ⟨l, hl, hlen⟩ := hfinal
    rw [hj] at hi ⊢
    obtain ⟨u, hu, hU⟩ := (C.stage k).part.in_grid l
    have huz : u = z := by
      by_contra hne
      let D := ((C.trace k).state (Fin.last (C.batchSize k))).cell j
      have hx : D.right ∈ D.carrier := ⟨D.proper, le_rfl⟩
      exact Set.disjoint_left.mp (gridUnit_disjoint hne) (hU (hl hx)) (hi hx)
    subst u
    exact hlen.trans (mul_le_mul_of_nonneg_left (hB l hU) (by norm_num))
  · let D := (C.stage (k + 1)).part.cell i
    have hx : D.right ∈ D.carrier := ⟨D.proper, le_rfl⟩
    have hxF : D.right ∈ (C.fresh k).carrier := (C.fresh k).cell_subset j (by simpa [D, hj] using hx)
    have hxA : D.right ∈ (C.stage k).part.active :=
      (C.stage k).part.gridUnit_subset_active z hz (hi hx)
    exact False.elim (Set.disjoint_left.mp (C.fresh_disjoint k) hxF hxA)

theorem stage_mesh_decay (k₀ r : ℕ) (z : ℤ) (hz : z ∈ (C.stage k₀).part.units)
    (i : Fin (C.stage (k₀ + r)).part.R)
    (hi : ((C.stage (k₀ + r)).part.cell i).carrier ⊆ (gridUnit z).carrier) :
    ((C.stage (k₀ + r)).part.cell i).length ≤ (2 / 3 : ℝ) ^ r := by
  induction r with
  | zero =>
    have h := IntervalCell.length_mono hi
    simpa [gridUnit, IntervalCell.length] using h
  | succ r ih =>
    have hz' := C.stage_units_mono (Nat.le_add_right k₀ r) hz
    have h := C.stage_mesh_step (k₀ + r) z hz' ((2 / 3 : ℝ) ^ r) (fun j hj => ih j hj) i hi
    change ((C.stage (k₀ + (r + 1))).part.cell i).length ≤ (2 / 3 : ℝ) * (2 / 3 : ℝ) ^ r at h
    exact h.trans_eq (by rw [pow_succ]; ring)

theorem batch_end_exists (n : ℕ) : ∃ k : ℕ, n < (C.stage (k + 1)).totalCount :=
  ⟨n, by have h := C.stage_totalCount_lower (n + 1); omega⟩

def locate (n : ℕ) : ℕ := Nat.find (C.batch_end_exists n)

theorem locate_upper (n : ℕ) : n < (C.stage (C.locate n + 1)).totalCount :=
  Nat.find_spec (C.batch_end_exists n)

theorem locate_lower (n : ℕ) (hn : 0 < n) : (C.stage (C.locate n)).totalCount ≤ n := by
  cases hk : C.locate n with
  | zero => rw [C.stage_totalCount_zero]; omega
  | succ k =>
    have hmin := Nat.find_min (C.batch_end_exists n) (show k < C.locate n by rw [hk]; omega)
    exact Nat.le_of_not_gt hmin

theorem locate_unique (n k : ℕ) (hlo : (C.stage k).totalCount ≤ n)
    (hhi : n < (C.stage (k + 1)).totalCount) : C.locate n = k := by
  have hn : 0 < n := (C.stage k).totalCount_pos.trans_le hlo
  have hcu := C.locate_upper n
  have hcl := C.locate_lower n hn
  rcases lt_trichotomy (C.locate n) k with h | h | h
  · have hm : (C.stage (C.locate n + 1)).totalCount ≤ (C.stage k).totalCount :=
      C.stage_totalCount_strictMono.monotone h
    omega
  · exact h
  · have hm : (C.stage (k + 1)).totalCount ≤ (C.stage (C.locate n)).totalCount :=
      C.stage_totalCount_strictMono.monotone h
    omega

def offset (n : ℕ) : Fin (3 * C.batchSize (C.locate n)) :=
  ⟨n - (C.stage (C.locate n)).totalCount, by
    have hu := C.locate_upper n
    rw [C.stage_totalCount_succ] at hu
    have hp := C.batchSize_ge_two (C.locate n)
    omega⟩

theorem flatten_index (n : ℕ) (hn : 0 < n) :
    n = (C.stage (C.locate n)).totalCount + (C.offset n).val := by
  have hl := C.locate_lower n hn
  change n = (C.stage (C.locate n)).totalCount + (n - (C.stage (C.locate n)).totalCount)
  omega

theorem locate_batch_index (k : ℕ) (j : Fin (3 * C.batchSize k)) :
    C.locate ((C.stage k).totalCount + j.val) = k := by
  apply C.locate_unique
  · omega
  · rw [C.stage_totalCount_succ]
    omega

def rawVector (n : ℕ) : L 𝕜 p :=
  if n = 0 then (gridUnit 0).indicator else C.batchVectors (C.locate n) (C.offset n)

def rawCoefficient (n : ℕ) : L 𝕜 q :=
  if n = 0 then (gridUnit 0).indicator else C.batchCoefficients (C.locate n) (C.offset n)

@[simp] theorem rawVector_zero : C.rawVector 0 = (gridUnit 0).indicator := by simp [rawVector]
@[simp] theorem rawCoefficient_zero : C.rawCoefficient 0 = (gridUnit 0).indicator := by simp [rawCoefficient]

theorem rawVector_batch (k : ℕ) (j : Fin (3 * C.batchSize k)) :
    C.rawVector ((C.stage k).totalCount + j.val) = C.batchVectors k j := by
  have hn : (C.stage k).totalCount + j.val ≠ 0 := by have h := (C.stage k).totalCount_pos; omega
  have hl := C.locate_batch_index k j
  simp only [rawVector, ite_eq_right hn, offset, hl, Nat.add_sub_cancel_left]
  exact dependent_fin_apply_eq C.batchVectors hl _ j rfl

theorem rawCoefficient_batch (k : ℕ) (j : Fin (3 * C.batchSize k)) :
    C.rawCoefficient ((C.stage k).totalCount + j.val) = C.batchCoefficients k j := by
  have hn : (C.stage k).totalCount + j.val ≠ 0 := by have h := (C.stage k).totalCount_pos; omega
  have hl := C.locate_batch_index k j
  simp only [rawCoefficient, ite_eq_right hn, offset, hl, Nat.add_sub_cancel_left]
  exact dependent_fin_apply_eq C.batchCoefficients hl _ j rfl

theorem locate_tendsto : Tendsto C.locate atTop atTop := by
  refine tendsto_atTop.2 fun k => ?_
  filter_upwards [eventually_ge_atTop (C.stage k).totalCount] with n hn
  by_contra! h
  have ht : (C.stage (C.locate n + 1)).totalCount ≤ (C.stage k).totalCount :=
    C.stage_totalCount_strictMono.monotone h
  exact (C.locate_upper n).not_ge (ht.trans hn)

end VaryingData
end PositiveBiorthogonal
