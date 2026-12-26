module

public import Lean_Code.Update.EndpointIntervals
public import Lean_Code.PositiveL1.Density
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-! A divergent sum of the splitting proportions along each path suffices
for density. The weight records this sum up to the depth of a cell. Its
starting value on a fresh unit cancels out in the mesh estimate. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Set Function Filter
open scoped ENNReal
open StructuredBases.PositiveL1 (indL indL_Ioc_eq_zero indL_Ioc_add norm_indL_Ioc
  cell_induction disjoint_unit splitSeq eq_top_of_indL_Ioc_inter_mem)

namespace SCSUpdate.Endpoint

variable {𝕜 : Type*} [RCLike 𝕜] {z : ℕ → ℤ} {θ : ℕ → ℝ}

/-- Every point of a unit interval lies in arbitrarily short cells in this unit. -/
def Refines (z : ℕ → ℤ) (θ : ℕ → ℝ) : Prop :=
  ∀ (j : ℕ) {t : ℝ}, t ∈ Ioc (z j : ℝ) (z j + 1) → ∀ ε : ℝ, 0 < ε →
    ∃ k, (cell z θ k).unit = j ∧ t ∈ cellSet z θ k ∧ (cell z θ k).len < ε

/-- Only left and right children stay in the unit. It suffices that the weight
increases by the parent's splitting proportion on these two edges. -/
theorem refines_of_weight (z : ℕ → ℤ) (hθ : ∀ n, 0 < θ n) (hθ' : ∀ n, θ n ≤ 1 / 2)
    (w : ℕ → ℝ) (hw : Tendsto w atTop atTop)
    (hl : ∀ k, w (3 * k + 1) = w k + θ k)
    (hr : ∀ k, w (3 * k + 2) = w k + θ k) : Refines z θ := by
  intro j t ht ε hε
  have hθ1 : ∀ k, θ k < 1 := fun k => by linarith [hθ' k]
  have step (N : ℕ) : ∃ k ≥ N, (cell z θ k).unit = j ∧ t ∈ cellSet z θ k ∧
      (cell z θ k).len ≤ Real.exp (w (3 * j) - w k) := by
    induction N with
    | zero =>
      refine ⟨3 * j, Nat.zero_le _, ?_⟩
      rw [sub_self, Real.exp_zero]
      cases j with
      | zero => exact ⟨unit_zero z θ, by rwa [cellSet_zero], (len_zero z θ).le⟩
      | succ n =>
        rw [Nat.mul_succ, unit_fresh, cellSet_fresh, len_fresh]
        exact ⟨rfl, ht, le_rfl⟩
    | succ N ih =>
      obtain ⟨k, hk, hunit, ht', hlen⟩ := ih
      have contract (c : ℝ) (hc : c ≤ 1 - θ k) :
          c * (cell z θ k).len ≤ Real.exp (w (3 * j) - (w k + θ k)) := by
        have hratio : c ≤ Real.exp (-θ k) := by linarith [Real.add_one_le_exp (-θ k)]
        rw [show w (3 * j) - (w k + θ k) = -θ k + (w (3 * j) - w k) by ring,
          Real.exp_add]
        exact mul_le_mul hratio hlen (len_pos z hθ hθ1 k).le (Real.exp_pos _).le
      rw [← cellSet_left_union_right z hθ hθ1 k] at ht'
      rcases ht' with h | h
      · refine ⟨3 * k + 1, by omega, by rwa [unit_left], h, ?_⟩
        rw [len_left, hl]
        exact contract _ (by linarith [hθ' k])
      · refine ⟨3 * k + 2, by omega, by rwa [unit_right], h, ?_⟩
        rw [len_right, hr]
        exact contract _ le_rfl
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hw.eventually (eventually_gt_atTop (w (3 * j) - Real.log ε)))
  obtain ⟨k, hk, hu, ht', hlen⟩ := step N
  refine ⟨k, hu, ht', hlen.trans_lt ?_⟩
  rw [← Real.exp_log hε, Real.exp_lt_exp]
  linarith [hN k hk]

/-! ### Approximation of interval indicators -/

section Cells

variable (W : Submodule 𝕜 (Lp 𝕜 1 (volume : Measure ℝ)))

/-- The indicator of the part of the unit interval to the left of a cell. -/
theorem indL_unit_lo_mem (hθ : ∀ n, 0 < θ n) (hθ1 : ∀ n, θ n < 1)
    (hcell : ∀ k, indL 𝕜 volume (cellSet z θ k) ∈ W) (k : ℕ) :
    indL 𝕜 volume (Ioc (z (cell z θ k).unit : ℝ) (cell z θ k).lo) ∈ W := by
  induction k using cell_induction with
  | zero =>
    rw [unit_zero, lo_zero, indL_Ioc_eq_zero le_rfl]
    exact W.zero_mem
  | left n ih =>
    rw [unit_left, lo_left]
    exact ih
  | right n ih =>
    have h1 := hcell (3 * n + 1)
    rw [cellSet_def, lo_left, len_left] at h1
    have hl := len_pos z hθ hθ1 n
    rw [unit_right, lo_right, ← indL_Ioc_add (unit_le_lo z hθ hθ1 n) (by nlinarith [hθ n])]
    exact W.add_mem ih h1
  | fresh n =>
    rw [unit_fresh, lo_fresh, indL_Ioc_eq_zero le_rfl]
    exact W.zero_mem

variable (hW : IsClosed (W : Set (Lp 𝕜 1 (volume : Measure ℝ))))
include hW

/-- The indicators of the initial parts of the unit intervals. -/
theorem indL_unit_mem (hθ : ∀ n, 0 < θ n) (hθ1 : ∀ n, θ n < 1) (hd : Refines z θ)
    (hcell : ∀ k, indL 𝕜 volume (cellSet z θ k) ∈ W) (j : ℕ) {t : ℝ} (h1 : (z j : ℝ) ≤ t)
    (h2 : t ≤ z j + 1) : indL 𝕜 volume (Ioc (z j : ℝ) t) ∈ W := by
  rcases h1.eq_or_lt with rfl | h1'
  · rw [indL_Ioc_eq_zero le_rfl]
    exact W.zero_mem
  · rw [← SetLike.mem_coe, ← hW.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨k, hk1, hk2, hk3⟩ := hd j ⟨h1', h2⟩ ε hε
    have hmem := indL_unit_lo_mem W hθ hθ1 hcell k
    have hlo := unit_le_lo z hθ hθ1 k
    rw [hk1] at hmem hlo
    rw [cellSet_def] at hk2
    refine ⟨_, hmem, ?_⟩
    rw [dist_eq_norm, ← indL_Ioc_add hlo hk2.1.le, add_sub_cancel_left, norm_indL_Ioc hk2.1.le]
    linarith [hk2.2]

/-- The indicators of all intervals which lie in a unit interval. -/
theorem indL_Ioc_mem_of_unit (hθ : ∀ n, 0 < θ n) (hθ1 : ∀ n, θ n < 1) (hd : Refines z θ)
    (hcell : ∀ k, indL 𝕜 volume (cellSet z θ k) ∈ W) (j : ℕ) {a b : ℝ} (h1 : (z j : ℝ) ≤ a)
    (h2 : a ≤ b) (h3 : b ≤ z j + 1) : indL 𝕜 volume (Ioc a b) ∈ W := by
  have ha := indL_unit_mem W hW hθ hθ1 hd hcell j h1 (h2.trans h3)
  have hb := indL_unit_mem W hW hθ hθ1 hd hcell j (h1.trans h2) h3
  have hsub : indL 𝕜 volume (Ioc a b) =
      indL 𝕜 volume (Ioc (z j : ℝ) b) - indL 𝕜 volume (Ioc (z j : ℝ) a) := by
    rw [← indL_Ioc_add h1 h2, add_sub_cancel_left]
  rw [hsub]
  exact W.sub_mem hb ha

/-- A closed subspace of `L¹(ℝ)` containing the indicators of all cells is everything. -/
theorem eq_top_of_cells_mem (hz : Function.Bijective z) (hθ : ∀ n, 0 < θ n) (hθ1 : ∀ n, θ n < 1) (hd : Refines z θ)
    (hcell : ∀ k, indL 𝕜 volume (cellSet z θ k) ∈ W) : W = ⊤ := by
  refine eq_top_of_indL_Ioc_inter_mem W hW (U := fun n => Ioc (z n : ℝ) (z n + 1))
    (fun n => measurableSet_Ioc) (fun n => measure_Ioc_lt_top.ne)
    (fun i j hij => disjoint_unit hz.injective hij) ?_ ?_ ?_
  · refine eq_univ_of_forall fun x => ?_
    obtain ⟨n, hn⟩ := hz.surjective (⌈x⌉ - 1)
    refine mem_iUnion.mpr ⟨n, ?_, ?_⟩
    · rw [hn]
      push_cast
      linarith [Int.ceil_lt_add_one x]
    · rw [hn]
      push_cast
      linarith [Int.le_ceil x]
  · intro n
    exact indL_Ioc_mem_of_unit W hW hθ hθ1 hd hcell n le_rfl (by linarith) le_rfl
  · intro n a b
    rw [Ioc_inter_Ioc]
    rcases le_total (min b ((z n : ℝ) + 1)) (max a (z n)) with h | h
    · rw [indL_Ioc_eq_zero h]
      exact W.zero_mem
    · exact indL_Ioc_mem_of_unit W hW hθ hθ1 hd hcell n (le_max_right _ _) h (min_le_right _ _)

end Cells

/-- The sequence built from the interval cells has a dense linear span in `L¹(ℝ)`. -/
theorem dense_span_splitSeq (hz : Function.Bijective z) (hd : Refines z θ)
    (h : SplitCells (volume : Measure ℝ) θ (cellSet z θ)) :
    Dense (Submodule.span 𝕜 (Set.range (splitSeq (h.vec 𝕜))) :
      Set (Lp 𝕜 1 (volume : Measure ℝ))) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  refine eq_top_of_cells_mem _ (Submodule.isClosed_topologicalClosure _) hz h.theta_pos h.theta_lt_one hd
    fun k => ?_
  exact Submodule.le_topologicalClosure _ (h.indL_mem_span k)

end SCSUpdate.Endpoint
