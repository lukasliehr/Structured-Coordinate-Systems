module

public import Lean_Code.Update.OrdinaryGraph

@[expose] public section

/-! Row recurrence and the action of the reference projections. For a graph
column the incoming residual is exactly its functional value. All other
incoming residuals are zero. -/

noncomputable section
open MeasureTheory Filter StructuredBases ShowcaseProofs ShowcaseProofs.D Set
open PositiveBiorthogonal (cut coeFn_cut cut_norm_le cut_eq_zero cut_eq_self cut_cut_of_subset
  LocalizedOperator disjoint_operator_sum norm_rpow_sum_of_disjoint)
open scoped ENNReal Topology
namespace SCSUpdate.Ordinary
variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : ℝ} {S : Set ℝ} {g : RealLp p}
variable {e : ℕ → ℝ}
namespace Run
variable (H : Run g S C e)

theorem slot_eq_iff {i j m n : ℕ} : slot i m = slot j n ↔ i = j ∧ m = n :=
  ⟨slot_inj, by rintro ⟨rfl,rfl⟩; rfl⟩

theorem T_on_target (j n t : ℕ) :
    (H.A (slot j n)).T (H.target t) =
      if slot j (n+1) = t then (H.A (slot j n)).u else 0 := by
  obtain ⟨⟨k, l⟩, rfl⟩ := schedule.stageVisit.symm.surjective t
  change (H.A _).T (H.target (slot k l)) = if slot j (n+1) = slot k l then _ else _
  cases l with
  | zero => simp [H.target_zero, H.T_root, slot_eq_iff]
  | succ l =>
    rw [H.target_succ, H.T_on _ _ (H.A _).u_mem]
    by_cases h : slot j n = slot k l
    · obtain ⟨rfl,rfl⟩ := slot_inj h
      simp
    · have h' : slot j (n+1) ≠ slot k (l+1) := by simpa [slot_eq_iff] using h
      rw [ite_eq_right h, ite_eq_right h']

theorem T_on_graph (j n t : ℕ) (b : Fin (H.size t) → ℝ) :
    (H.A (slot j n)).T (H.graph t b) =
      (if slot j n = t then syn (H.A t).F b else 0) +
      (if slot j (n+1) = t then (H.A t).F.ell b else 0) • (H.A (slot j n)).u := by
  rw [H.graph_apply, map_add, map_smul, H.T_on _ t (LinearMap.mem_range_self _ _), H.T_on_target]
  split_ifs <;> simp

theorem read_on_graph (j n t : ℕ) (b : Fin (H.size t) → ℝ) :
    (H.A (slot j n)).read (H.graph t b) =
      (if slot j n = t then (H.A t).F.ell b else 0) +
      (H.A (slot j n)).d * (if slot j (n+1) = t then (H.A t).F.ell b else 0) := by
  rw [← (H.A _).read_eq, H.T_on_graph, map_add, map_smul, (H.A _).read_u, smul_eq_mul, mul_comm]
  congr 1
  by_cases he : slot j n = t
  · subst t
    rw [ite_eq_left rfl, ite_eq_left rfl, (H.A _).read_syn]
  · rw [ite_eq_right he, ite_eq_right he, map_zero]

namespace Roots
variable {H} (B : H.Roots)

theorem a_target (j t : ℕ) :
    B.a j (H.target t) = if slot j 0 = t then 1 else 0 := by
  obtain ⟨⟨k, l⟩, rfl⟩ := schedule.stageVisit.symm.surjective t
  change B.a j (H.target (slot k l)) = if slot j 0 = slot k l then 1 else 0
  cases l with
  | zero => simp [H.target_zero, B.on_root, slot_eq_iff]
  | succ l =>
    rw [H.target_succ, B.zero _ _ _ (H.A _).u_mem]
    simp [slot_eq_iff]

def residual (j : ℕ) : ℕ → RealLp p →L[ℝ] ℝ
  | 0 => B.a j
  | n+1 => (H.A (slot j n)).d⁻¹ • ((H.A (slot j n)).read - residual j n)

theorem residual_succ (j n : ℕ) (x : RealLp p) :
    B.residual j (n+1) x =
      ((H.A (slot j n)).read x - B.residual j n x) / (H.A (slot j n)).d := by
  rw [residual, _root_.smul_apply, _root_.sub_apply,
    smul_eq_mul, div_eq_inv_mul]

theorem residual_graph (j n t : ℕ) (b : Fin (H.size t) → ℝ) :
    B.residual j n (H.graph t b) = if slot j n = t then (H.A t).F.ell b else 0 := by
  induction n with
  | zero =>
    rw [residual, H.graph_apply, map_add, map_smul, B.zero _ t _ (LinearMap.mem_range_self _ _),
      B.a_target]
    split_ifs <;> simp
  | succ n ih =>
    rw [B.residual_succ, H.read_on_graph, ih, add_sub_cancel_left,
      mul_div_cancel_left₀ _ (H.A _).d_pos.ne']

def boundary (j n : ℕ) : RealLp p →L[ℝ] RealLp p :=
  (B.residual j n).smulRight (H.target (slot j n))

def increment (j n : ℕ) : RealLp p →L[ℝ] RealLp p :=
  B.boundary j n - B.boundary j (n+1)

def whole (m : ℕ) : RealLp p →L[ℝ] RealLp p :=
  ∑ s ∈ Finset.range m, ((H.A s).T + B.increment (schedule.stageVisit s).1 (schedule.stageVisit s).2)

theorem component_graph (s t : ℕ) (b : Fin (H.size t) → ℝ) :
    ((H.A s).T + B.increment (schedule.stageVisit s).1 (schedule.stageVisit s).2) (H.graph t b) =
      if s = t then H.graph t b else 0 := by
  obtain ⟨⟨j,n⟩, rfl⟩ := schedule.stageVisit.symm.surjective s
  rw [Equiv.apply_symm_apply]
  change ((H.A (slot j n)).T + B.increment j n) (H.graph t b) =
    if slot j n = t then H.graph t b else 0
  rw [_root_.add_apply, H.T_on_graph, increment, _root_.sub_apply]
  simp only [boundary, ContinuousLinearMap.smulRight_apply, B.residual_graph, H.target_succ]
  by_cases h : slot j n = t
  · subst t
    rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, H.graph_apply]
    abel
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, zero_smul]
    abel

theorem whole_apply (m t : ℕ) (b : Fin (H.size t) → ℝ) :
    B.whole m (H.graph t b) = if t < m then H.graph t b else 0 := by
  rw [whole, _root_.sum_apply]
  simp only [B.component_graph, Finset.sum_ite_eq', Finset.mem_range]

theorem whole_round (J : ℕ) (i : Fin (schedule.roundSize J)) (x : RealLp p) :
    B.whole (blockIndexEquiv schedule.roundSize_pos ⟨J, i⟩) x =
      ∑ s ∈ Finset.range (blockIndexEquiv schedule.roundSize_pos ⟨J, i⟩), (H.A s).T x +
      (∑ j ∈ Finset.range (J+1), B.a j x • root H.R j) -
       ∑ j ∈ Finset.range (J+1), B.boundary j (schedule.visitsBefore J i j) x := by
  rw [whole, Finset.sum_add_distrib, schedule.sum_before_round_cut B.increment J i,
    _root_.add_apply, _root_.sum_apply, _root_.sum_apply]
  have h (j n : ℕ) :
      (∑ l ∈ Finset.range n, B.increment j l) x = B.a j x • root H.R j - B.boundary j n x := by
    rw [show (∑ l ∈ Finset.range n, B.increment j l) = _ from
      Finset.sum_range_sub' (B.boundary j) n, _root_.sub_apply]
    simp only [boundary, ContinuousLinearMap.smulRight_apply, residual, H.target_zero]
  simp only [h, Finset.sum_sub_distrib, add_sub_assoc]

end Roots
end Run
end SCSUpdate.Ordinary
