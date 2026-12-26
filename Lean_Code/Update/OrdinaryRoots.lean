module

public import Lean_Code.Update.OrdinaryHistory

@[expose] public section

/-! The kernel root sequence and the uniformly bounded component maps. -/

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

theorem T_on (s t : ℕ) {y : RealLp p} (hy : y ∈ space (H.A t).F) :
    (H.A s).T y = if s = t then y else 0 := by
  by_cases h : s = t
  · subst s; exact ((H.A t).fix y hy).trans (ite_eq_left rfl).symm
  rw [ite_eq_right h, (H.A s).localized.input, off_cut _ (H.shell_pairwise h)
    ((H.A t).supported hy), map_zero]

theorem T_zero (i s : ℕ) {f : RealLp p} (hf : f ∈ (H.R i).space) :
    (H.A s).T f = 0 := by
  by_cases h : i = s+1
  · rw [h, H.fresh] at hf
    exact (((H.A s).kernel f).mp hf).2
  have hd : Disjoint (H.R (s+1)).set (H.R i).set := H.pairwise (Ne.symm h)
  rw [H.fresh] at hd
  rw [(H.A s).localized.input, off_cut _ hd ((H.R i).supported hf), map_zero]

theorem T_root (s j : ℕ) : (H.A s).T (root H.R j) = 0 :=
  H.T_zero _ _ ((H.R _).basis _).property

theorem norm_root (j : ℕ) : ‖root H.R j‖ = 1 := (H.R _).norm_basis _

theorem cut_mem (i : ℕ) (f : RealLp p) (h : ∀ s, (H.A s).T f = 0) :
    cut (H.R i).set (H.R i).measurable f ∈ (H.R i).space := by
  cases i with
  | zero => rw [H.first_space]; exact history_cut_supported _ _ _
  | succ s =>
    rw [H.fresh, (H.A s).kernel, ← (H.A s).localized.input]
    exact ⟨history_cut_supported _ _ _, h s⟩

theorem T_sum_bound (hC : 0 ≤ C) (k : ℕ → ℕ) (hk : Function.Injective k)
    (n : ℕ) (f : RealLp p) :
    ‖∑ j ∈ Finset.range n, (H.A (k j)).T f‖ ≤ C * ‖f‖ := by
  have hb := (disjoint_operator_sum (Finset.range n) (fun j => (H.A (k j)).R.set)
    (fun j => (H.A (k j)).R.measurable) (fun _ _ hij => H.shell_pairwise fun h => hij (hk h))
    (fun j => (H.A (k j)).T) (fun j => (H.A (k j)).localized)
    C hC (fun j => (H.A (k j)).bound)).2
  rw [← _root_.sum_apply]
  exact ((∑ j ∈ Finset.range n, (H.A (k j)).T).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right hb (norm_nonneg _))

/-- The constants depend only on the common finite family bound. -/
def rootBound (C : ℝ) : ℝ := stageRegionBasisBound C * (1+C)

structure Roots where
  a : ℕ → RealLp p →L[ℝ] ℝ
  on_root : ∀ i j, a i (root H.R j) = if i = j then 1 else 0
  zero : ∀ i s y, y ∈ space (H.A s).F → a i y = 0
  pre : ∀ n f, ‖∑ j ∈ Finset.range n, a j f • root H.R j‖ ≤ rootBound C * ‖f‖
  total : ∀ W : Submodule ℝ (RealLp p), IsClosed (W : Set (RealLp p)) →
    (∀ i, root H.R i ∈ W) → (∀ s, space (H.A s).F ≤ W) → ∀ f, f ∈ W

theorem exists_roots (hf : p ≠ ∞) (hC : 0 ≤ C) : Nonempty H.Roots := by
  obtain ⟨P, hP, hid, hleft, hright, hlim⟩ := exists_shellProjection hf
    (fun s => (H.A s).R.set) (fun s => (H.A s).R.measurable) H.shell_pairwise
    (fun s => (H.A s).T) (fun s => (H.A s).localized)
    (fun s f => (H.A s).fix _ ((H.A s).mem f)) hC (fun s => (H.A s).bound)
  let X := P.toLinearMap.ker
  have hX (i : ℕ) : (H.R i).space ≤ X := by
    intro f h
    have hz (s) := H.T_zero i s h
    have ht := hlim f
    simp only [hz, Finset.sum_const_zero] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  have hcut (i : ℕ) (f : X) : cut (H.R i).set (H.R i).measurable f.val ∈ (H.R i).space := by
    apply H.cut_mem
    intro s
    rw [← hleft s f.val, show P f.val = 0 from f.property, map_zero]
  let : CompleteSpace X := P.isClosed_ker.isComplete.completeSpace_coe
  obtain ⟨b, hb, hbnd⟩ := exists_interleavedRegionBasis H.R X hX hcut H.pairwise H.cover hf
  let L := (ContinuousLinearMap.id ℝ (RealLp p) - P).codRestrict X
    (fun f => show P (f - P f) = 0 by rw [map_sub, hid, sub_self])
  let a (j : ℕ) := (b.coord j).comp L
  have hroot (j : ℕ) : (b j).val = root H.R j := hb j
  have hvec (n : ℕ) (f : RealLp p) :
      ∑ j ∈ Finset.range n, a j f • root H.R j = (b.proj n (L f)).val := by
    rw [SchauderBasis.proj_apply, Submodule.coe_sum]
    simp only [Submodule.coe_smul_of_tower, hroot, a, ContinuousLinearMap.comp_apply]
  refine ⟨⟨a, ?_, ?_, ?_, ?_⟩⟩
  · intro i j
    have hj : L (root H.R j) = b j := by
      apply Subtype.ext
      change root H.R j - P (root H.R j) = (b j).val
      rw [← hroot, show P (b j).val = 0 from (b j).property, sub_zero]
    exact (congrArg (b.coord i) hj).trans (coord_apply_basis _ _ _)
  · intro i s y hy
    have he : L y = 0 := by
      apply Subtype.ext
      change y - P y = 0
      have hh := hright s y
      rw [(H.A s).fix y hy] at hh
      rw [hh, sub_self]
    change b.coord i (L y) = _
    rw [he, map_zero]
  · intro n f
    have hn : ‖L f‖ ≤ (1+C) * ‖f‖ := by
      rw [add_mul, one_mul]
      exact (norm_sub_le _ _).trans (add_le_add le_rfl ((P.le_opNorm f).trans
        (mul_le_mul_of_nonneg_right hP (norm_nonneg _))))
    rw [hvec, rootBound, mul_assoc]
    exact ((b.proj n).le_opNorm _).trans (mul_le_mul (hbnd n) hn (norm_nonneg _)
      ((norm_nonneg (b.proj n)).trans (hbnd n)))
  · intro W hW hw hy f
    have hpf : P f ∈ W := hW.mem_of_tendsto (hlim f)
      (Eventually.of_forall fun n => W.sum_mem fun i _ => hy i ((H.A i).mem f))
    have hlf : f - P f ∈ W := by
      have ht := (X.subtypeL.continuous.tendsto (L f)).comp (tendsto_expansion b (L f))
      apply hW.mem_of_tendsto ht
      refine Eventually.of_forall fun n => ?_
      change (∑ j ∈ Finset.range n, b.coord j (L f) • b j).val ∈ W
      rw [Submodule.coe_sum]
      exact W.sum_mem fun j _ => W.smul_mem _ ((hroot j).symm ▸ hw j)
    simpa using W.add_mem hlf hpf

end Run
end SCSUpdate.Ordinary
