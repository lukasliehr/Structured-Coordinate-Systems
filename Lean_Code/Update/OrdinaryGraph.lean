module

public import Lean_Code.Update.OrdinaryRoots

@[expose] public section

/-! Graph blocks. Restriction to the new shell recovers the supplied synthesis.
Successive targets have quotient norms increasing by a factor at least two,
so all targets belong to the closed reference span. -/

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

abbrev size (s : ℕ) := (H.A s).F.n
theorem hn (s : ℕ) : 0 < H.size s := (H.A s).F.hn

def graph (s : ℕ) : (Fin (H.size s) → ℝ) →ₗ[ℝ] RealLp p :=
  syn (H.A s).F + (H.A s).F.ell.smulRight (H.target s)

theorem graph_apply (s : ℕ) (b : Fin (H.size s) → ℝ) :
    H.graph s b = syn (H.A s).F b + (H.A s).F.ell b • H.target s := rfl

theorem cut_graph (s : ℕ) (b : Fin (H.size s) → ℝ) :
    cut (H.A s).R.set (H.A s).R.measurable (H.graph s b) = syn (H.A s).F b := by
  have hd : Disjoint (H.A s).R.set (window (H.r s)) := by
    rw [H.shell]
    exact disjoint_left.mpr fun _ h => h.2
  rw [graph_apply, PositiveBiorthogonal.cut_add,
    cut_eq_self _ _ _ ((H.A s).supported (LinearMap.mem_range_self _ _)),
    PositiveBiorthogonal.cut_smul, off_cut _ hd (H.target_supported s), smul_zero, add_zero]

theorem norm_syn_le (s : ℕ) (b : Fin (H.size s) → ℝ) :
    ‖syn (H.A s).F b‖ ≤ ‖H.graph s b‖ :=
  (congrArg norm (H.cut_graph s b)).symm.trans_le (cut_norm_le _ _ _)

theorem graph_inj (s : ℕ) : Function.Injective (H.graph s) := by
  intro b c h
  apply syn_inj
  rw [← H.cut_graph s b, ← H.cut_graph s c, h]

theorem local_cuts (hC : 0 ≤ C) (s k : ℕ) (_ : k ≤ H.size s) (b : Fin (H.size s) → ℝ) :
    ‖H.graph s (truncate k b)‖ ≤ ((1+C)*C) * ‖H.graph s b‖ := by
  let c := truncate k b
  have he := ((H.A s).estimate c).trans (mul_le_mul_of_nonneg_right (H.A s).upper (norm_nonneg _))
  have hcut : ‖syn (H.A s).F c‖ ≤ C * ‖H.graph s b‖ :=
    ((H.A s).cuts k b).trans (mul_le_mul_of_nonneg_left (H.norm_syn_le s b) hC)
  rw [graph_apply]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, H.norm_target, mul_one, Real.norm_eq_abs, mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hcut (by positivity : 0 ≤ 1 + C))
  rw [add_mul, one_mul]
  exact add_le_add le_rfl he

theorem graph_columns (s : ℕ) (b : Fin (H.size s) → ℝ) :
    ∑ i, b i • H.graph s (Pi.single i 1) = H.graph s b := by
  simp_rw [← map_smul, ← map_sum]
  congr 1
  funext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · simp
  · intro i _ h
    simp [h.symm]
  · simp

theorem target_zero (j : ℕ) : H.target (slot j 0) = root H.R j :=
  H.target_slot j 0

theorem target_succ (j n : ℕ) : H.target (slot j (n+1)) = (H.A (slot j n)).u :=
  H.target_slot j (n+1)

theorem target_mem (W : Submodule ℝ (RealLp p)) (hW : IsClosed (W : Set (RealLp p)))
    (hw : ∀ s b, H.graph s b ∈ W) (s : ℕ) : H.target s ∈ W := by
  let : IsClosed (W : Set (RealLp p)) := hW
  let d (s : ℕ) := ‖W.mkQ (H.target s)‖
  have hb : BddAbove (range d) :=
    ⟨1, by rintro _ ⟨i,rfl⟩; exact (Submodule.Quotient.norm_mk_le W _).trans_eq (H.norm_target i)⟩
  have hu (t : ℕ) : 2 * d t ≤ ⨆ i, d i := by
    have hz : W.mkQ (H.graph t (H.A t).v) = 0 := (Submodule.Quotient.mk_eq_zero W).mpr (hw _ _)
    rw [H.graph_apply, (H.A t).norming, map_add, map_smul, add_comm] at hz
    have h : (H.A t).d • W.mkQ (H.target t) = -W.mkQ (H.A t).u := eq_neg_of_add_eq_zero_left hz
    have he := congrArg norm h
    rw [norm_smul, Real.norm_of_nonneg (H.A t).d_pos.le, norm_neg] at he
    refine le_trans (mul_le_mul_of_nonneg_right (H.A t).lower (norm_nonneg _)) (he.trans_le ?_)
    obtain ⟨⟨j,n⟩, rfl⟩ := schedule.stageVisit.symm.surjective t
    change ‖W.mkQ (H.A (slot j n)).u‖ ≤ _
    rw [← H.target_succ]
    exact le_ciSup hb _
  have hle : (⨆ i, d i) ≤ (⨆ i, d i) / 2 :=
    ciSup_le fun i => by linarith [hu i]
  apply (Submodule.Quotient.mk_eq_zero W).mp
  change W.mkQ (H.target s) = 0
  apply norm_eq_zero.mp
  exact le_antisymm (show d s ≤ 0 by linarith [hu s]) (norm_nonneg _)

theorem dense (B : H.Roots) :
    Dense (Submodule.span ℝ (range (stageReferenceAtom H.hn H.graph)) : Set (RealLp p)) := by
  let V := Submodule.span ℝ (range (stageReferenceAtom H.hn H.graph))
  let W := V.topologicalClosure
  have hW : IsClosed (W : Set (RealLp p)) := V.isClosed_topologicalClosure
  have hw (s : ℕ) (b : Fin (H.size s) → ℝ) : H.graph s b ∈ W := by
    rw [← H.graph_columns]
    apply Submodule.le_topologicalClosure V
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem
    apply Submodule.subset_span
    exact ⟨blockIndexEquiv H.hn ⟨s,i⟩, stageReferenceAtom_apply_block H.hn H.graph s i⟩
  have ht := H.target_mem W hW hw
  have hroot (j : ℕ) : root H.R j ∈ W := by rw [← H.target_zero]; exact ht _
  have hspace (s) : space (H.A s).F ≤ W := by
    rintro _ ⟨b, rfl⟩
    have h := hw s b
    rw [H.graph_apply] at h
    exact (W.add_mem_iff_left (W.smul_mem _ (ht s))).mp h
  exact B.total W hW hroot hspace

end Run
end SCSUpdate.Ordinary
