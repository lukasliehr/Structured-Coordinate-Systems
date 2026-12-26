module

public import Lean_Code.ShowcaseProofs.C.RunReferenceData
public import Lean_Code.ShowcaseProofs.C.RunRows

@[expose] public section

/-! Finite chronological sums, grouped by the roots of their visits. -/

noncomputable section

open Finset
open scoped ENNReal

namespace ShowcaseProofs

variable {M : Type*} [AddCommMonoid M]

theorem sum_blockOffset {size : ℕ → ℕ} (hs : ∀ t, 0 < size t) (f : ℕ → M) (t : ℕ) :
    ∑ m ∈ range (blockOffset size t), f m =
      ∑ s ∈ range t, ∑ i : Fin (size s), f (blockIndexEquiv hs ⟨s, i⟩) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [blockOffset_succ, sum_range_add, ih, sum_range_succ]
    congr 1
    exact (Fin.sum_univ_eq_sum_range (fun m => f (blockOffset size t + m)) (size t)).symm

namespace SignedRun

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {κ : ℝ} (R : SignedRun p κ)

theorem packetIndex_zero (i : Fin (R.blockSize 0)) : R.packetIndex ⟨0, i⟩ = 0 := by
  change blockOffset R.blockSize 0 + i.val = 0
  have hi : i.val < 1 := i.isLt
  simp only [blockOffset_zero, zero_add]
  omega

theorem sum_before_packet (f : ℕ → M) (t : ℕ) :
    ∑ m ∈ range (blockOffset R.blockSize (t + 1)), f m =
      f 0 + ∑ s ∈ range t, ∑ i : Fin (R.blockSize (s + 1)), f (R.packetIndex ⟨s + 1, i⟩) := by
  rw [sum_blockOffset R.blockSize_pos, sum_range_succ']
  rw [add_comm]
  congr 1
  have hi : (univ : Finset (Fin (R.blockSize 0))).card = 1 := by rw [card_univ, Fintype.card_fin, R.blockSize_zero]
  simp only [show ∀ i, blockIndexEquiv R.blockSize_pos ⟨0, i⟩ = 0 from R.packetIndex_zero,
    sum_const, hi, one_nsmul]

theorem sum_inside_packet (f : ℕ → M) (t : ℕ) (k : Fin (R.blockSize (t + 1))) :
    ∑ m ∈ range (R.packetIndex ⟨t + 1, k⟩), f m =
      f 0 + (∑ s ∈ range t, ∑ i : Fin (R.blockSize (s + 1)), f (R.packetIndex ⟨s + 1, i⟩)) +
        ∑ i : Fin (R.blockSize (t + 1)), if i.val < k.val then f (R.packetIndex ⟨t + 1, i⟩) else 0 := by
  change (∑ m ∈ range (blockOffset R.blockSize (t + 1) + k.val), f m) = _
  rw [sum_range_add, R.sum_before_packet]
  congr 1
  change (∑ m ∈ range k.val, f (blockOffset R.blockSize (t + 1) + m)) =
    ∑ i : Fin (R.blockSize (t + 1)), if i.val < k.val then f (blockOffset R.blockSize (t + 1) + i.val) else 0
  rw [Fin.sum_univ_eq_sum_range
    (fun m : ℕ => if m < k.val then f (blockOffset R.blockSize (t + 1) + m) else 0),
    ← sum_filter]
  congr 1
  ext i
  simp only [mem_filter, mem_range]
  omega

end SignedRun

namespace VisitDepths

variable {β : ℝ} (D : VisitDepths β)

theorem visitsBefore_eq_zero_of_lt {J i j : ℕ} (h : J < j) : D.visitsBefore J i j = 0 := by
  unfold visitsBefore
  split_ifs <;> omega

theorem sum_before_round_cut (g : ℕ → ℕ → M) (J : ℕ) (i : Fin (D.roundSize J)) :
    ∑ t ∈ range (blockIndexEquiv D.roundSize_pos ⟨J, i⟩),
      g (D.stageVisit t).1 (D.stageVisit t).2 =
      ∑ j ∈ range (J + 1), ∑ n ∈ range (D.visitsBefore J i j), g j n := by
  classical
  let e : ℕ × ℕ ≃ (Σ _ : ℕ, ℕ) := (Equiv.sigmaEquivProd _ _).symm
  rw [sum_sigma']
  refine sum_nbij' (e ∘ D.stageVisit) (D.stageVisit.symm ∘ e.symm) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    let v := D.stageVisit t
    have hstage : D.stageVisit.symm (v.1, v.2) = t := D.stageVisit.symm_apply_apply _
    have hn := (D.stageIndex_lt_round_cutoff_iff J i v.1 v.2).mp
      (hstage ▸ Finset.mem_range.mp ht)
    have hj : v.1 < J + 1 := by
      by_contra! h
      rw [D.visitsBefore_eq_zero_of_lt (by omega : J < v.1)] at hn
      omega
    exact mem_sigma.mpr ⟨Finset.mem_range.mpr hj, Finset.mem_range.mpr hn⟩
  · intro v hv
    exact Finset.mem_range.mpr ((D.stageIndex_lt_round_cutoff_iff J i v.1 v.2).mpr
      (Finset.mem_range.mp (mem_sigma.mp hv).2))
  · intro t _
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
  · intro v _
    simp only [Function.comp_apply, Equiv.apply_symm_apply]
  · intro t _
    rfl

end VisitDepths

end ShowcaseProofs
