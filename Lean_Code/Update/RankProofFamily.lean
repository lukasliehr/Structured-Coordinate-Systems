module

public import Lean_Code.Update.RankProofDichotomy

@[expose] public section

/-! Simultaneous comparisons with finitely many columns. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
namespace SCSUpdate.RankProof
variable {𝕜 : Type} [RCLike 𝕜] {p : ℝ≥0∞} {ι : Type}

def loop (x : L 𝕜 p) (w : ι → L 𝕜 p) : List ι → L 𝕜 p
  | [] => x
  | i::s => trim (loop x w s) (w i)

private theorem loop_ae (x : L 𝕜 p) (w : ι → L 𝕜 p) (s : List ι) :
    ∀ᵐ t : ℝ, ‖loop x w s t‖ = max (‖x t‖ - (s.map (fun i => ‖w i t‖)).sum) 0 := by
  induction s with
  | nil => simp [loop]
  | cons i s ih =>
    filter_upwards [ih, trim_ae (loop x w s) (w i)] with t ht he
    rw [loop, he, clip_norm, ht, List.map_cons, List.sum_cons]
    rw [← max_sub_sub_right, max_assoc, max_eq_right (sub_nonpos.mpr (norm_nonneg _)),
      add_comm, sub_add_eq_sub_sub]

variable [Fintype ι]

def piece (x : L 𝕜 p) (w : ι → L 𝕜 p) : L 𝕜 p := loop x w Finset.univ.toList

theorem piece_ae (x : L 𝕜 p) (w : ι → L 𝕜 p) :
    ∀ᵐ t : ℝ, ‖piece x w t‖ = max (‖x t‖ - ∑ i, ‖w i t‖) 0 := by
  classical
  filter_upwards [loop_ae x w Finset.univ.toList] with t ht
  rwa [← List.sum_toFinset _ (Finset.nodup_toList _), Finset.toList_toFinset] at ht

theorem piece_le (x : L 𝕜 p) (w : ι → L 𝕜 p) :
    ∀ᵐ t : ℝ, ‖piece x w t‖ ≤ ‖x t‖ := by
  filter_upwards [piece_ae x w] with t ht
  rw [ht]
  exact max_le (sub_le_self _ (Finset.sum_nonneg fun _ _ => norm_nonneg _)) (norm_nonneg _)

theorem piece_gt (x : L 𝕜 p) (w : ι → L 𝕜 p) (i : ι) :
    ∀ᵐ t : ℝ, piece x w t ≠ 0 → ‖w i t‖ < ‖x t‖ := by
  filter_upwards [piece_ae x w] with t ht h
  have hh := norm_pos_iff.mpr h
  rw [ht, lt_max_iff] at hh
  exact (Finset.single_le_sum (f := fun j => ‖w j t‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ i)).trans_lt (sub_pos.mp (hh.resolve_right (lt_irrefl _)))

variable [Fact (1 ≤ p)] {l : Filter ℕ}

theorem piece_mem {Q : ℕ → L 𝕜 p →L[𝕜] L 𝕜 p} (h : AsymBound l Q) (hp : Interior p)
    {x : L 𝕜 p} {w : ι → L 𝕜 p} (hx : x ∈ fixed l Q) (hw : ∀ i, w i ∈ fixed l Q) :
    piece x w ∈ fixed l Q := by
  unfold piece
  induction (Finset.univ : Finset ι).toList with
  | nil => exact hx
  | cons i s ih => exact trim_mem h hp ih (hw i)

theorem piece_tendsto {x : ℕ → L 𝕜 p} {w : ℕ → ι → L 𝕜 p}
    {y : L 𝕜 p} {v : ι → L 𝕜 p} (hx : Tendsto x l (𝓝 y))
    (hw : ∀ i, Tendsto (fun n => w n i) l (𝓝 (v i))) :
    Tendsto (fun n => piece (x n) (w n)) l (𝓝 (piece y v)) := by
  unfold piece
  induction (Finset.univ : Finset ι).toList with
  | nil => exact hx
  | cons i s ih => exact trim_tendsto ih (hw i)

theorem shift_piece (a : ℝ) (x : L 𝕜 p) (w : ι → L 𝕜 p) :
    shift a (piece x w) = piece (shift a x) (fun i => shift a (w i)) := by
  unfold piece
  induction (Finset.univ : Finset ι).toList with
  | nil => rfl
  | cons i s ih => rw [loop, shift_trim, ih, loop]

omit [Fact (1 ≤ p)] in
theorem piece_apart {x : L 𝕜 p} {w : ι → L 𝕜 p} (h : ∀ i, Apart x (w i)) :
    ‖piece x w‖ = ‖x‖ := by
  apply le_antisymm (Lp.norm_le_norm_of_ae_le (piece_le x w))
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [piece_ae x w, ae_all_iff.mpr h] with t ht ha
  by_cases hx : x t = 0
  · rw [hx, norm_zero]; exact norm_nonneg _
  rw [ht, Finset.sum_eq_zero (fun i _ => by rw [(ha i).resolve_left hx, norm_zero]), sub_zero]
  exact le_max_left _ _

omit [Fact (1 ≤ p)] in
theorem piece_single {x : L 𝕜 p} {w : ι → L 𝕜 p} (k : ι) (h : ∀ i, i ≠ k → Apart x (w i)) :
    ‖trim x (w k)‖ ≤ ‖piece x w‖ := by
  apply Lp.norm_le_norm_of_ae_le
  have ha : ∀ᵐ t, ∀ i, i ≠ k → x t = 0 ∨ w i t = 0 :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr (h i)
  filter_upwards [piece_ae x w, trim_ae x (w k), ha] with t ht hc hd
  rw [hc, clip_norm, ht]
  by_cases hx : x t = 0
  · simp [hx]
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _) (fun i _ hi => by
    rw [(hd i hi).resolve_left hx, norm_zero])]

/-- On the retained part, only the low-weight competitors can cost any mass. -/
theorem piece_cost {x z : L 𝕜 p} {w : ι → L 𝕜 p} (A : Finset ι)
    (hz : ∀ᵐ t, ‖z t‖ ≤ ‖x t‖) (h : ∀ i, i ∉ A → Apart z (w i)) :
    ‖z‖ ≤ ‖piece x w‖ + ∑ i ∈ A, ‖w i‖ := by
  classical
  let y := ∑ i ∈ A, mag (w i)
  have hy : ‖y‖ ≤ ∑ i ∈ A, ‖w i‖ := by
    simpa only [mag_norm] using norm_sum_le A (fun i => mag (w i))
  refine le_trans ?_ (add_le_add_right hy ‖piece x w‖)
  rw [← mag_norm (piece x w)]
  apply le_trans _ (norm_add_le _ _)
  apply Lp.norm_le_norm_of_ae_le
  have ha : ∀ᵐ t, ∀ i, i ∉ A → z t = 0 ∨ w i t = 0 :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr (h i)
  filter_upwards [piece_ae x w, mag_ae (piece x w), Lp.coeFn_add (mag (piece x w)) y,
    Lp.coeFn_fun_finsetSum A (fun i => mag (w i)), ae_all_iff.mpr (fun i => mag_ae (w i)),
    hz, ha] with t ht hm he hy' hmag hzt ha'
  by_cases h0 : z t = 0
  · simp [h0]
  have hs : ∑ i, ‖w i t‖ = ∑ i ∈ A, ‖w i t‖ := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    exact fun i _ hi => by rw [(ha' i hi).resolve_left h0, norm_zero]
  rw [he, Pi.add_apply, hm, ht, hs]
  change y t = _ at hy'
  rw [hy']
  simp only [hmag]
  apply le_trans _ (le_abs_self _)
  exact (sub_le_iff_le_add.mp ((sub_le_sub_right hzt _).trans (le_max_left _ _)))

end SCSUpdate.RankProof
