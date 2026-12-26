module

public import Lean_Code.Update.HilbertAssemblyBlocks

@[expose] public section

/-! Block corrections expressed as finite sums of rank-one coordinate maps.
A block is the difference of two prefixes. The resulting factor 2C is
included in the accuracy requested from the supplier. -/
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter StructuredBases ShowcaseProofs
open scoped ENNReal Topology
namespace SCSUpdate.Hilbert

variable {P : ℕ → Packet} {b : B ℝ 2}

def tolerance (ρ C : ℝ) (j : ℕ) := budget ρ j / (2 * C)

theorem tolerance_pos {ρ C : ℝ} (hρ : 0 < ρ) (hC : 0 < C) (j : ℕ) : 0 < tolerance ρ C j :=
  div_pos (budget_pos hρ _) (by positivity)

theorem extract_block (hb : ∀ j i, b (order P ⟨j,i⟩) = (P j).v i)
    {C : ℝ} (hC : ∀ n, ‖b.proj n‖ ≤ C) (j : ℕ) (x : X) :
    ‖(P j).mix (fun i => b.coord (order P ⟨j,i⟩) x)‖ ≤ 2 * C * ‖x‖ := by
  let m := blockOffset (sizes P) j
  have he : (P j).mix (fun i => b.coord (order P ⟨j,i⟩) x) =
      b.proj (m + (P j).n) x - b.proj m x := by
    rw [SchauderBasis.proj_apply, SchauderBasis.proj_apply, Finset.sum_range_add,
      add_sub_cancel_left, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ =>
      congrArg (fun z => b.coord (order P ⟨j,i⟩) x • z) (hb j i).symm
  have hu (k : ℕ) : ‖b.proj k x‖ ≤ C * ‖x‖ :=
    ((b.proj k).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))
  rw [he]
  exact (norm_sub_le _ _).trans ((add_le_add (hu _) (hu _)).trans_eq (by ring))

theorem block_edit (hb : ∀ j i, b (order P ⟨j,i⟩) = (P j).v i)
    {C ρ : ℝ} (hC : ∀ n, ‖b.proj n‖ ≤ C) (hρ : 0 < ρ) (u : X)
    (herr : ∀ j, (P j).Error u (tolerance ρ C j)) :
    ∃ D : Op, Stable b D ∧ ‖D‖ ≤ ρ / 2 ∧
      ∀ n, D (b n) = translateClass (shift P n) u - b n := by
  have hC₀ := zero_lt_one.trans_le ((one_le_norm_proj b one_pos).trans (hC 1))
  let v (k : ℕ) := translateClass (shift P k) u - b k
  let T (j : ℕ) : Op := ∑ i : Fin (P j).n,
    (b.coord (order P ⟨j,i⟩)).smulRight (v (order P ⟨j,i⟩))
  have hs (j : ℕ) : Stable b (T j) :=
    Stable.sum _ _ (fun i _ => Stable.atom b _ _)
  have hn (j : ℕ) : ‖T j‖ ≤ budget ρ j := by
    refine ContinuousLinearMap.opNorm_le_bound _ (budget_pos hρ j).le fun x => ?_
    let c (i : Fin (P j).n) := b.coord (order P ⟨j,i⟩) x
    have he : T j x = (∑ i, c i • translateClass ((P j).a i) u) - (P j).mix c := by
      unfold T
      rw [sum_apply]
      simp only [ContinuousLinearMap.smulRight_apply, v, smul_sub, Finset.sum_sub_distrib,
        shift_order, hb, c, Packet.mix]
    rw [he]
    calc
      _ ≤ tolerance ρ C j * ‖(P j).mix c‖ := herr j c
      _ ≤ tolerance ρ C j * (2 * C * ‖x‖) :=
        mul_le_mul_of_nonneg_left (extract_block hb hC j x) (tolerance_pos hρ hC₀ j).le
      _ = budget ρ j * ‖x‖ := by
        unfold tolerance
        rw [← mul_assoc, div_mul_cancel₀ _ (by positivity)]
  obtain ⟨hsum, hnorm, hstable⟩ := sum_edits hn hs
  refine ⟨_, hstable, hnorm, fun n => ?_⟩
  obtain ⟨⟨j,i⟩, rfl⟩ := (order P).surjective n
  let k := order P ⟨j,i⟩
  have hm := (ContinuousLinearMap.apply ℝ X (b k)).map_tsum hsum
  change (∑' t, T t) (b k) = ∑' t, T t (b k) at hm
  change (∑' t, T t) (b k) = v k
  rw [hm, tsum_eq_single j]
  · unfold T
    rw [sum_apply, Finset.sum_eq_single i]
    · simp [k, coord_apply_basis]
    · intro l _ hl
      have h : order P ⟨j,l⟩ ≠ k := fun he => hl (by
        have := (order P).injective he
        simpa using this)
      simp [coord_apply_basis, h]
    · simp
  · intro j' hj
    unfold T
    rw [sum_apply]
    apply Finset.sum_eq_zero
    intro l _
    have h : order P ⟨j',l⟩ ≠ k := fun he => hj (congrArg Sigma.fst ((order P).injective he))
    simp [coord_apply_basis, h]

end SCSUpdate.Hilbert
