module

public import Lean_Code.Update.SharpModelEmbed

@[expose] public section

/-!
# The multiscale comparison on the punctured axis

A common translation commutes with the ordinary convolution powers.
Translate the positive half of the punctured interval back by one, use the
same block estimates on each half, and restore the missing point.
-/

noncomputable section
set_option autoImplicit false
open Finset
open scoped InnerProductSpace
namespace SCSUpdate.SharpModel.Cycle
open SCSUpdate.Lattice SCSUpdate.Lattice.Kernel Scalar SCSUpdate.SharpModel.Dyadic

variable {Q n L s a : ℕ} [NeZero Q]

def wrap : Arr Q →ₗ[ℝ] Vec Q where
  toFun := vec
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem wrap_eq (x : Arr Q) : wrap x = vec x := rfl

theorem ordinary_comm (L a : ℕ) (x : Arr Q) :
    (ordinary Q L ^ a) (move 1 1 x) = move 1 1 ((ordinary Q L ^ a) x) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [ordinary_step, ordinary_step, ih, map_sub, avg_one_comm]

def defect (L a : ℕ) (x : Vec (2*n)) : Arr Q :=
  (ordinary Q L ^ a) (insertAt (punctured Q n) x) - insertAt (punctured Q n) x +
    insertAt (punctured Q n) (C L x)

theorem defect_split (hQ : 2*n < Q) (hL : 0 < L) (hd : L ∣ n) (hd' : L ∣ Q)
    (a : ℕ) (x : Vec (2*n)) :
    defect L a x =
      err L a (insertAt (compactPos Q n) (part true x)) +
        move 1 1 (err L a (insertAt (compactPos Q n) (part false x))) := by
  have hh (side : Bool) : proj L (insertAt (compactPos Q n) (part side x)) =
      insertAt (compactPos Q n) (part side (C L x)) := by
    rw [proj_insert hL (dvd_mul_of_dvd_right hd 2) hd' (compact_inj hQ)
      (compact_respects hQ hL hd hd'), part_proj hL hd]
  rw [defect, insert_split x, insert_split (C L x), map_add, ordinary_comm,
    err_apply, err_apply, hh, hh, map_add, map_sub]
  abel

def high (s a : ℕ) (H : ℕ → ℕ) (x : Arr Q) : Arr Q :=
  (s:ℝ)⁻¹ • ∑ i ∈ range s, (ordinary Q (H i) ^ a) x

theorem defect_mean {H : ℕ → ℕ} (A : Averages (Vec (2*n)) s)
    (hA : ∀ i < s, ∀ x, A.C i x = C (H i) x) (hs : 0 < s) (a : ℕ) (x : Vec (2*n)) :
    high s a H (insertAt (punctured Q n) x) - insertAt (punctured Q n) (A.V x) =
      (s:ℝ)⁻¹ • ∑ i ∈ range s, defect (H i) a x := by
  have hh : ∑ i ∈ range s, A.C i x = ∑ i ∈ range s, C (H i) x :=
    sum_congr rfl fun i hi => hA i (mem_range.mp hi) x
  rw [high, Averages.V, hh, map_sub, map_smul, map_sum]
  simp only [defect, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_add, smul_sub,
    inv_smul_smul₀ (by positivity : (s:ℝ) ≠ 0)]
  abel


theorem compare_high {H : ℕ → ℕ} (A : Averages (Vec (2*n)) s)
    (hA : ∀ i < s, ∀ x, A.C i x = C (H i) x) (hQ : 2*n < Q) (ha : 0 < a) (hs : 0 < s)
    {d : ℝ} (hd : 0 ≤ d) (hH : ∀ i < s, 0 < H i)
    (hdiv : ∀ i < s, H i ∣ n) (hdivQ : ∀ i < s, H i ∣ Q)
    (hgap : ∀ i j, i < j → j < s → 2 * H i ≤ H j ∧ (H i : ℝ) / H j ≤ d)
    (x : Vec (2*n)) :
    countNorm 2 (high s a H (insertAt (punctured Q n) x) - insertAt (punctured Q n) (A.V x)) ≤
      2 * Real.sqrt ((2^a + 2)^2 / (s:ℝ) + (2^a + 2) * modulus a d) * ‖x‖ := by
  let v (b : Bool) := insertAt (compactPos Q n) (part b x)
  let f (b : Bool) := (s:ℝ)⁻¹ • ∑ i ∈ range s, err (H i) a (v b)
  have he : high s a H (insertAt (punctured Q n) x) - insertAt (punctured Q n) (A.V x) =
      f true + move 1 1 (f false) := by
    rw [defect_mean A hA hs a x]
    unfold f v
    rw [map_smul, map_sum, ← smul_add, ← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun i hi => defect_split hQ (hH i (mem_range.mp hi))
      (hdiv i (mem_range.mp hi)) (hdivQ i (mem_range.mp hi)) a x
  have hb (b : Bool) : countNorm 2 (f b) ≤
      Real.sqrt ((2^a + 2)^2 / (s:ℝ) + (2^a + 2) * modulus a d) * ‖x‖ := by
    unfold f
    rw [← vec_norm, ← wrap_eq, map_smul, map_sum]
    simp only [wrap_eq]
    refine (average_error ha hs hd H hH hdivQ hgap (v b)).trans ?_
    unfold v
    rw [insert_norm (compact_inj hQ)]
    exact mul_le_mul_of_nonneg_left (part_norm b x) (Real.sqrt_nonneg _)
  rw [he]
  refine (countNorm_add_le (by norm_num) _ _).trans ?_
  rw [move_norm (by norm_num) (by simp)]
  linarith [hb true, hb false]

end SCSUpdate.SharpModel.Cycle
