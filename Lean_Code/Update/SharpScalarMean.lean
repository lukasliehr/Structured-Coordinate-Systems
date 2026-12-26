module

public import Lean_Code.Update.SharpScalarProfile

@[expose] public section

/-! Block control of the alternating average on a cyclic group. -/
noncomputable section
namespace SCSUpdate.SharpModel.Scalar
open SCSUpdate.Lattice
open SCSUpdate.Lattice.Kernel
open Finset
open scoped InnerProductSpace
variable {Q H A : ℕ} [NeZero Q]

def vec (x : Arr Q) : Dyadic.Vec Q := WithLp.toLp 2 fun i : Fin Q => x i.val

theorem finite_sum (x : Arr Q) : ∑ i : Fin Q, x i.val = ∑ z, x z := by
  let e : Fin Q ≃ ZMod Q :=
    ⟨fun i => (i.val:ZMod Q), fun z => ⟨z.val,z.val_lt⟩,
      fun i => Fin.ext (by simp [ZMod.val_natCast,Nat.mod_eq_of_lt i.isLt]),
      fun z => ZMod.natCast_zmod_val z⟩
  exact Equiv.sum_comp e x

theorem norm_vec (x : Arr Q) : ‖vec x‖ = countNorm 2 x := by
  rw [EuclideanSpace.norm_eq, countNorm, ← one_div, ← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two,vec,WithLp.ofLp_toLp]
  rw [finite_sum (fun z => ‖x z‖ ^ 2)]

omit [NeZero Q] in
theorem norm_vec' (x : Dyadic.Vec Q) : ‖x‖ = countNorm 2 (fun i => x i) := by
  rw [EuclideanSpace.norm_eq, countNorm, ← one_div, ← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two]

theorem dot (x y : Arr Q) : ⟪vec x,vec y⟫_ℝ = ∑ z, y z * x z := by
  simp only [PiLp.inner_apply,Real.inner_apply,vec]
  simpa only [mul_comm] using finite_sum (fun z => y z*x z)

def reflect (x : Arr Q) : Arr Q := fun t => x (-t)

theorem reflect_norm (x : Arr Q) : countNorm 2 (reflect x) = countNorm 2 x :=
  countNorm_reindex 2 (Equiv.neg _) x

def adj (H : ℕ) (x : Arr Q) := reflect (avg 1 H (reflect x))

theorem adj_norm (hH : 0 < H) (x : Arr Q) : countNorm 2 (adj H x) ≤ countNorm 2 x := by
  rw [adj,reflect_norm]
  exact (avg_norm (by norm_num) (by simp : |(1:ℝ)| = 1) hH _).trans_eq (reflect_norm x)

theorem adj_move (hH : 0 < H) (x : Arr Q) (t : ℤ) :
    countNorm 2 (move 1 t (adj H x) - adj H x) ≤
      |(t:ℝ)| * (H:ℝ)⁻¹ * countNorm 2 x := by
  have he : move 1 t (adj H x) - adj H x =
      reflect (move 1 (-t) (avg 1 H (reflect x)) - avg 1 H (reflect x)) := by
    ext z
    simp only [Pi.sub_apply,reflect,adj,move_apply,one_zpow,one_mul,Int.cast_neg]
    rw [neg_sub']
  rw [he,reflect_norm]
  simpa only [Int.cast_neg,abs_neg,reflect_norm] using
    avg_move (by norm_num : (1:ℝ) ≤ 2) (by simp : |(1:ℝ)| = 1) hH (reflect x) (-t)

theorem adjoint (H : ℕ) (x y : Arr Q) :
    ⟪vec (avg 1 H x),vec y⟫_ℝ = ⟪vec x,vec (adj H y)⟫_ℝ := by
  rw [dot,dot]
  have he (z : ZMod Q) : adj H y z = (2 * (H:ℝ))⁻¹ *
      ∑ i ∈ range (2*H), y (z+offset Q H i) := by
    simp only [adj,reflect,mean_apply, neg_sub]
    simp [add_comm]
  simp only [he,mean_apply,Finset.mul_sum,Finset.sum_mul]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Equiv.sum_comp (Equiv.subRight (offset Q H i))
    (fun z => (2 * (H:ℝ))⁻¹ * y (z+offset Q H i)*x z)]
  apply Finset.sum_congr rfl
  intro z _
  change _ = _ * y (z-offset Q H i+offset Q H i) * x (z-offset Q H i)
  rw [sub_add_cancel]
  ring

omit [NeZero Q] in
private theorem cell_sum_le (hA : 0 < A) (f : Arr Q) (i : Fin Q) :
    ∑ j ∈ Dyadic.cell Q A (i.val/A), |f i.val-f j.val| ≤
      ∑ k ∈ range (2*A), |f i.val-f ((i.val:ZMod Q)-offset Q A k)| := by
  let S := Dyadic.cell Q A (i.val/A)
  let k (j : Fin Q) := i.val + A - j.val
  have hb (j) (hj : j ∈ S) : j.val ≤ i.val+A ∧ k j < 2*A := by
    have hu := (Dyadic.cell_bounds hA).mp hj
    have hv := (Dyadic.cell_bounds hA (u := i.val/A) (i := i)).mp (Dyadic.mem_cell.mpr rfl)
    unfold k
    omega
  have hi : Set.InjOn k (S : Set (Fin Q)) := by
    intro x hx y hy he
    have h1 := (hb x hx).1
    have h2 := (hb y hy).1
    unfold k at he
    exact Fin.ext (by omega)
  have he (j) (hj : j ∈ S) : (i.val:ZMod Q)-offset Q A (k j) = j.val := by
    rw [offset,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,show k j = _ from rfl,
      Nat.cast_sub (hb j hj).1,Nat.cast_add]
    abel
  have hs : S.image k ⊆ range (2*A) := by
    rintro u hu
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hu
    exact Finset.mem_range.mpr (hb _ hj).2
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => abs_nonneg _))
  rw [sum_image hi]
  exact Finset.sum_le_sum fun j hj => by rw [he _ hj]

omit [NeZero Q] in
theorem cell_error (hA : 0 < A) (hd : A ∣ Q) (f : Arr Q) (i : Fin Q) :
    |vec f i-Dyadic.C A (vec f) i| ≤
      (A:ℝ)⁻¹ * ∑ k ∈ range (2*A), |f i.val-f ((i.val:ZMod Q)-offset Q A k)| := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (cell_sum_le hA f i) (by positivity))
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (Finset.abs_sum_le_sum_abs (fun j : Fin Q => f i.val - f j.val) _) (by positivity))
  rw [← abs_of_pos (by positivity : 0 < (A:ℝ)⁻¹),← abs_mul, sum_sub_distrib,
    sum_const,Dyadic.cell_card_at hA hd,nsmul_eq_mul,mul_sub,inv_mul_cancel_left₀ (by positivity)]
  exact le_rfl


theorem adj_block (hH : 0 < H) (hA : 0 < A) (hd : A ∣ Q) (y : Arr Q) :
    ‖vec (adj (2*H) y) - Dyadic.C A (vec (adj (2*H) y))‖ ≤
      ((A:ℝ)/H) * countNorm 2 y := by
  let f := adj (2*H) y
  let df (k : ℕ) (z : ZMod Q) := |f z - f (z-offset Q A k)|
  let g : Arr Q := (A:ℝ)⁻¹ • ∑ k ∈ range (2*A), df k
  have hh : ‖vec f - Dyadic.C A (vec f)‖ ≤ countNorm 2 g := by
    rw [norm_vec',← norm_vec g,norm_vec']
    apply countNorm_mono (by norm_num)
    intro i
    rw [PiLp.sub_apply,Real.norm_eq_abs]
    apply (cell_error hA hd f i).trans
    change _ ≤ ‖g i.val‖
    simp only [g,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,df]
    exact le_abs_self _
  apply hh.trans
  have hdf (k) (hk : k ∈ range (2*A)) :
      countNorm 2 (df k) ≤ (A:ℝ) * (2*(H:ℝ))⁻¹ * countNorm 2 y := by
    have he : countNorm 2 (df k) =
        countNorm 2 (move 1 ((k:ℤ)-A) f - f) := by
      unfold countNorm
      simp only [df,offset,Pi.sub_apply,move_apply,one_zpow,one_mul,Real.norm_eq_abs,abs_abs]
      congr 1
      exact Finset.sum_congr rfl fun z _ => by rw [abs_sub_comm]
    rw [he]
    apply (adj_move (show 0 < 2*H by omega) y _).trans
    push_cast
    apply mul_le_mul_of_nonneg_right _ (countNorm_nonneg _ _)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [mem_range] at hk
    exact_mod_cast (show |(k:ℤ)-A| ≤ (A:ℤ) by rw [abs_le]; omega)
  rw [show g = _ from rfl,countNorm_smul (by norm_num),Real.norm_of_nonneg (by positivity)]
  have hs := (countNorm_sum_le (by norm_num : (1:ℝ) ≤ 2) (range (2*A)) df).trans
    (Finset.sum_le_card_nsmul _ _ _ hdf)
  apply (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (A:ℝ)⁻¹)).trans_eq
  rw [nsmul_eq_mul,card_range,Nat.cast_mul,Nat.cast_ofNat]
  field_simp

theorem mean_block (hH : 0 < H) (hA : 0 < A) (hd : A ∣ Q) (x : Arr Q) :
    countNorm 2 (avg 1 (2*H) x) ≤
      ‖Dyadic.C A (vec x)‖ + ((A:ℝ)/H) * countNorm 2 x := by
  let y := avg 1 (2*H) x
  let z := adj (2*H) y
  have he : countNorm 2 y ^ 2 = ⟪Dyadic.C A (vec x),vec z⟫_ℝ +
      ⟪vec x,vec z - Dyadic.C A (vec z)⟫_ℝ := by
    rw [Dyadic.C_symm,inner_sub_right,add_sub_cancel,← norm_vec,← real_inner_self_eq_norm_sq]
    exact adjoint (2*H) x y
  have h1 := (real_inner_le_norm (Dyadic.C A (vec x)) (vec z)).trans
    (mul_le_mul_of_nonneg_left ((norm_vec z).trans_le (adj_norm (by omega) y)) (norm_nonneg _))
  have h2 := (real_inner_le_norm (vec x) (vec z - Dyadic.C A (vec z))).trans
    (mul_le_mul_of_nonneg_left (adj_block hH hA hd y) (norm_nonneg _))
  rw [norm_vec] at h2
  rcases (countNorm_nonneg 2 y).eq_or_lt with hz | hz
  · change countNorm 2 y ≤ _
    rw [← hz]
    exact add_nonneg (norm_nonneg _) (mul_nonneg (by positivity) (countNorm_nonneg _ _))
  apply le_of_mul_le_mul_right _ hz
  rw [← sq,he]
  exact (add_le_add h1 h2).trans_eq (by ring)

def alternate (x : Arr Q) : Arr Q := fun t => χ t * x t

theorem alternate_norm (x : Arr Q) : countNorm 2 (alternate x) = countNorm 2 x := by
  simp only [alternate,countNorm,Real.norm_eq_abs,abs_mul,χ_abs,one_mul]

omit [NeZero Q] in
theorem alternate_avg (hE : Even Q) (x : Arr Q) (H : ℕ) :
    alternate (avg (-1) H x) = avg 1 H (alternate x) := by
  ext z
  rw [alternate,avg_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,mean_apply,
    mul_left_comm,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have he : χ z = χ (z-offset Q H i) * χ (offset Q H i) := by
    rw [← χ_add hE,sub_add_cancel]
  rw [he,move_apply,← χ_cast hE]
  change χ (z-offset Q H i) * χ (offset Q H i) * (χ (offset Q H i) * x (z-offset Q H i)) =
    χ (z-offset Q H i) * x (z-offset Q H i)
  rw [mul_assoc, ← mul_assoc (χ (offset Q H i)),χ_inv,one_mul]

theorem alternating_bound (hE : Even Q) (hH : 0 < H) (hA : 0 < A) (hd : A ∣ Q) (x : Arr Q) :
    countNorm 2 (avg (-1) (2*H) x) ≤
      ‖Dyadic.C A (modulated x)‖ + ((A:ℝ)/H)*countNorm 2 x := by
  rw [← alternate_norm,alternate_avg hE]
  have h := mean_block hH hA hd (alternate x)
  rw [alternate_norm] at h
  exact h

end SCSUpdate.SharpModel.Scalar
