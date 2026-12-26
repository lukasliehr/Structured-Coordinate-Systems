module

public import Lean_Code.Update.SharpScalarDefs
public import Lean_Code.Update.SharpModelCuts

@[expose] public section

/-!
# Comparing regular block means with cyclic translations

The cyclic order is represented by residues in the half-open interval
starting at zero. The block length divides the period.
-/
noncomputable section
set_option autoImplicit false
open Finset
open scoped InnerProductSpace
namespace SCSUpdate.SharpModel.Cycle
open SCSUpdate.Lattice SCSUpdate.Lattice.Kernel Scalar SCSUpdate.SharpModel.Dyadic

variable {Q L : ℕ} [NeZero Q]

def idx (Q : ℕ) [NeZero Q] : Fin Q ≃ ZMod Q :=
  ⟨fun i => (i.val : ZMod Q), fun j => ⟨j.val, j.val_lt⟩,
    fun i => Fin.ext (by simp [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt]),
    fun j => ZMod.natCast_zmod_val j⟩

@[simp] theorem idx_apply (i : Fin Q) : idx Q i = (i.val : ZMod Q) := rfl
@[simp] theorem idx_symm (j : ZMod Q) : ((idx Q).symm j).val = j.val := rfl
@[simp] theorem idx_val (i : Fin Q) : (idx Q i).val = i.val := by
  rw [← idx_symm, Equiv.symm_apply_apply]

def vec (x : Arr Q) : Vec Q := WithLp.toLp 2 fun i => x (idx Q i)

def arr (x : Vec Q) : Arr Q := fun i => x ((idx Q).symm i)

@[simp] theorem vec_apply (x : Arr Q) (i : Fin Q) : vec x i = x (idx Q i) := rfl
@[simp] theorem arr_apply (x : Vec Q) (i : ZMod Q) : arr x i = x ((idx Q).symm i) := rfl

@[simp] theorem vec_arr (x : Vec Q) : vec (arr x) = x := by
  apply PiLp.ext
  intro i
  simp only [vec_apply, arr_apply, Equiv.symm_apply_apply]

@[simp] theorem arr_vec (x : Arr Q) : arr (vec x) = x := by
  funext i
  simp only [arr_apply, vec_apply, Equiv.apply_symm_apply]

theorem vec_sub (x y : Arr Q) : vec (x-y) = vec x - vec y := rfl

theorem count_sq {I : Type} [Fintype I] (x : I → ℝ) :
    countNorm 2 x ^ 2 = ∑ i, (x i)^2 := by
  simpa only [Real.rpow_two, Real.norm_eq_abs, sq_abs] using
    countNorm_rpow (by norm_num : (0 : ℝ) < 2) x

theorem vec_norm (x : Arr Q) : ‖vec x‖ = countNorm 2 x := by
  apply (sq_eq_sq₀ (norm_nonneg _) (countNorm_nonneg _ _)).mp
  rw [PiLp.norm_sq_eq_of_L2, count_sq]
  simp only [vec_apply, Real.norm_eq_abs, sq_abs]
  exact Equiv.sum_comp (idx Q) (fun u => x u ^ 2)

def proj (L : ℕ) : Op (ZMod Q) (ZMod Q) where
  toFun x := arr (C L (vec x))
  map_add' x y := by
    funext j
    simp only [arr_apply, C_apply, vec_apply, Pi.add_apply, Finset.sum_add_distrib, mul_add]
  map_smul' t x := by
    funext j
    simp only [arr_apply, C_apply, vec_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
      RingHom.id_apply]
    ring

theorem proj_apply (x : Arr Q) (i : ZMod Q) : proj L x i =
    (L : ℝ)⁻¹ * ∑ j ∈ cell Q L (i.val / L), x (idx Q j) := rfl

theorem vec_proj (x : Arr Q) : vec (proj L x) = C L (vec x) := vec_arr (C L (vec x))

theorem proj_norm (hL : 0 < L) (hd : L ∣ Q) (x : Arr Q) :
    countNorm 2 (proj L x) ≤ countNorm 2 x := by
  let A := averages 1 Q (fun _ => L) (fun _ _ => hL) (fun _ _ => hd) (fun _ _ _ _ => dvd_refl _)
  rw [← vec_norm, ← vec_norm x, vec_proj]
  exact A.contraction (Nat.lt_succ_self 0) _

theorem proj_coord (x : Arr Q) {i j : ZMod Q} (h : i.val / L = j.val / L) :
    proj L x i = proj L x j := by rw [proj_apply, proj_apply, h]

omit [NeZero Q] in
theorem move_apply_one (i : ℤ) (x : Arr Q) (j : ZMod Q) :
    move 1 i x j = x (j-i) := by simp [move_apply]

theorem coarse_error_coord (hL : 0 < L) (hd : L ∣ Q) (x : Arr Q) (i : ZMod Q) :
    (proj L x i - x i)^2 ≤ (L : ℝ)⁻¹ *
      ∑ a ∈ Ico (-(L:ℤ)) L, (move 1 a x i - x i)^2 := by
  let S := cell Q L (i.val / L)
  have hc : S.card = L := cell_card_at hL hd ((idx Q).symm i)
  have he : proj L x i - x i =
      (L : ℝ)⁻¹ * ∑ j ∈ S, (x (idx Q j) - x i) := by
    rw [sum_sub_distrib, sum_const, hc, nsmul_eq_mul, mul_sub,
      inv_mul_cancel_left₀ (by positivity : (L : ℝ) ≠ 0)]
    rfl
  have hh := sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun j => x (idx Q j) - x i)
  simp only [one_mul, one_pow, sum_const, hc, nsmul_eq_mul, mul_one] at hh
  rw [he, mul_pow]
  refine (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans ?_
  rw [sq (L : ℝ)⁻¹, mul_assoc, inv_mul_cancel_left₀ (by positivity : (L : ℝ) ≠ 0)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  let a (j : Fin Q) := (i.val : ℤ) - j.val
  have ha : Set.InjOn a (S : Set (Fin Q)) := by
    intro j _ k _ he
    unfold a at he
    omega
  have hsub : S.image a ⊆ Ico (-(L:ℤ)) L := by
    intro d hd'
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hd'
    have h₁ := (cell_bounds hL).mp hj
    have h₂ : i.val / L * L ≤ i.val ∧ i.val < i.val / L * L + L :=
      (cell_bounds hL).mp (show (idx Q).symm i ∈ S from mem_cell.mpr rfl)
    rw [mem_Ico]
    unfold a
    omega
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _))
  rw [sum_image ha]
  exact sum_le_sum fun j _ => by simp [a, move_apply_one]


theorem coarse_error (hL : 0 < L) (hd : L ∣ Q) (x : Arr Q) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ a : ℤ, |(a:ℝ)| ≤ L → countNorm 2 (move 1 a x - x) ≤ D) :
    countNorm 2 (proj L x - x) ≤ 2 * D := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [count_sq]
  simp only [Pi.sub_apply]
  refine (sum_le_sum (fun i _ => coarse_error_coord hL hd x i)).trans ?_
  rw [← mul_sum, sum_comm]
  have he (a : ℤ) (ha : a ∈ Ico (-(L:ℤ)) L) :
      ∑ i, (move 1 a x i - x i)^2 ≤ D^2 := by
    have hu : |(a : ℝ)| ≤ L := by
      exact_mod_cast (show |a| ≤ (L : ℤ) from abs_le.mpr
        ⟨(mem_Ico.mp ha).1, (mem_Ico.mp ha).2.le⟩)
    simpa only [count_sq, Pi.sub_apply] using pow_le_pow_left₀ (countNorm_nonneg _ _) (h a hu) 2
  refine (mul_le_mul_of_nonneg_left (sum_le_card_nsmul _ _ _ he) (by positivity)).trans ?_
  rw [Int.card_Ico, show ((L:ℤ) - -L).toNat = 2*L by omega,
    nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  field_simp
  nlinarith [sq_nonneg D]

end SCSUpdate.SharpModel.Cycle
