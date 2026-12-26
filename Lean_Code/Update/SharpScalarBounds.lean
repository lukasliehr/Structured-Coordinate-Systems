module

public import Lean_Code.Update.SharpScalarAlgebra

@[expose] public section

/-! Uniform bounds for iterated cyclic differences. -/
noncomputable section
namespace SCSUpdate.SharpModel.Scalar
open SCSUpdate.Lattice
open SCSUpdate.Lattice.Kernel
open Finset
variable {Q H a : ℕ} [NeZero Q]

theorem conv_pow_bound {p : ℝ} (hp : 1 ≤ p) (hH : 0 < H) (a : ℕ) (x : Arr Q) :
    countNorm p ((conv (2*H) ^ a) x) ≤ 3^a * countNorm p x := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ',Module.End.mul_apply,pow_succ',mul_assoc]
    exact (conv_bound hp (by omega) _).trans (mul_le_mul_of_nonneg_left ih (by norm_num))

theorem raw_one (hH : 0 < H) : ∑ t, |raw Q H a t| ≤ 3^a := by
  have hh := conv_pow_bound (Q := Q) le_rfl hH a (Pi.single 0 1)
  simpa [raw, countNorm, Real.norm_eq_abs, Pi.single_apply,abs_ite] using hh

private theorem peak (hH : 0 < H) (hQ : 4*H < Q) {z : ZMod Q} (hz : z ≠ 0) :
    |coeff (2*H) z| ≤ (H:ℝ)⁻¹ := by
  by_cases hn : coeff (2*H) z = 0
  · rw [hn,abs_zero]; positivity
  obtain ⟨i,hi,rfl⟩ := mem_image.mp (coeff_mem (by omega) z hn)
  have hh : 2*(2*H) < Q := by omega
  rw [coeff,conv_apply,Pi.add_apply,Pi.sub_apply,Pi.single_eq_of_ne hz,
    avg_unit hh _ hi,avg_unit hh _ hi,one_zpow,mul_one,zero_sub]
  apply (abs_add_le _ _).trans
  rw [abs_neg,abs_mul,abs_zpow, abs_neg,abs_one, one_zpow, mul_one,
    abs_of_pos (by positivity : 0 < (2*(↑(2*H):ℝ))⁻¹)]
  push_cast
  field_simp
  norm_num

theorem raw_diff (hH : 0 < H) (hQ : 4*H < Q) (t : ZMod Q) :
    |raw Q H (a+1) t - raw Q H a t| ≤ 3^a * (H:ℝ)⁻¹ := by
  let f (z : ZMod Q) := raw Q H a z * coeff (2*H) (t-z)
  have he : f t = raw Q H a t := by
    unfold f
    rw [sub_self,coeff_zero (by omega) (by omega),mul_one]
  rw [raw_step,← he, ← Finset.sum_erase_eq_sub (Finset.mem_univ t)]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ z ∈ univ.erase t, |raw Q H a z| * (H:ℝ)⁻¹ := by
      apply Finset.sum_le_sum
      intro z hz
      have h := (mem_erase.mp hz).1
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (peak hH hQ (sub_ne_zero.mpr h.symm)) (abs_nonneg _)
    _ ≤ ∑ z, |raw Q H a z| * (H:ℝ)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => by positivity)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (raw_one hH) (by positivity)

theorem raw_peak (hH : 0 < H) (hQ : 4*H < Q) (t : ZMod Q) :
    |raw Q H a t - (Pi.single 0 1 : Arr Q) t| ≤ 4^a * (H:ℝ)⁻¹ := by
  induction a with
  | zero =>
    simp [raw]
  | succ a ih =>
    apply (abs_sub_le _ (raw Q H a t) _).trans
    apply (add_le_add (raw_diff hH hQ _) ih).trans
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [pow_succ]
    linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) (by norm_num : (3:ℝ) ≤ 4) a,
      (show 0 ≤ (4:ℝ)^a by positivity)]

theorem κ_peak (hE : Even Q) (hH : 0 < H) (hQ : 4*H < Q) {t : ZMod Q} (ht : t ≠ 0) :
    |κ Q H a t| ≤ 4^a * (H:ℝ)⁻¹ := by
  have ha := raw_anchor (a := a) hE hH hQ
  rw [κ, Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr (zero_lt_one.trans_le ha))]
  apply (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ ha)).trans
  simpa only [Pi.single_eq_of_ne ht,sub_zero] using raw_peak (a := a) hH hQ t

theorem κ_one (hE : Even Q) (hH : 0 < H) (hQ : 4*H < Q) : ∑ t, |κ Q H a t| ≤ 3^a := by
  have ha := raw_anchor (a := a) hE hH hQ
  simp only [κ,Pi.smul_apply,smul_eq_mul,abs_mul,← Finset.mul_sum,
    abs_of_pos (inv_pos.mpr (zero_lt_one.trans_le ha))]
  exact (mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ ha)).trans (raw_one hH)

theorem D_bound (a : ℕ) : 4^a * (3:ℝ)^a ≤ D a := by
  unfold D
  rw [pow_add,pow_mul,← mul_pow]
  apply le_trans (b := ((4:ℝ)^2)^a)
  · exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  exact le_mul_of_one_le_right (by positivity) (by norm_num)

theorem D_ge (a : ℕ) : 4^a ≤ D a :=
  (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3))).trans (D_bound a)

theorem κ_small (hE : Even Q) (hH : 0 < H) (hQ : 4*H < Q) :
    (∑ t ∈ univ.erase 0, κ Q H a t ^ 2) ≤ D a / H := by
  calc
    _ ≤ ∑ t ∈ univ.erase 0, (4^a * (H:ℝ)⁻¹) * |κ Q H a t| := by
      refine Finset.sum_le_sum fun t ht => ?_
      rw [← sq_abs, sq]
      exact mul_le_mul_of_nonneg_right (κ_peak hE hH hQ (mem_erase.mp ht).1) (abs_nonneg _)
    _ ≤ ∑ t, (4^a * (H:ℝ)⁻¹) * |κ Q H a t| :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => by positivity)
    _ ≤ 4^a * (H:ℝ)⁻¹ * 3^a := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (κ_one hE hH hQ) (by positivity)
    _ ≤ _ := by
      rw [mul_right_comm,div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (D_bound _) (by positivity)


theorem ordinary_apply (H : ℕ) (x : Arr Q) :
    ordinary Q H x = x - avg 1 (2 * H) x := rfl

theorem ordinary_pow_bound (hH : 0 < H) (a : ℕ) (x : Arr Q) :
    countNorm 2 ((ordinary Q H ^ a) x) ≤ 2^a * countNorm 2 x := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ',Module.End.mul_apply,pow_succ',mul_assoc,ordinary_apply]
    apply (countNorm_sub_le (by norm_num) _ _).trans
    conv_rhs => rw [two_mul]
    exact add_le_add ih ((avg_norm (by norm_num : (1:ℝ) ≤ 2) (by simp : |(1:ℝ)| = 1) (show 0 < 2*H by omega) ((ordinary Q H ^ a) x)).trans ih)

theorem ordinary_avg_comm (t : ℝ) (H a : ℕ) (x : Arr Q) :
    avg t (2*H) ((ordinary Q H ^ a) x) = (ordinary Q H ^ a) (avg t (2*H) x) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ',Module.End.mul_apply,Module.End.mul_apply,ordinary_apply,ordinary_apply,
      map_sub,avg_comm t 1,ih]

theorem raw_compare (hH : 0 < H) (a : ℕ) (x : Arr Q) :
    countNorm 2 ((conv (2*H) ^ a) x - (ordinary Q H ^ a) x) ≤
      4^a * countNorm 2 (avg (-1) (2*H) x) := by
  induction a with
  | zero => simp [countNorm_zero (by norm_num : (0:ℝ) < 2),countNorm_nonneg]
  | succ a ih =>
    let K : Op (ZMod Q) (ZMod Q) := conv (2*H)
    let V := ordinary Q H
    have hh : (K^(a+1)) x - (V^(a+1)) x =
        K ((K^a) x - (V^a) x) + (V^a) (avg (-1) (2*H) x) := by
      rw [pow_succ',pow_succ' V,Module.End.mul_apply,Module.End.mul_apply,map_sub]
      have he : K ((V^a) x) = V ((V^a) x) + (V^a) (avg (-1) (2*H) x) := by
        rw [show K = conv (N := Q) (2*H) from rfl,conv_apply,← ordinary_apply,ordinary_avg_comm]
      rw [he]
      abel
    rw [hh]
    apply (countNorm_add_le (by norm_num) _ _).trans
    have hu := (conv_bound (by norm_num : (1:ℝ) ≤ 2) (show 0 < 2*H by omega) _).trans
      (mul_le_mul_of_nonneg_left ih (by norm_num))
    apply (add_le_add hu (ordinary_pow_bound hH a (avg (-1) (2*H) x))).trans
    rw [← mul_assoc,← add_mul,pow_succ]
    have hpow := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (2:ℝ) ≤ 4) a
    exact mul_le_mul_of_nonneg_right (by linarith) (countNorm_nonneg _ _)

theorem κ_bound (hE : Even Q) (hH : 0 < H) (hQ : 4*H < Q) (a : ℕ) (x : Arr Q) :
    countNorm 2 (convolve (κ Q H a) x) ≤ 3^a * countNorm 2 x := by
  have ha := raw_anchor (a := a) hE hH hQ
  rw [κ_convolve,countNorm_smul (by norm_num),
    Real.norm_of_nonneg (inv_nonneg.mpr (zero_le_one.trans ha))]
  exact (mul_le_of_le_one_left (countNorm_nonneg _ _) (inv_le_one_of_one_le₀ ha)).trans
    (conv_pow_bound (by norm_num) hH _ _)

theorem κ_compare (hE : Even Q) (hH : 0 < H) (hQ : 4*H < Q) (a : ℕ) (x : Arr Q) :
    countNorm 2 (convolve (κ Q H a) x - (ordinary Q H ^ a) x) ≤
      D a * (countNorm 2 (avg (-1) (2*H) x) + (H:ℝ)⁻¹ * countNorm 2 x) := by
  let c := raw Q H a 0
  let y := (conv (2*H) ^ a) x
  have hc : 1 ≤ c := raw_anchor hE hH hQ
  have hh : |c⁻¹ - 1| ≤ 4^a * (H:ℝ)⁻¹ := by
    have h := raw_peak (a := a) hH hQ 0
    rw [Pi.single_eq_same] at h
    rw [show c⁻¹ - 1 = c⁻¹ * (1-c) by rw [mul_sub,mul_one,inv_mul_cancel₀ (by linarith)],
      abs_mul,abs_of_pos (inv_pos.mpr (zero_lt_one.trans_le hc)),abs_sub_comm]
    exact (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ hc)).trans h
  have he : convolve (κ Q H a) x - (ordinary Q H ^ a) x =
      (y - (ordinary Q H ^ a) x) + (c⁻¹-1) • y := by
    rw [κ_convolve,sub_smul,one_smul]
    change c⁻¹ • y - _ = _
    abel
  rw [he,mul_add]
  apply (countNorm_add_le (by norm_num) _ _).trans
  apply add_le_add
  · exact (raw_compare hH _ _).trans (mul_le_mul_of_nonneg_right (D_ge _) (countNorm_nonneg _ _))
  · rw [countNorm_smul (by norm_num),Real.norm_eq_abs]
    apply (mul_le_mul hh (conv_pow_bound (by norm_num) hH a x)
      (countNorm_nonneg _ _) (by positivity)).trans
    calc
      _ = 4^a * 3^a * ((H:ℝ)⁻¹ * countNorm 2 x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (D_bound _)
        (mul_nonneg (by positivity) (countNorm_nonneg _ _))

theorem kernel_bounds (hE : Even Q) (hH : 0 < H) (hQ : 4*H < Q) :
    KernelBounds Q H a (κ Q H a) := by
  have hh : 1 ≤ raw Q H a 0 := raw_anchor hE hH hQ
  refine ⟨?_,?_,?_,?_,κ_small hE hH hQ,?_,κ_bound hE hH hQ a,κ_compare hE hH hQ a⟩
  · rw [κ,Pi.smul_apply,smul_eq_mul,inv_mul_cancel₀ (by linarith)]
  · intro t
    rw [κ,Pi.smul_apply,Pi.smul_apply,raw_even hH hQ]
  · intro t
    rw [κ,Pi.smul_apply,smul_eq_mul,mul_left_comm]
    exact mul_nonneg (inv_nonneg.mpr (by linarith)) (raw_sign hE hH hQ _)
  · intro t ht
    exact raw_support hH hQ t (right_ne_zero_of_mul ht)
  · intro t ht
    rw [div_eq_mul_inv]
    exact (κ_peak hE hH hQ ht).trans (mul_le_mul_of_nonneg_right (D_ge _) (by positivity))

end SCSUpdate.SharpModel.Scalar
