module

public import Lean_Code.Update.SharpModelMean
public import Lean_Code.Update.SharpGram

@[expose] public section

/-! A single ordinary channel implements the mean high-pass convolution. -/
noncomputable section
namespace SCSUpdate.SharpModel.Scalar
open SCSUpdate.Lattice
open SCSUpdate.Lattice.Kernel
open SCSUpdate.SharpModel.Cycle (insertAt punctured high)
open SCSUpdate.SharpModel.Dyadic
open Finset
variable {Q n a s : ℕ} [NeZero Q]

private theorem ordinary_l1 (hH : 0 < n) (a : ℕ) (x : Arr Q) :
    countNorm 1 ((ordinary Q n ^ a) x) ≤ 2^a * countNorm 1 x := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Cycle.ordinary_step,pow_succ',mul_assoc]
    apply (countNorm_sub_le le_rfl _ _).trans
    conv_rhs => rw [two_mul]
    exact add_le_add ih ((avg_norm le_rfl (by simp : |(1:ℝ)| = 1)
      (show 0 < 2*n by omega) ((ordinary Q n ^ a) x)).trans ih)

private theorem ordinary_shift (H a : ℕ) (t : ℤ) (x : Arr Q) :
    (ordinary Q H ^ a) (move 1 t x) = move 1 t ((ordinary Q H ^ a) x) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [Cycle.ordinary_step,Cycle.ordinary_step,ih,map_sub,avg_one_comm]

private def highMap (Q s a : ℕ) [NeZero Q] (H : ℕ → ℕ) : Op (ZMod Q) (ZMod Q) :=
  (s:ℝ)⁻¹ • ∑ i ∈ range s, ordinary Q (H i)^a

private theorem high_apply (H : ℕ → ℕ) (s a : ℕ) (x : Arr Q) :
    highMap Q s a H x = high s a H x := by
  rw [highMap, LinearMap.smul_apply, LinearMap.sum_apply, high]

private theorem high_l1 (H : ℕ → ℕ) (hs : 0 < s) (hH : ∀ i < s, 0 < H i) (a : ℕ) :
    ∑ t, |high s a H (Pi.single 0 1 : Arr Q) t| ≤ 2^a := by
  let u := (Pi.single 0 1 : Arr Q)
  have he (f : Arr Q) : countNorm 1 f = ∑ t, |f t| := by simp [countNorm,Real.norm_eq_abs]
  rw [← he,high,countNorm_smul (by norm_num),Real.norm_of_nonneg (by positivity)]
  have hh (i : ℕ) (hi : i ∈ range s) :
      countNorm 1 ((ordinary Q (H i)^a) u) ≤ 2^a := by
    simpa [he,u,Pi.single_apply,abs_ite] using ordinary_l1 (hH i (mem_range.mp hi)) a u
  apply (mul_le_mul_of_nonneg_left (countNorm_sum_le le_rfl _ _) (by positivity)).trans
  apply (mul_le_mul_of_nonneg_left (sum_le_card_nsmul _ _ _ hh) (by positivity)).trans_eq
  rw [card_range,nsmul_eq_mul,inv_mul_cancel_left₀ (by positivity)]

private theorem high_single (H : ℕ → ℕ) (s a : ℕ) (u v : ZMod Q) :
    highMap Q s a H (Pi.single u 1) v = high s a H (Pi.single 0 1 : Arr Q) (v-u) := by
  have he : Pi.single u (1:ℝ) = move 1 u.valMinAbs (Pi.single 0 1 : Arr Q) := by
    funext y
    simp [move_apply,Pi.single_apply,sub_eq_zero]
  have hh : high s a H (Pi.single u 1) = move 1 u.valMinAbs (high s a H (Pi.single 0 1 : Arr Q)) := by
    rw [he]
    simp only [high, ordinary_shift,map_smul,map_sum]
  rw [high_apply,hh,move_apply,one_zpow,one_mul,ZMod.coe_valMinAbs]

private theorem high_insert {N : ℕ} (H : ℕ → ℕ) (s a : ℕ) (p : Fin N → ZMod Q)
    (x : Vec N) (t : ZMod Q) :
    high s a H (insertAt p x) t = ∑ i, x i * high s a H (Pi.single 0 1) (t-p i) := by
  have hh : insertAt p x = ∑ i, x i • (Pi.single (p i) 1 : Arr Q) := by
    funext z
    simp only [Cycle.insert_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply]
    apply sum_congr rfl
    intro i _
    by_cases h : p i = z
    · simp [h]
    · simp [h, Ne.symm h]
  rw [hh, ← high_apply, map_sum]
  simp only [Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,high_single]

private theorem young (f x : Arr Q) :
    countNorm 2 (fun t => ∑ z, x z * |f (t-z)|) ≤ (∑ z, |f z|) * countNorm 2 x := by
  have hh : (fun t => ∑ z, x z * |f (t-z)|) =
      ∑ z, |f z| • (fun t => x (t-z)) := by
    funext t
    rw [Finset.sum_apply]
    refine Fintype.sum_equiv (Equiv.subLeft t) _ _ (fun z => ?_)
    simp [mul_comm]
  rw [hh,sum_mul]
  apply (countNorm_sum_le (by norm_num) _ _).trans
  exact sum_le_sum fun z _ => by
    rw [countNorm_smul (by norm_num),Real.norm_of_nonneg (abs_nonneg _)]
    exact le_of_eq (congrArg (|f z| * ·) (countNorm_reindex 2 (Equiv.subRight z) x))

private def ordinaryRead (f : Arr Q) {N : ℕ} (p : Fin N → ZMod Q) : Readings (Fin N) where
  K := Unit
  ch _ := {
    G := ZMod Q
    f t := (f t : ℂ)
    env t := |f t|
    dom t := by simp
    mass := 1
    pos := one_pos
    a := p
    phase _ := 1
    unit _ := norm_one }


theorem high_reading (H : ℕ → ℕ) (a : ℕ) (hs : 0 < s) (hH : ∀ i < s, 0 < H i)
    (hQ : 2*n < Q) : ∃ R : Readings (Fin (2*n)), ∀ x : Vec (2*n),
      Read.form (Read.A R) x.ofLp =
        countNorm 2 (high s a H (insertAt (punctured Q n) x)) ^ 2 ∧
      Read.form (Read.E R) x.ofLp ≤ 4^a * ‖x‖^2 := by
  let f := high s a H (Pi.single 0 1 : Arr Q)
  let p := punctured Q n
  let R := ordinaryRead f p
  let e : ZMod Q ≃ R.Out :=
    ⟨fun z => ⟨(),z⟩,fun z => z.2,fun _ => rfl,fun _ => rfl⟩
  refine ⟨R,fun x => ⟨?_,?_⟩⟩
  · rw [Read.form_A,← Equiv.sum_comp e,Cycle.count_sq]
    refine Finset.sum_congr rfl fun z _ => ?_
    have he : R.read 2 (fun i => (x i:ℂ)) (e z) =
        (high s a H (insertAt p x) z : ℂ) := by
      rw [high_insert, Complex.ofReal_sum]
      change ∑ i, (x i:ℂ) * R.coeff 2 i (e z) = _
      apply Finset.sum_congr rfl
      intro i _
      rw [Complex.ofReal_mul]
      change _ * ((1:ℝ) ^ ((2:ℝ)⁻¹) • ((1:ℂ) * f (z-p i))) = _
      rw [Real.one_rpow,one_smul,one_mul]
    rw [he,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  · let y := fun t => ∑ z, insertAt p x z * |f (t-z)|
    have he (t : ZMod Q) : R.env (fun _ => 1) 2 x.ofLp (e t) = y t := by
      unfold y
      rw [Cycle.insert_dot]
      change ∑ i, x i * R.envelope (fun _ => 1) 2 i (e t) = _
      apply Finset.sum_congr rfl
      intro i _
      change x i * ((1:ℝ)^((2:ℝ)⁻¹) * (1 * |f (t-p i)|)) = _
      rw [Real.one_rpow,one_mul,one_mul]
    rw [Read.form_E,← Equiv.sum_comp e]
    simp only [he,Real.norm_eq_abs,sq_abs]
    rw [← Cycle.count_sq]
    have hb : countNorm 2 y ≤ 2^a * ‖x‖ := by
      apply (young f (insertAt p x)).trans
      rw [Cycle.insert_norm (Cycle.punctured_inj hQ)]
      exact mul_le_mul_of_nonneg_right (high_l1 H hs hH a) (norm_nonneg _)
    apply (pow_le_pow_left₀ (countNorm_nonneg _ _) hb 2).trans_eq
    rw [mul_pow,← pow_mul,mul_comm a,pow_mul]
    norm_num

end SCSUpdate.SharpModel.Scalar
