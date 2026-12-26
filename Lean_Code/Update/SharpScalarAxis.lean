module

public import Lean_Code.Update.SharpScalarAxisRows

@[expose] public section

/-!
Comparison in positive semidefinite order for one label and site.
The profile contribution is kept separate until the origin has been removed.
-/
noncomputable section
namespace SCSUpdate.SharpModel.Config
open SCSUpdate.Lattice
open SCSUpdate.SharpModel.Dyadic
open Scalar (Arr convolve)
open Finset Matrix
open scoped MatrixOrder Kronecker
variable {k n r Q : ℕ} [NeZero Q]

namespace AxisData
variable {C : Config k n r Q} {u : Arr Q} {G : Form (Fin (2*n))} {K δ : ℝ}
  (h : C.AxisData u G K δ)
include h

theorem rows_difference (x : Pair k n → ℝ) :
    |Axis.total (Axis.rows u (Axis.inserted Q (C.residual x))) -
        Form.eval ((1 : Form (Fin k)) ⊗ₖ G) (C.residual x)| ≤
      δ * (Form.eval C.P x + Form.eval C.Z (C.residual x)) := by
  rw [Axis.total,Form.one_tensor,C.eval_P,C.eval_Z,← sum_add_distrib,mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun i _ => ?_
  let y : Vec (2*n) := WithLp.toLp 2 fun t => C.residual x (i,t)
  have he := h.compare y
  rw [Cycle.count_sq, PiLp.norm_sq_eq_of_L2] at he
  simp only [Real.norm_eq_abs,sq_abs] at he
  exact he

theorem axis_change (x : Pair k n → ℝ) :
    |Form.eval (outside u) x - Form.eval ((1 : Form (Fin k)) ⊗ₖ G) x| ≤
      ((2*K^2+24)*Real.sqrt δ) * Form.eval (C.axisBudget+C.Z) x := by
  let P := Form.eval C.P x
  let U := C.ρ * Form.eval C.U x
  let M := Form.eval C.M x
  let Z := Form.eval C.Z x
  let B := Form.eval (C.axisBudget + C.Z) x
  let Φ := (1 : Form (Fin k)) ⊗ₖ G
  let Y := Axis.tail (C.rowOnly u x)
  let F := Axis.total (Axis.rows u (Axis.inserted Q (C.residual x)))
  have hp : 0 ≤ P := Form.eval_nonneg C.P_nonneg _
  have hu : 0 ≤ U := mul_nonneg (pow_nonneg C.qpos.le _) (Form.eval_nonneg C.U_nonneg x)
  have hm : 0 ≤ M := Form.eval_nonneg C.M_nonneg _
  have hz : 0 ≤ Z := Form.eval_nonneg C.Z_nonneg _
  have hB : B = P + U + M + Z := by unfold B; rw [Form.eval_add,axisBudget_eval]
  have hb : 0 ≤ B := by rw [hB];positivity
  have hpB : P ≤ B := by linarith
  have huB : U ≤ B := by linarith
  have hbd : Form.eval C.axisBudget x ≤ B := by rw [axisBudget_eval]; exact le_add_of_nonneg_right hz |>.trans_eq hB.symm
  have hΦ : 0 ≤ Φ := Form.tensor_nonneg Form.nonneg_one h.gram
  have hZf : Form.eval C.Z (C.flat x) ≤ U :=
    (C.flat_eval x h.zSmall).trans (mul_le_of_le_one_left hu h.small)
  have hGf : Form.eval Φ (C.flat x) ≤ δ * B :=
    (C.flat_eval x h.gSmall).trans (mul_le_mul_of_nonneg_left huB h.pos.le)
  have hZr : Form.eval C.Z (C.residual x) ≤ 2*(Z+U) := by
    have hh := Form.eval_sub_le C.Z_nonneg x (C.flat x)
    rw [← C.split_flat x,sub_sub_cancel,C.split_flat] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hZf) (by norm_num))
  have hh : 0 ≤ Real.sqrt δ := Real.sqrt_nonneg _
  have hs : δ ≤ Real.sqrt δ := by
    nlinarith [Real.sq_sqrt h.pos.le, mul_nonneg h.pos.le (sub_nonneg.mpr h.small)]
  have he : |F - Form.eval Φ (C.residual x)| ≤ δ * (2*B) := by
    apply (h.rows_difference x).trans
    apply mul_le_mul_of_nonneg_left _ h.pos.le
    change P + _ ≤ _
    linarith
  have hY : Y ≤ K^2 * B :=
    (h.row_upper x).trans (mul_le_mul_of_nonneg_left hpB (sq_nonneg _))
  have hF : F ≤ K^2 * B :=
    (h.total_rows x).trans (mul_le_mul_of_nonneg_left hpB (sq_nonneg _))
  have hΦr : Form.eval Φ (C.residual x) ≤ (K^2+2) * B := by
    have ht := (abs_le.mp he).1
    linarith [mul_le_of_le_one_left (by positivity : 0 ≤ 2*B) h.small]
  have hdiff : |Form.eval Φ (C.residual x) - Form.eval Φ x| ≤
      Real.sqrt δ * ((K^2+4)*B) := by
    rw [abs_sub_comm]
    apply (Form.eval_difference hΦ x (C.residual x) h.pos h.small
      (show Form.eval Φ (x-C.residual x) ≤ δ*B by rwa [C.split_flat])).trans
    apply mul_le_mul_of_nonneg_left _ hh
    linarith
  have hrow : |Y - F| ≤ Real.sqrt δ * B :=
    (h.row_defect x).trans (mul_le_mul hs hpB hp hh)
  have hmain : |Form.eval (outside u) x - Y| ≤ Real.sqrt δ * ((K^2+16)*B) := by
    rw [eval_exterior]
    apply (Axis.tail_difference _ _ h.pos h.small (h.exterior_error x)).trans
    apply mul_le_mul_of_nonneg_left _ hh
    change Y + _ ≤ _
    linarith
  have hmid := he.trans (mul_le_mul_of_nonneg_right hs (by positivity))
  change |Form.eval (outside u) x - Form.eval Φ x| ≤ _ * B
  apply (abs_sub_le _ Y _).trans
  apply (add_le_add hmain (abs_sub_le _ F _)).trans
  apply (add_le_add le_rfl (add_le_add hrow (abs_sub_le _ (Form.eval Φ (C.residual x)) _))).trans
  apply (add_le_add le_rfl (add_le_add le_rfl (add_le_add hmid hdiff))).trans
  nlinarith [mul_nonneg hh hb]

theorem results : C.AxisResults u G K δ := by
  have hz := Form.hermitian_of_nonneg (C.zeroError_nonneg u)
  have hb := Form.hermitian_of_nonneg C.singleBudget_nonneg
  have ho := Form.hermitian_of_nonneg (outside_nonneg (k:=k) (n:=n) u)
  have hg := Form.hermitian_of_nonneg
    (Form.tensor_nonneg (Form.nonneg_one (I := Fin k)) h.gram)
  have ha := Form.hermitian_of_nonneg (add_nonneg C.singleBudget_nonneg C.Z_nonneg)
  constructor
  · apply Form.le_of_eval hz (hb.smul (by simp [IsSelfAdjoint]))
    intro x; rw [Form.eval_smul];exact h.origin x
  · apply Form.le_of_eval ho (hb.smul (by simp [IsSelfAdjoint]))
    intro x; rw [Form.eval_smul];exact h.exterior_bound x
  · apply Form.le_of_eval (ho.sub hg) (ha.smul (by simp [IsSelfAdjoint]))
    intro x; rw [Form.eval_sub,Form.eval_smul];exact (abs_le.mp (h.axis_change x)).2
  · apply Form.le_of_eval (hg.sub ho) (ha.smul (by simp [IsSelfAdjoint]))
    intro x; rw [Form.eval_sub,Form.eval_smul]
    exact (le_abs_self _).trans (by rw [abs_sub_comm];exact h.axis_change x)

end AxisData
end SCSUpdate.SharpModel.Config
