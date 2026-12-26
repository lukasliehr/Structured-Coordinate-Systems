module

public import Lean_Code.Update.SharpScalarAxisFlat

@[expose] public section

/-! Estimates for the origin and punctured output of one axis. -/
noncomputable section
namespace SCSUpdate.SharpModel
open SCSUpdate.Lattice
open SCSUpdate.SharpModel.Dyadic
open Scalar (Arr convolve)
open Finset Matrix
open scoped MatrixOrder Kronecker
variable {k n r Q : ℕ} [NeZero Q]

namespace Axis
variable {I : Type} [Fintype I] [DecidableEq I] [Zero I]

theorem tail_add_le (x y : I → ℝ) : tail (x+y) ≤ 2*(tail x + tail y) := by
  rw [tail,tail,tail,← sum_add_distrib,mul_sum]
  exact sum_le_sum fun i _ => by simp only [Pi.add_apply]; nlinarith [sq_nonneg (x i - y i)]

theorem tail_smul (x : I → ℝ) (t : ℝ) : tail (t • x) = t^2 * tail x := by
  simp only [tail,Pi.smul_apply,smul_eq_mul,mul_pow,Finset.mul_sum]

theorem tail_le (x : I → ℝ) : tail x ≤ energy x := by
  rw [split x]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem tail_difference (x y : I → ℝ) {δ : ℝ} (hd : 0 < δ) (h1 : δ ≤ 1)
    {E : ℝ} (he : tail (x-y) ≤ δ * E) :
    |tail x - tail y| ≤ Real.sqrt δ * (tail y + 2 * E) := by
  let cut (x : I → ℝ) (t : I) := if t = 0 then 0 else x t
  have hh (x : I → ℝ) : tail x = energy (cut x) := by
    rw [tail,energy,← sum_erase_add _ _ (mem_univ 0)]
    simp only [cut,ite_true,zero_pow (by decide : 2 ≠ 0),add_zero]
    exact sum_congr rfl fun i hi => by rw [ite_eq_right (ne_of_mem_erase hi)]
  rw [hh,hh]
  apply energy_difference _ _ hd h1
  have h : cut x - cut y = cut (x-y) := by
    funext t
    by_cases ht : t = 0 <;> simp [cut,ht]
  rwa [h,← hh]

end Axis

namespace Config.AxisData

variable {C : Config k n r Q} {u : Arr Q} {G : Form (Fin (2*n))} {K δ : ℝ}
  (h : C.AxisData u G K δ)
include h

theorem origin (x : Pair k n → ℝ) :
    Form.eval (C.zeroError u) x ≤ 4*δ * Form.eval C.axisBudget x := by
  let y := (axisMap u x - C.rowOnly u x) - (∑ i, x i * C.lambda i) • Axis.tensor u
  have he : Form.eval (C.zeroError u) x = y 0 ^ 2 := by
    rw [eval_orig_error]
    simp only [y,Pi.sub_apply,rowOnly,Axis.axes_zero,sub_zero,Pi.smul_apply,smul_eq_mul,
      Axis.tensor,Pi.zero_apply,h.unit,prod_const_one,mul_one]
  rw [he,axisBudget_eval]
  have hy : y 0 ^ 2 ≤ Axis.energy y :=
    single_le_sum (f := fun z => y z ^ 2) (fun _ _ => sq_nonneg _) (mem_univ _)
  apply (hy.trans (h.response x)).trans
  nlinarith [mul_nonneg h.pos.le (Form.eval_nonneg C.P_nonneg x),
    mul_nonneg h.pos.le (Form.eval_nonneg C.M_nonneg x)]

theorem exterior_error (x : Pair k n → ℝ) :
    Axis.tail (axisMap u x - C.rowOnly u x) ≤ δ * (8 * Form.eval C.axisBudget x) := by
  let y := (∑ i, x i * C.lambda i) • Axis.tensor (k:=k) u
  have hy : Axis.tail y ≤ δ * Form.eval C.M x := by
    rw [show y = (∑ i, x i*C.lambda i) • Axis.tensor u from rfl,Axis.tail_smul,
      ← C.eval_lambda,mul_comm]
    exact mul_le_mul h.tail (Form.eval_mono h.center x)
      (by rw [C.eval_lambda]; positivity) h.pos.le
  let z := axisMap u x - C.rowOnly u x
  have hall := (Axis.tail_add_le (z-y) y).trans
    (mul_le_mul_of_nonneg_left (add_le_add ((Axis.tail_le _).trans (h.response x)) hy)
      (by norm_num : (0:ℝ) ≤ 2))
  rw [sub_add_cancel] at hall
  apply hall.trans
  rw [axisBudget_eval]
  nlinarith [mul_nonneg h.pos.le (Form.eval_nonneg C.P_nonneg x),
    mul_nonneg h.pos.le (Form.eval_nonneg C.M_nonneg x)]

theorem total_rows (x : Pair k n → ℝ) :
    Axis.total (Axis.rows u (Axis.inserted Q (C.residual x))) ≤ K^2 * Form.eval C.P x := by
  rw [← C.residual_total,Axis.total,Axis.total,mul_sum]
  apply sum_le_sum
  intro i _
  let f := Axis.inserted Q (C.residual x) i
  have ht := pow_le_pow_left₀ (countNorm_nonneg _ _) (h.norm f) 2
  rw [mul_pow,Cycle.count_sq,Cycle.count_sq] at ht
  exact ht

theorem row_upper (x : Pair k n → ℝ) :
    Axis.tail (C.rowOnly u x) ≤ K^2 * Form.eval C.P x := by
  apply (Axis.tail_le _).trans
  rw [rowOnly,Axis.axes_energy]
  apply le_trans _ (h.total_rows x)
  exact sum_le_sum fun _ _ => Axis.tail_le _

theorem row_defect (x : Pair k n → ℝ) :
    |Axis.tail (C.rowOnly u x) - Axis.total (Axis.rows u (Axis.inserted Q (C.residual x)))| ≤
      δ * Form.eval C.P x := by
  let y := Axis.inserted Q (C.residual x)
  let w := Axis.rows u y
  have hh : Axis.tail (C.rowOnly u x) = ∑ i, Axis.tail (w i) := by
    have hh := Axis.split (C.rowOnly u x)
    rw [rowOnly, Axis.axes_zero,zero_pow (by decide : 2 ≠ 0),add_zero,Axis.axes_energy] at hh
    exact hh.symm
  rw [hh,abs_sub_comm,Axis.total,← sum_sub_distrib,← C.residual_total,Axis.total,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun i _ => ?_
  change |Axis.energy (w i)-Axis.tail (w i)| ≤ δ * Axis.energy (y i)
  rw [Axis.split,add_sub_cancel_left,abs_of_nonneg (sq_nonneg _)]
  exact (Axis.zero_term u _ (Axis.inserted_zero C.axis_period _ i)).trans
    (mul_le_mul_of_nonneg_right h.tail_bound (Axis.energy_pos _))

theorem exterior_bound (x : Pair k n → ℝ) :
    Form.eval (outside u) x ≤ (2*K^2+16) * Form.eval C.axisBudget x := by
  rw [eval_exterior]
  have hh := Axis.tail_add_le (axisMap u x - C.rowOnly u x) (C.rowOnly u x)
  rw [sub_add_cancel] at hh
  have hz : Form.eval C.P x ≤ Form.eval C.axisBudget x := by
    rw [axisBudget_eval]
    exact (le_add_of_nonneg_right
      (mul_nonneg (pow_nonneg C.qpos.le _) (Form.eval_nonneg C.U_nonneg x))).trans
      (le_add_of_nonneg_right (Form.eval_nonneg C.M_nonneg x))
  have he := (h.exterior_error x).trans
    (mul_le_of_le_one_left (mul_nonneg (by norm_num) (Form.eval_nonneg C.singleBudget_nonneg x)) h.small)
  linarith [(h.row_upper x).trans (mul_le_mul_of_nonneg_left hz (sq_nonneg K))]

end Config.AxisData
end SCSUpdate.SharpModel
