module

public import Lean_Code.Update.SharpScalarAxisQuad
public import Lean_Code.Update.SharpModelBasics

@[expose] public section

/-! Control of the response to the profile on every label. -/
noncomputable section
namespace SCSUpdate.SharpModel.Config
open SCSUpdate.Lattice
open SCSUpdate.SharpModel.Dyadic
open Scalar (Arr convolve)
open SCSUpdate.SharpModel.Cycle (insertAt punctured)
open Finset Matrix
open scoped MatrixOrder Kronecker
variable {k n r Q : ℕ} [NeZero Q] (C : Config k n r Q)

def oneRow (u : Arr Q) (v : Vec (2*n)) := convolve u (insertAt (punctured Q n) v)
def flatRow (u : Arr Q) := oneRow u C.b + (Real.sqrt (2*(n:ℝ)))⁻¹ • u
def rowOnly (u : Arr Q) (x : Pair k n → ℝ) :=
  Axis.axes (Axis.rows u (Axis.inserted Q (C.residual x)))

theorem singleBudget_nonneg : 0 ≤ C.axisBudget :=
  add_nonneg (add_nonneg C.P_nonneg (Form.scale_nonneg (pow_nonneg C.qpos.le _) C.U_nonneg))
    C.M_nonneg

theorem axisBudget_eval (x : Pair k n → ℝ) :
    Form.eval C.axisBudget x = Form.eval C.P x + C.ρ * Form.eval C.U x + Form.eval C.M x := by
  rw [axisBudget,Form.eval_add,Form.eval_add,Form.eval_smul]

include C in
theorem axis_period : 2*n < Q := by have := C.hn; have := C.period; omega

theorem residual_total (x : Pair k n → ℝ) :
    Axis.total (Axis.inserted Q (C.residual x)) = Form.eval C.P x := by
  rw [Axis.inserted_total C.axis_period,Fintype.sum_prod_type,eval_P]; rfl

theorem flat_eval {G : Form (Fin (2*n))} {δ : ℝ} (x : Pair k n → ℝ)
    (h : Form.eval G C.b.ofLp ≤ δ*C.ρ) :
    Form.eval ((1 : Form (Fin k)) ⊗ₖ G) (C.flat x) ≤ δ * (C.ρ * Form.eval C.U x) := by
  rw [eval_flat,C.eval_U,← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (by positivity)

theorem flat_insert (x : Pair k n → ℝ) (i : Fin k) :
    Axis.inserted Q (C.flat x) i =
      C.amplitude x i • insertAt (punctured Q n) C.b := by
  rw [← map_smul]
  rfl

theorem flat_decompose (u : Arr Q) (x : Pair k n → ℝ) :
    axisMap u (C.flat x) - (∑ i, x i * C.lambda i) • Axis.tensor u =
      fun z => ∑ i, C.amplitude x i * Axis.arm u (fun _ => C.flatRow u) i z := by
  funext z
  rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,lambda_sum,axisMap,Axis.synth,mul_comm _ (∑ i, _),
    sum_mul,sum_mul,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  have he (t : ZMod Q) : Axis.rows u (Axis.inserted Q (C.flat x)) i t =
      C.amplitude x i * oneRow u C.b t := by
    simp only [Axis.rows,flat_insert,Axis.conv,Pi.smul_apply,smul_eq_mul,oneRow,convolve,
      Finset.mul_sum,mul_assoc]
  rw [Axis.arm,Axis.arm,he,flatRow,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Axis.tensor,
    ← mul_prod_erase _ _ (mem_univ i)]
  ring

theorem flat_energy (u : Arr Q) (x : Pair k n → ℝ) :
    Axis.energy (axisMap u (C.flat x) - (∑ i, x i * C.lambda i) • Axis.tensor u) ≤
      Axis.energy (C.flatRow u) * k * Axis.energy u ^ (k-1) * Form.eval C.U x := by
  rw [flat_decompose]
  apply (Axis.energy_sum_le (fun i z =>
    C.amplitude x i * Axis.arm u (fun _ : Fin k => C.flatRow u) i z)).trans_eq
  have hh (i : Fin k) : Axis.energy (fun z =>
      C.amplitude x i * Axis.arm u (fun _ => C.flatRow u) i z) =
      C.amplitude x i ^ 2 * (Axis.energy (C.flatRow u) * Axis.energy u ^ (k-1)) := by
    rw [← Axis.arm_energy (fun _ => C.flatRow u) i u]
    simp only [Axis.energy,mul_pow,Finset.mul_sum]
  rw [Fintype.card_fin,sum_congr rfl (fun i _ => hh i),← Finset.sum_mul,eval_U]
  unfold amplitude
  ring

namespace AxisData
variable {C} {u : Arr Q} {G : Form (Fin (2*n))} {K δ : ℝ}
  (h : C.AxisData u G K δ)
include h

theorem energy_bound : Axis.energy u ^ (k-1) ≤ 2 := by
  have ht := h.tail
  rw [Axis.tensor_tail h.unit] at ht
  exact (pow_le_pow_right₀ (Axis.energy_ge h.unit) (Nat.sub_le k 1)).trans (by linarith [h.small])

theorem tail_bound : Axis.tail u ≤ δ := by
  have ht := h.tail
  rw [Axis.tensor_tail h.unit] at ht
  have hh := pow_le_pow_right₀ (Axis.energy_ge h.unit) (show 1 ≤ k from C.hk)
  rw [pow_one] at hh
  linarith [Axis.split u,h.unit,show u 0^2 = 1 by rw [h.unit,one_pow]]

theorem flat_bound (x : Pair k n → ℝ) :
    Axis.energy (axisMap u (C.flat x) - (∑ i, x i * C.lambda i) • Axis.tensor u) ≤
      2 * δ * (C.ρ * Form.eval C.U x) := by
  have hh : Axis.energy (C.flatRow u) * k ≤ δ*C.ρ := by
    have hh := h.profile
    rw [Cycle.count_sq] at hh
    exact hh
  apply (C.flat_energy u x).trans
  apply le_trans (b := (δ*C.ρ) * 2 * Form.eval C.U x)
  · apply mul_le_mul_of_nonneg_right _ (Form.eval_nonneg C.U_nonneg _)
    exact mul_le_mul hh h.energy_bound (pow_nonneg (Axis.energy_pos u) _)
      (mul_nonneg h.pos.le (pow_nonneg C.qpos.le _))
  ring_nf
  exact le_rfl

theorem residual_bound (x : Pair k n → ℝ) :
    Axis.energy (axisMap u (C.residual x) - C.rowOnly u x) ≤ δ * Form.eval C.P x := by
  rw [← C.residual_total]
  exact h.axes _ (Axis.inserted_zero C.axis_period _)

theorem response (x : Pair k n → ℝ) :
    Axis.energy ((axisMap u x - C.rowOnly u x) - (∑ i, x i * C.lambda i) • Axis.tensor u) ≤
      2 * δ * Form.eval C.P x + 4 * δ * (C.ρ * Form.eval C.U x) := by
  have he : (axisMap u x - C.rowOnly u x) - (∑ i, x i * C.lambda i) • Axis.tensor u =
      (axisMap u (C.residual x) - C.rowOnly u x) +
        (axisMap u (C.flat x) - (∑ i, x i * C.lambda i) • Axis.tensor u) := by
    rw [show axisMap u x = axisMap u (C.residual x) + axisMap u (C.flat x) by
      rw [← axisMap_add,← split_flat,add_sub_cancel]]
    abel
  rw [he]
  apply (Axis.energy_add_le _ _).trans
  linarith [h.residual_bound x,h.flat_bound x]

end AxisData
end SCSUpdate.SharpModel.Config
