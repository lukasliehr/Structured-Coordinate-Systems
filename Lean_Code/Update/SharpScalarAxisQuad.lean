module

public import Lean_Code.Update.SharpScalarAxisObs

@[expose] public section

/-! Quadratic perturbations and the origin of the one-axis synthesis. -/
noncomputable section
namespace SCSUpdate.SharpModel
open SCSUpdate.Lattice
open Finset Matrix
open scoped MatrixOrder Kronecker

namespace Form
variable {I : Type} [Fintype I]

theorem eval_scaled_vector (G : Form I) (x : I → ℝ) (t : ℝ) :
    eval G (t • x) = t^2 * eval G x := by
  simp only [eval,Read.form,Pi.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem eval_mix (G : Form I) (x y : I → ℝ) (t : ℝ) :
    eval G ((x-y)+t • y) = eval G (x-y) + t^2 * eval G y +
      t * (eval G x - eval G y - eval G (x-y)) := by
  simp only [eval,Read.form,Pi.smul_apply,smul_eq_mul,Pi.add_apply,Pi.sub_apply,mul_sum,
    ← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem eval_difference {G : Form I} (hG : 0 ≤ G) (x y : I → ℝ)
    {δ : ℝ} (hd : 0 < δ) (h1 : δ ≤ 1) {E : ℝ} (he : eval G (x-y) ≤ δ * E) :
    |eval G x - eval G y| ≤ Real.sqrt δ * (eval G y + 2 * E) := by
  let t := Real.sqrt δ
  have ht : 0 < t := Real.sqrt_pos.mpr hd
  have ht1 : t ≤ 1 := Real.sqrt_le_one.mpr h1
  have ht2 : t^2 = δ := Real.sq_sqrt hd.le
  have h₁ := eval_nonneg hG ((x-y) + t • y)
  have h₂ := eval_nonneg hG ((x-y) + (-t) • y)
  rw [eval_mix,ht2] at h₁
  rw [eval_mix,neg_sq,ht2] at h₂
  have h₃ := mul_le_of_le_one_left (eval_nonneg hG (x-y)) ht1
  have h₄ := mul_nonneg ht.le (eval_nonneg hG (x-y))
  change _ ≤ t * _
  apply le_of_mul_le_mul_left _ ht
  rw [← mul_assoc,← sq,ht2,← abs_of_pos ht,← abs_mul,abs_le]
  constructor <;> linarith

theorem eval_sub_le {G : Form I} (hG : 0 ≤ G) (x y : I → ℝ) :
    eval G (x-y) ≤ 2*(eval G x + eval G y) := by
  have hh := eval_nonneg hG ((x-y)+(2:ℝ) • y)
  rw [eval_mix] at hh
  linarith

theorem eval_rank_one (a x : I → ℝ) : eval (vecMulVec a a) x = (∑ i, x i * a i)^2 := by
  simp only [eval,Read.form,vecMulVec_apply,sq,sum_mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [Fintype I] in
theorem hermitian_of_nonneg {G : Form I} (hG : 0 ≤ G) : IsHermitian G :=
  (Matrix.nonneg_iff_posSemidef.mp hG).isHermitian

end Form

namespace Axis
variable {I : Type} [Fintype I] [DecidableEq I]

theorem energy_difference (x y : I → ℝ) {δ : ℝ} (hd : 0 < δ) (h1 : δ ≤ 1)
    {E : ℝ} (he : energy (x-y) ≤ δ * E) :
    |energy x - energy y| ≤ Real.sqrt δ * (energy y + 2 * E) := by
  have hh : Form.eval (1:Form I) (x-y) ≤ δ * E := by rw [Form.eval_one]; exact he
  simpa only [Form.eval_one,energy] using Form.eval_difference Form.nonneg_one x y hd h1 hh

omit [DecidableEq I] in
theorem energy_add_le (x y : I → ℝ) : energy (x+y) ≤ 2*(energy x + energy y) := by
  rw [energy,energy,energy,← sum_add_distrib,mul_sum]
  exact sum_le_sum fun i _ => by simp only [Pi.add_apply]; nlinarith [sq_nonneg (x i - y i)]

end Axis

namespace Config
open Scalar (Arr convolve)
variable {k n r Q : ℕ} [NeZero Q]

/-- Row-wise extension, with zero at the missing origin. -/
def axisMap (u : Arr Q) (x : Pair k n → ℝ) := Axis.synth u (Axis.inserted Q x)

theorem axisMap_add (u : Arr Q) (x y : Pair k n → ℝ) :
    axisMap u (x+y) = axisMap u x + axisMap u y := by
  ext z
  simp only [axisMap,Axis.synth_insert,Pi.add_apply,add_mul,sum_add_distrib]

theorem axis_origin (u : Arr Q) (x : Pair k n → ℝ) :
    axisMap u x 0 = ∑ i, x i * zeroVec u i := Axis.synth_insert _ _ _

theorem eval_exterior (u : Arr Q) (x : Pair k n → ℝ) :
    Form.eval (outside u) x = Axis.tail (axisMap u x) := by
  have hh := gram_eval_synth u x
  rw [← outside_add,Form.eval_add,atZero,Form.eval_rank_one,← axis_origin,Axis.split] at hh
  exact add_right_cancel hh

theorem eval_orig_error (C : Config k n r Q) (u : Arr Q) (x : Pair k n → ℝ) :
    Form.eval (C.zeroError u) x = (axisMap u x 0 - ∑ i, x i * C.lambda i)^2 := by
  rw [zeroError,Form.eval_rank_one,axis_origin]
  simp only [Pi.sub_apply,mul_sub,sum_sub_distrib]

def residual (C : Config k n r Q) (x : Pair k n → ℝ) (i : Pair k n) :=
  C.R (fun t => x (i.1,t)) i.2

def amplitude (C : Config k n r Q) (x : Pair k n → ℝ) (i : Fin k) :=
  C.μ (fun t => x (i,t))

def flat (C : Config k n r Q) (x : Pair k n → ℝ) (i : Pair k n) :=
  C.amplitude x i.1 * C.b i.2

theorem split_flat (C : Config k n r Q) (x : Pair k n → ℝ) :
    x - C.residual x = C.flat x := by
  ext i
  exact sub_sub_cancel _ _

theorem eval_flat {G : Form (Fin (2*n))} (C : Config k n r Q) (x : Pair k n → ℝ) :
    Form.eval ((1:Form (Fin k)) ⊗ₖ G) (C.flat x) =
      Form.eval G C.b.ofLp * ∑ i, C.amplitude x i ^ 2 := by
  rw [Form.one_tensor,mul_sum]
  apply sum_congr rfl
  intro i _
  change Form.eval G (C.amplitude x i • C.b.ofLp) = _
  rw [Form.eval_scaled_vector,mul_comm]

theorem lambda_sum (C : Config k n r Q) (x : Pair k n → ℝ) :
    (∑ i, x i * C.lambda i) = -(Real.sqrt (2*(n:ℝ)))⁻¹ * ∑ i, C.amplitude x i := by
  simp only [lambda,amplitude,μ,Fintype.sum_prod_type,← Finset.sum_mul,← Finset.mul_sum]
  ring

end Config
end SCSUpdate.SharpModel
