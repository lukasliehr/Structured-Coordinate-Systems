module

public import Lean_Code.Update.SharpModelConfig

@[expose] public section

/-!
# Evaluation formulas and positivity for the component energies
-/
noncomputable section
set_option autoImplicit false
open Finset Matrix
open scoped MatrixOrder Kronecker
namespace SCSUpdate.SharpModel.Config
open SCSUpdate.Lattice SCSUpdate.SharpModel.Dyadic

variable {k n r Q : ℕ} [NeZero Q] (C : Config k n r Q)

theorem eval_P₀ (x : Fin (2*n) → ℝ) :
    Form.eval C.P₀ x = ∑ j, (C.R x j)^2 := by
  rw [P₀, Form.gram_eval]
  apply sum_congr rfl
  intro i _
  simp only [R, μ, mul_sub, mul_ite, mul_one, mul_zero, sum_sub_distrib,
    sum_ite_eq', mem_univ, ite_true, ← sum_mul]
  ring

theorem eval_U₀ (x : Fin (2*n) → ℝ) :
    Form.eval C.U₀ x = C.μ x ^ 2 := by
  simp only [Form.eval, U₀, Read.form, Matrix.of_apply, μ, ← sum_mul, ← mul_sum]
  ring

theorem eval_D₀ (x : Fin (2*n) → ℝ) :
    Form.eval C.D₀ x = Dyadic.W C.m C.q (WithLp.toLp 2 x) :=
  Read.form_haar (dvd_of_eq C.sites.symm) C.qpos.le x

theorem eval_M₀ (x : Fin k → ℝ) :
    Form.eval C.M₀ x = C.σ * Dyadic.W C.d C.p (WithLp.toLp 2 x) := by
  rw [M₀, Form.eval_smul]
  exact congrArg (C.σ * ·) (Read.form_haar (dvd_of_eq C.labels.symm) C.ppos.le x)


theorem eval_P (x : Pair k n → ℝ) : Form.eval C.P x =
    ∑ i : Fin k, ∑ j : Fin (2*n), (C.R (fun t => x (i,t)) j)^2 := by
  rw [P, Form.one_tensor]
  exact sum_congr rfl fun _ _ => C.eval_P₀ _

theorem eval_U (x : Pair k n → ℝ) : Form.eval C.U x =
    ∑ i : Fin k, C.μ (fun t => x (i,t)) ^ 2 := by
  rw [U, Form.one_tensor]
  exact sum_congr rfl fun _ _ => C.eval_U₀ _

theorem eval_Z (x : Pair k n → ℝ) : Form.eval C.Z x =
    ∑ i : Fin k, Form.eval C.Z₀ (fun t => x (i,t)) := Form.one_tensor _ _

theorem eval_D (x : Pair k n → ℝ) : Form.eval C.D x =
    ∑ i : Fin k, Dyadic.W C.m C.q (WithLp.toLp 2 fun t => x (i,t)) := by
  rw [D, Form.one_tensor]
  exact sum_congr rfl fun _ _ => C.eval_D₀ _

theorem eval_lambda (x : Pair k n → ℝ) : Form.eval C.Λ x =
    (∑ i, x i * C.lambda i)^2 := by
  simp only [Form.eval, Read.form, sq, sum_mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [Λ, vecMulVec_apply]
  ring


theorem eval_Z₀ (x : Fin (2*n) → ℝ) :
    Form.eval C.Z₀ x = guards C.scales C.T (Scalar.mask Q n) (WithLp.toLp 2 x) := by
  rw [Z₀, Form.eval_smul, guards]
  congr 1
  let y (i : Fin (2*n)) := Scalar.mask Q n i * x i
  have hh (j : ℕ) (hj : j ∈ C.scales) :
      ‖Dyadic.C (2^(j+1)) (twist (Scalar.mask Q n) (WithLp.toLp 2 x))‖^2 =
        Read.form (Read.matrix (2^(j+1))) y := by
    have hd : 2^(j+1) ∣ 2*n := (pow_dvd_pow _ (mem_range.mp (C.subset hj))).trans (dvd_of_eq C.sites.symm)
    exact (Read.form_matrix (by positivity) hd y).symm
  rw [sum_congr rfl hh]
  simp only [Form.eval, Read.form, Matrix.sum_apply, Matrix.of_apply, mul_sum]
  rw [sum_comm (s := C.scales)]
  apply sum_congr rfl
  intro i _
  rw [sum_comm (s := C.scales)]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by unfold y; ring

theorem P₀_nonneg : 0 ≤ C.P₀ := Form.gram_nonneg _

theorem U₀_nonneg : 0 ≤ C.U₀ := by
  apply Form.nonneg_of_eval
  · rw [IsHermitian]
    ext i j
    simp [U₀]
  · intro x
    rw [eval_U₀]
    exact sq_nonneg _

theorem Z₀_nonneg : 0 ≤ C.Z₀ := by
  apply Form.nonneg_of_eval
  · rw [IsHermitian]
    ext i j
    simp only [Z₀, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.sum_apply,
      Matrix.of_apply, star_trivial]
    congr 1
    apply sum_congr rfl
    intro l _
    unfold Read.matrix
    rw [mul_comm (Scalar.mask Q n j)]
    simp only [eq_comm]
  · intro x
    rw [eval_Z₀, guards]
    positivity

theorem M₀_nonneg : 0 ≤ C.M₀ := by
  have := C.ppos
  exact Form.scale_nonneg (by unfold σ; positivity) (Form.main_nonneg _)

theorem P_nonneg : 0 ≤ C.P := Form.tensor_nonneg Form.nonneg_one C.P₀_nonneg
theorem U_nonneg : 0 ≤ C.U := Form.tensor_nonneg Form.nonneg_one C.U₀_nonneg
theorem D_nonneg : 0 ≤ C.D := Form.tensor_nonneg Form.nonneg_one (Form.main_nonneg _)
theorem M_nonneg : 0 ≤ C.M := Form.tensor_nonneg C.M₀_nonneg C.U₀_nonneg
theorem Z_nonneg : 0 ≤ C.Z := Form.tensor_nonneg Form.nonneg_one C.Z₀_nonneg

end SCSUpdate.SharpModel.Config
