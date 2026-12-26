module

public import Lean_Code.Update.SharpTestNorm

@[expose] public section

/-! The final constant Haar mode dominates the rank-one central reading.
Tensoring this comparison twice controls both the norm of the scalar
functional and the component orthogonal to its direction. -/
noncomputable section
open Finset Matrix
open scoped MatrixOrder Kronecker
namespace SCSUpdate.SharpModel.Config
open Form
variable {k n r Q : ℕ} [NeZero Q] (C : Config k n r Q)

def avgForm (k n : ℕ) : Form (Fin k) := Matrix.of fun _ _ => (2*(n:ℝ))⁻¹

lemma avg_le : avgForm k n ≤ C.M₀ := by
  apply le_of_eval _ (Matrix.nonneg_iff_posSemidef.mp C.M₀_nonneg).isHermitian
  · intro x
    have hh : eval (avgForm k n) x = (2*(n:ℝ))⁻¹ * (∑ i, x i)^2 := by
      simp only [eval,avgForm,Read.form,Matrix.of_apply,← sum_mul,← mul_sum]
      ring
    let y : Dyadic.Vec k := WithLp.toLp 2 x
    have he (i : Fin k) : Dyadic.C (2^C.d) y i = (k:ℝ)⁻¹ * ∑ j, x j := by
      rw [Dyadic.C_apply,← C.labels]
      have h : Dyadic.cell k k (i.val / k) = univ := by
        ext j
        simp [Nat.div_eq_of_lt i.isLt,Nat.div_eq_of_lt j.isLt]
      rw [h]
    have hu : ‖Dyadic.C (2^C.d) y‖^2 = (k:ℝ) * ((k:ℝ)⁻¹ * ∑ j, x j)^2 := by
      simp only [PiLp.norm_sq_eq_of_L2,he,Real.norm_eq_abs,sq_abs,sum_const,card_univ,
        Fintype.card_fin,nsmul_eq_mul]
    rw [hh,eval_M₀]
    have hn := C.hn
    have hk := C.hk
    have hp := C.ppos
    have hσ : 0 ≤ C.σ := by unfold σ; positivity
    have hl : C.p^C.d * ‖Dyadic.C (2^C.d) y‖^2 ≤ Dyadic.W C.d C.p y := by
      have hh := single_le_sum (f := fun j => C.p^j * ‖Dyadic.layers C.d j y‖^2)
        (fun i _ => by positivity) (mem_range.mpr (Nat.lt_succ_self C.d))
      rwa [Dyadic.layers,ite_eq_right (lt_irrefl _)] at hh
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hl hσ)
    rw [hu,σ]
    field_simp
  · rw [IsHermitian]
    ext
    simp [avgForm]

lemma lambda_le : C.Λ ≤ C.M := by
  have he : C.Λ = avgForm k n ⊗ₖ C.U₀ := by
    ext ⟨i,s⟩ ⟨j,t⟩
    simp only [Λ,vecMulVec_apply,lambda,kronecker_apply,avgForm,U₀,Matrix.of_apply]
    have hh : (Real.sqrt (2*(n:ℝ)))⁻¹ ^ 2 = (2*(n:ℝ))⁻¹ := by
      rw [inv_pow,Real.sq_sqrt (by positivity)]
    rw [← hh]
    ring
  rw [he,M]
  exact tensor_mono_left C.avg_le C.U₀_nonneg

lemma lambda_nonneg : 0 ≤ C.Λ := by
  apply nonneg_of_eval
  · rw [IsHermitian]
    ext
    simp [Λ,vecMulVec_apply,mul_comm]
  · intro x
    rw [eval_lambda]
    exact sq_nonneg _


lemma collapse {I J : Type} [Fintype I] [Fintype J] (a : I → ℝ) (F : Form J)
    (x : I × J → ℝ) :
    eval (vecMulVec a a ⊗ₖ F) x = eval F (fun j => ∑ i, x (i,j) * a i) := by
  simp only [eval,Read.form,Fintype.sum_prod_type,kronecker_apply,vecMulVec_apply]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp only [sum_mul_sum]
  simp only [sum_mul]
  rw [sum_comm (f := fun l i => ∑ h, x (i,j) * a i * (x (h,l) * a h) * F j l)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun l _ => sum_congr rfl fun h _ => by ring

lemma eval_center (F : Form (Fin r)) (x : Col k n r → ℝ) :
    eval ((C.Λ ⊗ₖ C.Λ) ⊗ₖ F) x = eval F (C.center x) := by
  let f (z : Pair k n × Pair k n) := C.lambda z.1 * C.lambda z.2
  have he : C.Λ ⊗ₖ C.Λ = vecMulVec f f := by
    ext ⟨i,j⟩ ⟨l,t⟩
    simp only [Λ,kronecker_apply,vecMulVec_apply,f]; ring
  rw [he,collapse]
  congr 1
  funext l
  rw [Fintype.sum_prod_type,center]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [mul_assoc]

lemma center_le (x : Col k n r → ℝ) :
    (∑ l, C.center x l ^ 2) + C.H^2 * eval C.J (C.center x) ≤ C.V x ^ 2 := by
  let F : Form (Fin r) := 1 + C.H^2 • C.J
  have hh : ((C.Λ ⊗ₖ C.Λ) ⊗ₖ F) ≤ C.total := by
    apply le_trans _ (le_add_of_nonneg_right C.guard_nonneg)
    refine (tensor_mono_left (tensor_mono C.lambda_le C.lambda_le C.lambda_nonneg C.lambda_nonneg)
      C.last_nonneg).trans (le_add_of_nonneg_left ?_)
    exact add_nonneg (tensor_nonneg C.core_nonneg nonneg_one) (scale_nonneg (sq_nonneg _)
      (tensor_nonneg (tensor_nonneg C.P_nonneg C.M_nonneg) nonneg_one))
  have hu := eval_mono hh x
  rw [C.eval_center] at hu
  unfold F at hu
  rwa [eval_add,eval_one,eval_smul,← C.V_sq] at hu

lemma center_bound (x : Col k n r → ℝ) : |C.u x| ≤ C.V x := by
  apply le_of_sq_le_sq _ (C.V_nonneg x)
  rw [sq_abs,u_apply]
  have hh := sum_mul_sq_le_sq_mul_sq univ (C.center x) C.direction
  rw [C.direction_unit,mul_one] at hh
  exact hh.trans ((le_add_of_nonneg_right (mul_nonneg (sq_nonneg _)
    (eval_nonneg C.J_nonneg _))).trans (C.center_le x))

lemma center_error (x : Col k n r → ℝ) :
    (∑ j, (C.center x j - C.u x * C.direction j)^2) ≤ (C.V x)^2 / C.H^2 := by
  have hp := C.Hpos
  rw [u_apply,← eval_J_residual,le_div_iff₀ (by positivity),mul_comm]
  exact (le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _)).trans (C.center_le x)

end SCSUpdate.SharpModel.Config
