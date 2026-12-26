module

public import Lean_Code.Update.SharpTestCenter

@[expose] public section

/-! Pure tensor evaluation on the plateau mode. -/
noncomputable section
open Finset Matrix
open scoped MatrixOrder Kronecker
namespace SCSUpdate.SharpModel.Config
open Form

def purePair {I J : Type} (x : I → ℝ) (y : J → ℝ) (p : I × J) := x p.1 * y p.2

lemma pure_eval {I J : Type} [Fintype I] [Fintype J] (A : Form I) (B : Form J)
    (x : I → ℝ) (y : J → ℝ) :
    eval (A ⊗ₖ B) (purePair x y) = eval A x * eval B y := by
  simp only [eval,Read.form,purePair,Fintype.sum_prod_type,kronecker_apply]
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma scalar_eval {I : Type} [Fintype I] (A : Form I) (x : I → ℝ) (t : ℝ) :
    eval A (t • x) = t^2 * eval A x := by
  simp only [eval,Read.form,Pi.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

variable {k n r Q : ℕ} [NeZero Q] (C : Config k n r Q)

def ones (k : ℕ) := fun _ : Fin k => (1:ℝ)
def row := purePair (ones k) C.b.ofLp
def probe := purePair (purePair C.row C.row) C.direction
def unitProbe := (2*(n:ℝ) / (k:ℝ)^2) • C.probe

lemma ones_norm (k : ℕ) : eval 1 (ones k) = k := by simp [eval_one,ones]

lemma row_sq : eval 1 C.row ≤ k := by
  have hh : eval 1 C.b.ofLp ≤ 1 := by
    have hu := (sq_le_sq₀ (norm_nonneg C.b) zero_le_one).mpr C.norm_b
    simpa only [eval_one,PiLp.norm_sq_eq_of_L2,Real.norm_eq_abs,sq_abs,one_pow] using hu
  rw [row, ← one_kronecker_one (m := Fin k) (n := Fin (2*n)),pure_eval,ones_norm]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) hh

lemma mean_b : C.μ C.b.ofLp = 1 := by rw [μ,a,inv_mul_cancel₀ C.bsum.ne']

lemma row_P : eval C.P C.row = 0 := by
  rw [P,row,pure_eval,eval_P₀]
  simp [R,C.mean_b]

lemma row_U : eval C.U C.row = k := by
  rw [U,row,pure_eval,eval_U₀,C.mean_b,ones_norm,one_pow,mul_one]

lemma row_D : eval C.D C.row = k * Dyadic.W C.m C.q C.b := by
  rw [D,row,pure_eval,ones_norm,C.eval_D₀]

lemma row_Z : eval C.Z C.row =
    k * Dyadic.guards C.scales C.T (Scalar.mask Q n) C.b := by
  rw [Z,row,pure_eval,ones_norm,C.eval_Z₀]

lemma row_M : eval C.M C.row = (k:ℝ)^2 / (2*n) := by
  rw [M,row,pure_eval,eval_U₀,C.mean_b,one_pow,mul_one,eval_M₀]
  have hp := C.ppos
  have hn := C.hn
  have hk := C.hk
  have hx : ‖(WithLp.toLp 2 (ones k) : Dyadic.Vec k)‖^2 = (k:ℝ) := by
    simp [PiLp.norm_sq_eq_of_L2,ones]
  apply le_antisymm
  · have hh := Dyadic.W_upper (dvd_of_eq C.labels.symm) C.plo.le (WithLp.toLp 2 (ones k))
    rw [hx] at hh
    refine (mul_le_mul_of_nonneg_left hh (show 0 ≤ C.σ by unfold σ; positivity)).trans_eq ?_
    unfold σ
    field_simp
  · have hh := eval_mono C.avg_le (ones k)
    rw [C.eval_M₀] at hh
    apply le_trans _ hh
    simp [eval,Read.form,ones,avgForm]
    exact le_of_eq (by ring)


lemma row_lambda : ∑ i, C.row i * C.lambda i = -(k:ℝ) * (Real.sqrt (2*(n:ℝ)))⁻¹ := by
  simp only [row,purePair,ones,lambda,Fintype.sum_prod_type,one_mul,← sum_mul,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,a]
  have hs := C.bsum
  field_simp

lemma center_unitProbe : C.center C.unitProbe = C.direction := by
  funext l
  let v (i) := C.row i * C.lambda i
  have he (i j) : (C.unitProbe ((i,j),l)*C.lambda i)*C.lambda j =
      (2*(n:ℝ)/(k:ℝ)^2) * C.direction l * (v i * v j) := by
    simp only [unitProbe,Pi.smul_apply,smul_eq_mul,probe,purePair,v]
    ring
  simp only [center,he,← mul_sum,← sum_mul]
  change 2*(n:ℝ)/(k:ℝ)^2 * C.direction l * ((∑ i, v i) * (∑ j, v j)) = _
  rw [← sq,show (∑ i, v i) = _ from C.row_lambda,mul_pow,neg_sq,inv_pow,
    Real.sq_sqrt (by positivity)]
  have hn := C.hn
  have hk := C.hk
  field_simp

lemma test_function : C.u C.unitProbe = 1 := by
  simp only [u_apply,center_unitProbe,← sq,direction_unit]

lemma direction_last :
    eval ((1:Form (Fin r)) + C.H^2 • C.J) C.direction = 1 := by
  rw [eval_add,eval_one,eval_smul,eval_J]
  simp only [← sq,C.direction_unit,one_pow,sub_self,mul_zero,add_zero]

end SCSUpdate.SharpModel.Config
