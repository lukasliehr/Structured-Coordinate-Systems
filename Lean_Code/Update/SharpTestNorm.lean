module

public import Lean_Code.Update.SharpTestBase

@[expose] public section

/-! A lower bound for the full quadratic form, including all finite sizes.
The matrix square root realizes the model norm as an actual Euclidean norm. -/
noncomputable section
open Finset Matrix
open scoped MatrixOrder Kronecker
namespace SCSUpdate.SharpModel.Config
open Form
variable {k n r Q : ℕ} [NeZero Q] (C : Config k n r Q)

lemma PU_half : (1/2:ℝ) • (1 : Form (Fin (2*n))) ≤ C.P₀ + C.U₀ := by
  apply le_of_eval (isHermitian_one.smul (by simp))
    (Matrix.nonneg_iff_posSemidef.mp (add_nonneg C.P₀_nonneg C.U₀_nonneg)).isHermitian
  intro x
  rw [eval_smul,eval_one,eval_add,C.eval_P₀,C.eval_U₀]
  have h (i) : (1/2:ℝ)*x i^2 ≤ C.R x i^2 + C.μ x^2 * C.b i^2 := by
    unfold R
    nlinarith [sq_nonneg (x i - 2*C.μ x*C.b i)]
  have he := sum_le_sum (s := univ) fun i _ => h i
  simp only [← mul_sum,sum_add_distrib] at he
  refine he.trans (add_le_add le_rfl (mul_le_of_le_one_right (sq_nonneg _) ?_))
  have hb := sq_le_sq₀ (norm_nonneg C.b) zero_le_one |>.mpr C.norm_b
  simpa only [PiLp.norm_sq_eq_of_L2,Real.norm_eq_abs,sq_abs,one_pow] using hb

lemma D_lower : C.ρ • (1 : Form (Pair k n)) ≤ C.D := by
  have hh : C.ρ • (1 : Form (Fin (2*n))) ≤ C.D₀ := by
    apply le_of_eval (isHermitian_one.smul (show IsSelfAdjoint C.ρ from star_trivial _))
      (Matrix.nonneg_iff_posSemidef.mp (show 0 ≤ C.D₀ from main_nonneg _)).isHermitian
    intro x
    rw [eval_smul,eval_one,C.eval_D₀]
    have he := Dyadic.W_lower (dvd_of_eq C.sites.symm) C.qpos.le C.qhi.le (WithLp.toLp 2 x)
    simpa only [ρ,PiLp.norm_sq_eq_of_L2,Real.norm_eq_abs,sq_abs,WithLp.ofLp_toLp] using he
  have h := tensor_mono_right (nonneg_one (I := Fin k)) hh
  rw [kronecker_smul,one_kronecker_one] at h
  exact h

lemma core_lower : (C.ρ/2) • (1 : Form (Pair k n × Pair k n)) ≤ C.core := by
  have hh := tensor_mono_right (nonneg_one (I := Fin k)) C.PU_half
  rw [kronecker_smul,one_kronecker_one,kronecker_add] at hh
  have hρ : 0 ≤ C.ρ := pow_nonneg C.qpos.le _
  have hu : C.ρ ≤ 1 := pow_le_one₀ C.qpos.le C.qhi.le
  have hg := tensor_mono_right (nonneg_one (I := Pair k n)) hh
  rw [kronecker_smul,one_kronecker_one,kronecker_add] at hg
  have hw := scale_mono hρ hg
  rw [smul_smul,← div_eq_mul_one_div,smul_add] at hw
  refine hw.trans (add_le_add ?_ ?_)
  · have h₁ := scalar_mono hu (tensor_nonneg (nonneg_one (I := Pair k n)) C.P_nonneg)
    rw [one_smul] at h₁
    exact h₁
  · rw [← smul_kronecker]
    exact tensor_mono_left C.D_lower C.U_nonneg

lemma total_lower : (C.ρ/2) • (1 : Form (Col k n r)) ≤ C.total := by
  have hh := tensor_mono_left C.core_lower (nonneg_one (I := Fin r))
  rw [smul_kronecker,one_kronecker_one] at hh
  refine hh.trans (le_trans ?_ (le_add_of_nonneg_right C.guard_nonneg))
  refine le_trans ?_ (le_add_of_nonneg_right
    (tensor_nonneg (tensor_nonneg C.M_nonneg C.M_nonneg) C.last_nonneg))
  exact le_add_of_nonneg_right (scale_nonneg (sq_nonneg _)
    (tensor_nonneg (tensor_nonneg C.P_nonneg C.M_nonneg) nonneg_one))

lemma V_definite (x : Col k n r → ℝ) (hx : C.V x = 0) : x = 0 := by
  have hh := eval_mono C.total_lower x
  rw [← C.V_sq,hx,eval_smul,eval_one] at hh
  have hp : 0 < C.ρ := pow_pos C.qpos _
  have ht : (∑ i, x i ^ 2) = 0 := by
    apply le_antisymm _ (sum_nonneg fun _ _ => sq_nonneg _)
    exact le_of_mul_le_mul_left (by simpa using hh) (half_pos hp)
  exact funext fun i => sq_eq_zero_iff.mp
    ((sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp ht i (mem_univ i))


lemma V_norm (x : Col k n r → ℝ) :
    C.V x = ‖(WithLp.toLp 2 (CFC.sqrt C.total *ᵥ x) : EuclideanSpace ℝ (Col k n r))‖ := by
  let T := CFC.sqrt C.total
  have he : Tᵀ = T := by
    rw [← conjTranspose_eq_transpose_of_trivial,← star_eq_conjTranspose]
    exact (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg C.total)).star_eq
  have hsq : T * T = C.total := CFC.sqrt_mul_sqrt_self _ C.total_nonneg
  apply (sq_eq_sq₀ (C.V_nonneg _) (norm_nonneg _)).mp
  rw [V_sq,eval_eq,star_trivial,← hsq,← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose,he,
    EuclideanSpace.norm_sq_eq]
  rw [hsq]
  simp only [dotProduct,T,Real.norm_eq_abs,sq_abs]
  simp only [sq]

lemma V_add (x y : Col k n r → ℝ) : C.V (x+y) ≤ C.V x + C.V y := by
  rw [V_norm,V_norm,V_norm,mulVec_add]
  exact norm_add_le (WithLp.toLp 2 _ : EuclideanSpace ℝ _) (WithLp.toLp 2 _)

lemma V_smul (t : ℝ) (x : Col k n r → ℝ) : C.V (t • x) = |t| * C.V x := by
  rw [V_norm,V_norm,mulVec_smul,← Real.norm_eq_abs,← norm_smul]
  rfl

end SCSUpdate.SharpModel.Config
