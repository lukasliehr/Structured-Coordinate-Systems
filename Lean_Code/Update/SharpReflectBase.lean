module

public import Lean_Code.Update.SharpTest
public import Lean_Code.Update.SharpModelProfile
public import Lean_Code.Update.SharpModelRow

@[expose] public section

/-! Local energy estimates shared by the two site reflections. -/
noncomputable section
open Finset Matrix
open scoped MatrixOrder Kronecker InnerProductSpace
namespace SCSUpdate.SharpModel.Config
open Form
variable {k n r Q : ℕ} [NeZero Q] (C : Config k n r Q)

structure Small (γ : ℝ) : Prop where
  pos : 0 < γ
  small : γ ≤ 1 / 10000
  q : 1-C.q ≤ γ
  p : C.p-1 ≤ γ
  close : ‖C.b - Scalar.level n‖ ≤ γ
  guard : C.T^2/(C.scales.card:ℝ) ≤ γ
  labels : (1+C.H^2+C.B^2)*C.σ/C.ρ ≤ γ

variable {γ : ℝ}
local notation "I" => Fin (2*n)

lemma PU_energy (h : C.Small γ) (x : I → ℝ) :
    |eval C.P₀ x + eval C.U₀ x - eval 1 x| ≤ 20 * γ * eval 1 x := by
  let P : Profile (Dyadic.Vec (2*n)) γ :=
    ⟨Scalar.level n,C.b,Scalar.level_norm C.hn,C.norm_b,h.close,by linarith [h.small]⟩
  let v : Dyadic.Vec (2*n) := WithLp.toLp 2 x
  have he : P.μ v = C.μ x := by
    have hn := C.hn
    have hs := C.bsum
    simp only [Profile.μ,P,Scalar.level_apply,PiLp.inner_apply,Real.inner_apply,← mul_sum,v,μ,a]
    field_simp
  have hf (i) : P.R v i = C.R x i := by
    rw [Profile.R,PiLp.sub_apply,PiLp.smul_apply,he]; rfl
  rw [C.eval_P₀,C.eval_U₀,eval_one]
  simpa only [PiLp.norm_sq_eq_of_L2,hf,Real.norm_eq_abs,sq_abs,he,v,WithLp.ofLp_toLp]
    using P.energy v

lemma PU_upper (h : C.Small γ) : C.P₀ + C.U₀ ≤ (2:ℝ) • (1 : Form I) := by
  apply le_of_eval (Matrix.nonneg_iff_posSemidef.mp
    (add_nonneg C.P₀_nonneg C.U₀_nonneg)).isHermitian (isHermitian_one.smul (by simp))
  intro x
  rw [eval_add,eval_smul]
  have hp := eval_nonneg nonneg_one x
  linarith [(abs_le.mp (C.PU_energy h x)).2,mul_le_mul_of_nonneg_right h.small hp]

lemma D₀_upper : C.D₀ ≤ 1 := by
  apply le_of_eval (Matrix.nonneg_iff_posSemidef.mp
    (show 0 ≤ C.D₀ from main_nonneg _)).isHermitian isHermitian_one
  intro x
  rw [C.eval_D₀,eval_one,Dyadic.W_alt (dvd_of_eq C.sites.symm)]
  simp only [PiLp.norm_sq_eq_of_L2,Real.norm_eq_abs,sq_abs]
  have := C.qpos
  exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr C.qhi.le)
    (sum_nonneg fun _ _ => by positivity))

lemma M₀_diag (h : C.Small γ) (i : Fin k) : C.M₀ i i ≤ 2*C.σ := by
  let x : Fin k → ℝ := Pi.single i 1
  let y : Dyadic.Vec k := WithLp.toLp 2 x
  have he : eval C.M₀ x = C.M₀ i i := by simp [eval,Read.form,x,Pi.single_apply,ite_mul,mul_ite]
  have hv : ‖y‖^2 = 1 := by
    simp [y,x]
  have hu := Dyadic.row_change (dvd_of_eq C.labels.symm) (show 8/9 ≤ C.p by linarith [C.plo])
    C.phi i y 0 (by intro j hj; simp [y,x,hj])
  have hz : Dyadic.W C.d C.p (0 : Dyadic.Vec k) = 0 := by
    simpa using le_antisymm (Dyadic.W_upper (dvd_of_eq C.labels.symm) C.plo.le
      (0 : Dyadic.Vec k) |>.trans_eq (by simp)) (Dyadic.W_nonneg _ C.ppos.le _)
  rw [hz,norm_zero,hv,abs_of_pos (sub_pos.mpr C.plo)] at hu
  rw [← he,C.eval_M₀,mul_comm (2:ℝ)]
  have hp := C.ppos
  refine mul_le_mul_of_nonneg_left ?_ (by unfold σ; positivity)
  have hh := mul_le_mul_of_nonneg_right (h.p.trans h.small) (Dyadic.W_nonneg C.d C.ppos.le y)
  change Dyadic.W C.d C.p y ≤ 2
  linarith [(abs_le.mp hu).2]


abbrev Patch (n : ℕ) := Fin (2*n) × Fin (2*n)

def baseForm : Form (Patch n) := (1 : Form I) ⊗ₖ C.P₀ + C.D₀ ⊗ₖ C.U₀
def guardForm : Form (Patch n) := C.Z₀ ⊗ₖ (1 : Form I) + (1 : Form I) ⊗ₖ C.Z₀
def localForm : Form (Patch n) := C.baseForm + C.guardForm

lemma baseForm_pos : 0 ≤ C.baseForm := add_nonneg
  (tensor_nonneg nonneg_one C.P₀_nonneg) (tensor_nonneg (main_nonneg _) C.U₀_nonneg)

lemma guardForm_pos : 0 ≤ C.guardForm := add_nonneg
  (tensor_nonneg C.Z₀_nonneg nonneg_one) (tensor_nonneg nonneg_one C.Z₀_nonneg)

lemma localForm_pos : 0 ≤ C.localForm := add_nonneg C.baseForm_pos C.guardForm_pos

lemma lower_D : C.D₀ ⊗ₖ (1 : Form I) ≤ (2:ℝ) • C.baseForm := by
  have hh := tensor_mono_right (show 0 ≤ C.D₀ from main_nonneg _) C.PU_half
  rw [kronecker_smul,kronecker_add] at hh
  have hg := hh.trans (add_le_add (tensor_mono_left C.D₀_upper C.P₀_nonneg) le_rfl)
  have he := scale_mono (by norm_num : (0:ℝ) ≤ 2) hg
  rw [smul_smul,show (2:ℝ)*(1/2)=1 by norm_num,one_smul] at he
  exact he

def means (x : Patch n → ℝ) (i : I) := C.μ (fun j => x (i,j))

lemma eval_baseForm (x : Patch n → ℝ) : eval C.baseForm x =
    (∑ i, eval C.P₀ (fun j => x (i,j))) + eval C.D₀ (C.means x) := by
  rw [baseForm,eval_add,one_tensor]
  congr 1
  simp only [eval,Read.form,Fintype.sum_prod_type,kronecker_apply,U₀,Matrix.of_apply,means,μ]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma row_bound_sq (x : Patch n → ℝ) (i : I) :
    eval 1 (fun j => x (i,j)) ≤ 256 * eval C.baseForm x := by
  have he := eval_mono C.lower_D x
  rw [eval_smul,tensor_one] at he
  have h (j : I) : x (i,j)^2 ≤ 128 * eval C.D₀ (fun v => x (v,j)) := by
    rw [C.eval_D₀]
    exact Dyadic.point_bound (dvd_of_eq C.sites.symm) C.qlo (by linarith [C.qhi]) (WithLp.toLp 2 (fun v => x (v,j))) i
  have hh := sum_le_sum (s := univ) (fun j _ => h j)
  rw [← mul_sum] at hh
  rw [eval_one]
  linarith

end SCSUpdate.SharpModel.Config
