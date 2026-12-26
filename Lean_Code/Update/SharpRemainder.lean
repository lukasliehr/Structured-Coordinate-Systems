module

public import Lean_Code.Update.SharpReflectBase
public import Lean_Code.Update.SharpTest

@[expose] public section

/-! The two nonlocal terms in a site or row cut. On an array supported at
one label pair the two label matrices can be replaced by their diagonal
entries. Positivity then bounds the change in energy of an arbitrary input. -/

noncomputable section
open Finset Matrix
open scoped MatrixOrder Kronecker
namespace SCSUpdate.SharpModel.Config
open Form
variable {k n r Q : ℕ} [NeZero Q] (C : Config k n r Q) {γ ω : ℝ}

def remainder : Form (Col k n r) :=
  C.B^2 • ((C.P ⊗ₖ C.M) ⊗ₖ (1 : Form (Fin r))) +
  ((C.M ⊗ₖ C.M) ⊗ₖ ((1 : Form (Fin r)) + C.H^2 • C.J))

lemma remainder_nonneg : 0 ≤ C.remainder :=
  add_nonneg
    (scale_nonneg (sq_nonneg _) (tensor_nonneg (tensor_nonneg C.P_nonneg C.M_nonneg) nonneg_one))
    (tensor_nonneg (tensor_nonneg C.M_nonneg C.M_nonneg) C.last_nonneg)

lemma remainder_le_total : C.remainder ≤ C.total := by
  refine le_trans ?_ (le_add_of_nonneg_right C.guard_nonneg)
  rw [W,add_assoc]
  exact le_add_of_nonneg_left (tensor_nonneg C.core_nonneg nonneg_one)

private def compressed (j₁ j₂ : Fin k) : Form (Col k n r) :=
  (C.B^2 * C.M₀ j₂ j₂) • ((C.P ⊗ₖ C.U) ⊗ₖ (1 : Form (Fin r))) +
  (C.M₀ j₁ j₁ * C.M₀ j₂ j₂) • ((C.U ⊗ₖ C.U) ⊗ₖ ((1 : Form (Fin r)) + C.H^2 • C.J))

private lemma compressed_eq (j₁ j₂ : Fin k) (v : Col k n r → ℝ)
    (hv : ∀ i, v i ≠ 0 → i.1.1.1 = j₁ ∧ i.1.2.1 = j₂) :
    eval C.remainder v = eval (C.compressed j₁ j₂) v := by
  unfold eval Read.form
  refine sum_congr rfl fun i _ => sum_congr rfl fun l _ => ?_
  by_cases hi : v i = 0
  · simp [hi]
  by_cases hl : v l = 0
  · simp [hl]
  obtain ⟨hi₁,hi₂⟩ := hv i hi
  obtain ⟨hl₁,hl₂⟩ := hv l hl
  rcases i with ⟨⟨⟨i₁, a⟩,⟨i₂,b⟩⟩,u⟩
  rcases l with ⟨⟨⟨l₁, c⟩,⟨l₂,d⟩⟩,v⟩
  dsimp only at hi₁ hi₂ hl₁ hl₂
  simp only [remainder,compressed,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    kronecker_apply,M,U,hi₁,hi₂,hl₁,hl₂,Matrix.one_apply_eq,one_mul]
  ring

private lemma compressed_le (h : C.Small γ) (j₁ j₂ : Fin k) :
    C.compressed j₁ j₂ ≤
      (C.B^2 * (2*C.σ) * 4 + (2*C.σ)*(2*C.σ) * (4*(1+C.H^2))) • (1 : Form (Col k n r)) := by
  have hp := tensor_mono_right (nonneg_one (I := Fin k))
    ((le_add_of_nonneg_right C.U₀_nonneg).trans (C.PU_upper h))
  have hu := tensor_mono_right (nonneg_one (I := Fin k))
    ((le_add_of_nonneg_left C.P₀_nonneg).trans (C.PU_upper h))
  rw [kronecker_smul, one_kronecker_one] at hp hu
  have hpu := tensor_mono hp hu C.P_nonneg C.U_nonneg
  have huu := tensor_mono hu hu C.U_nonneg C.U_nonneg
  have hlast : (1 : Form (Fin r)) + C.H^2 • C.J ≤ (1+C.H^2) • (1 : Form (Fin r)) := by
    have hj : C.J ≤ (1 : Form (Fin r)) := by
      refine le_of_eval (Matrix.nonneg_iff_posSemidef.mp C.J_nonneg).isHermitian isHermitian_one
        fun x => ?_
      rw [C.eval_J,eval_one]
      exact sub_le_self _ (sq_nonneg _)
    rw [add_smul,one_smul]
    exact add_le_add le_rfl (scale_mono (sq_nonneg _) hj)
  have he := tensor_mono_left hpu (nonneg_one (I := Fin r))
  have hf := tensor_mono huu hlast (tensor_nonneg C.U_nonneg C.U_nonneg) C.last_nonneg
  simp only [smul_kronecker,kronecker_smul,one_kronecker_one,smul_smul] at he hf
  have hn (j : Fin k) : 0 ≤ C.M₀ j j :=
    (Matrix.nonneg_iff_posSemidef.mp C.M₀_nonneg).diag_nonneg
  have hh (j : Fin k) := C.M₀_diag h j
  have h1 := mul_le_mul_of_nonneg_left (hh j₂) (sq_nonneg C.B)
  have h2 := mul_le_mul (hh j₁) (hh j₂) (hn j₂) ((hn j₁).trans (hh _))
  rw [compressed,add_smul]
  refine add_le_add ?_ ?_
  · refine (scalar_mono h1 (tensor_nonneg (tensor_nonneg C.P_nonneg C.U_nonneg) nonneg_one)).trans ?_
    have ht := scale_mono ((mul_nonneg (sq_nonneg _) (hn _)).trans h1) he
    rw [smul_smul] at ht
    convert ht using 2 <;> first | rfl | ring
  · refine (scalar_mono h2 (tensor_nonneg (tensor_nonneg C.U_nonneg C.U_nonneg) C.last_nonneg)).trans ?_
    have ht := scale_mono ((mul_nonneg (hn _) (hn _)).trans h2) hf
    rw [smul_smul] at ht
    convert ht using 2 <;> first | rfl | ring


private lemma coefficient_bound (h : C.Small γ) :
    C.B^2 * (2*C.σ) * 4 + (2*C.σ)*(2*C.σ) * (4*(1+C.H^2)) ≤ 16 * γ * C.ρ := by
  have hρ : 0 < C.ρ := pow_pos C.qpos _
  have hρ1 : C.ρ ≤ 1 := pow_le_one₀ C.qpos.le C.qhi.le
  have hs : 0 ≤ C.σ := by have := C.ppos; unfold σ; positivity
  have hm := (div_le_iff₀ hρ).mp h.labels
  have hs' : C.σ ≤ 1 := by
    have hu := mul_le_of_le_one_left hρ.le (h.small.trans (by norm_num : (1:ℝ)/10000 ≤ 1))
    have ht := le_mul_of_one_le_left hs (by nlinarith : 1 ≤ 1+C.H^2+C.B^2)
    exact ht.trans (hm.trans (hu.trans hρ1))
  have hh := mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hs hs')
    (by positivity : 0 ≤ 1+C.H^2)
  linarith [mul_nonneg (sq_nonneg C.B) hs]

private lemma input_bound (x y : Col k n r → ℝ) (ha : ∀ i, |y i| = |x i|) :
    eval 1 (y-x) ≤ 4 * eval (1 : Form (Col k n r)) x := by
  rw [eval_one,eval_one,mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hh : y i ^ 2 = x i ^ 2 := by rw [← sq_abs, ha, sq_abs]
  rw [Pi.sub_apply]
  nlinarith [sq_nonneg (x i + y i)]

lemma remainder_edit (h : C.Small γ) (j₁ j₂ : Fin k) (x y : Col k n r → ℝ)
    (hoff : ∀ i, ¬ (i.1.1.1 = j₁ ∧ i.1.2.1 = j₂) → y i = x i)
    (ha : ∀ i, |y i| = |x i|) :
    eval C.remainder (y-x) ≤ 128 * γ * C.V x ^ 2 := by
  have hs (i : Col k n r) (hi : (y-x) i ≠ 0) : i.1.1.1 = j₁ ∧ i.1.2.1 = j₂ :=
    by_contra fun hh => hi (sub_eq_zero.mpr (hoff i hh))
  have hρ : 0 < C.ρ := pow_pos C.qpos _
  have hg := h.pos
  have hh := eval_mono (C.compressed_le h j₁ j₂) (y-x)
  rw [eval_smul] at hh
  rw [C.compressed_eq _ _ _ hs]
  refine hh.trans ((mul_le_mul (C.coefficient_bound h) (input_bound x y ha)
    (eval_nonneg nonneg_one _) (by positivity)).trans ?_)
  have ht := eval_mono C.total_lower x
  rw [eval_smul,← C.V_sq] at ht
  linarith only [mul_le_mul_of_nonneg_left ht hg.le]

/-- Young's inequality for the cross term, obtained by evaluating the
positive form at the difference ω x/32 − (y−x). -/
private lemma eval_increment {I : Type} [Fintype I] (A : Form I) (hA : 0 ≤ A)
    (t : ℝ) (x y : I → ℝ) :
    t * eval A y ≤ (t+t^2) * eval A x + (1+t) * eval A (y-x) := by
  have h := eval_nonneg hA (t • x - (y-x))
  have he : eval A (t • x - (y-x)) =
      (t+t^2) * eval A x + (1+t) * eval A (y-x) - t * eval A y := by
    simp only [eval,Read.form,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_sum,
      ← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring
  exact sub_nonneg.mp (he ▸ h)

theorem remainder_bound (h : C.Small γ) (hw : 0 < ω) (hw' : ω ≤ 1/8)
    (hg : γ ≤ (ω/1000000000)^2) (j₁ j₂ : Fin k) (x y : Col k n r → ℝ)
    (hoff : ∀ i, ¬ (i.1.1.1 = j₁ ∧ i.1.2.1 = j₂) → y i = x i)
    (ha : ∀ i, |y i| = |x i|) :
    eval C.remainder y ≤ eval C.remainder x + (ω/16)*C.V x ^ 2 := by
  let t := ω/32
  have ht : 0 < t := by unfold t; positivity
  have ht' : 1+t ≤ 2 := by unfold t; linarith
  have hc : (1+t) * (128*γ) ≤ t^2 := by
    refine (mul_le_mul_of_nonneg_right ht' (by have := h.pos; positivity : 0 ≤ 128*γ)).trans ?_
    unfold t
    nlinarith [sq_nonneg ω]
  have hx : eval C.remainder x ≤ C.V x^2 :=
    (eval_mono C.remainder_le_total x).trans_eq (C.V_sq x).symm
  have he := mul_le_mul_of_nonneg_left (C.remainder_edit h j₁ j₂ x y hoff ha)
    (by positivity : 0 ≤ 1+t)
  have he' := mul_le_mul_of_nonneg_right hc (sq_nonneg (C.V x))
  have hh := mul_le_mul_of_nonneg_left hx (sq_nonneg t)
  have hi := eval_increment C.remainder C.remainder_nonneg t x y
  apply le_of_mul_le_mul_left _ ht
  rw [show ω/16 = 2*t by unfold t; ring]
  linarith only [he,he',hh,hi]

end SCSUpdate.SharpModel.Config
