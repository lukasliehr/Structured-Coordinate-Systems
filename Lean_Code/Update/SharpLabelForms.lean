module

public import Lean_Code.Update.SharpTestBase
public import Lean_Code.Update.SharpModelCuts

@[expose] public section

/-! Label sign changes viewed as congruences of positive semidefinite forms.
A single label cut affects only the label Haar energy. -/
noncomputable section
set_option autoImplicit false
open Finset Matrix
open scoped MatrixOrder Kronecker
namespace SCSUpdate.SharpModel
open Form

namespace Label

variable {I J : Type} [Fintype I] [Fintype J] {s : I → ℝ} {a : ℝ} {A B : Form I}

def changeSign (s : I → ℝ) (A : Form I) : Form I :=
  Matrix.of fun i j => s i * s j * A i j

def Controls (a : ℝ) (s : I → ℝ) (A : Form I) : Prop :=
  changeSign s A ≤ a • A

theorem eval_change (s : I → ℝ) (A : Form I) (x : I → ℝ) :
    eval (changeSign s A) x = eval A (s*x) := by
  simp only [eval, Read.form, changeSign, Matrix.of_apply, Pi.mul_apply]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem Controls.apply (h : Controls a s A) (x : I → ℝ) :
    eval A (s*x) ≤ a * eval A x := by
  simpa only [eval_change, eval_smul] using eval_mono h x

theorem of_eval (ha : 0 ≤ a) (hA : 0 ≤ A)
    (h : ∀ x, eval A (s*x) ≤ a * eval A x) : Controls a s A := by
  have hh := (Matrix.nonneg_iff_posSemidef.mp hA).isHermitian
  refine le_of_eval ?_ (Matrix.nonneg_iff_posSemidef.mp (scale_nonneg ha hA)).isHermitian ?_
  · rw [IsHermitian]
    ext i j
    have he := hh.apply i j
    simp only [star_trivial] at he
    simp only [changeSign, conjTranspose_apply, Matrix.of_apply, star_trivial]
    rw [mul_comm (s j), he]
  · intro x
    rw [eval_change, eval_smul]
    exact h x

omit [Fintype I] in
theorem Controls.add (h : Controls a s A) (h' : Controls a s B) : Controls a s (A+B) := by
  have he : changeSign s (A+B) = changeSign s A + changeSign s B := by
    ext i j
    simp [changeSign,mul_add]
  rw [Controls, he, smul_add]
  exact add_le_add h h'

omit [Fintype I] in
theorem Controls.scale (h : Controls a s A) {c : ℝ} (hc : 0 ≤ c) :
    Controls a s (c • A) := by
  have he : changeSign s (c • A) = c • changeSign s A := by
    ext i j
    simp [changeSign,mul_left_comm]
  rw [Controls, he, smul_comm a c]
  exact scale_mono hc h

theorem Controls.left (h : Controls a s A) {D : Form J} (hD : 0 ≤ D) :
    Controls a (fun i : I × J => s i.1) (A ⊗ₖ D) := by
  have he : changeSign (fun i : I × J => s i.1) (A ⊗ₖ D) = (changeSign s A) ⊗ₖ D := by
    ext i j
    simp [changeSign,mul_assoc]
  rw [Controls, he, ← smul_kronecker]
  exact tensor_mono_left h hD

theorem Controls.right (h : Controls a s A) {D : Form J} (hD : 0 ≤ D) :
    Controls a (fun i : J × I => s i.2) (D ⊗ₖ A) := by
  have he : changeSign (fun i : J × I => s i.2) (D ⊗ₖ A) = D ⊗ₖ (changeSign s A) := by
    ext i j
    simp [changeSign,mul_left_comm]
  rw [Controls, he, ← kronecker_smul]
  exact tensor_mono_right hD h

theorem identity [DecidableEq I] (ha : 1 ≤ a) (hs : ∀ i, s i ^ 2 = 1) :
    Controls a s 1 := by
  refine of_eval (zero_le_one.trans ha) nonneg_one fun x => ?_
  rw [eval_one, eval_one]
  simp only [Pi.mul_apply, mul_pow, hs, one_mul]
  exact le_mul_of_one_le_left (sum_nonneg fun _ _ => sq_nonneg _) ha

def cut (t : ℕ) {k : ℕ} (i : Fin k) : ℝ := if i.val < t then -1 else 1

theorem cut_sq (t : ℕ) {k : ℕ} (i : Fin k) : cut t i ^ 2 = 1 := by
  unfold cut
  split <;> norm_num

end Label

namespace Config
open Label
variable {k n r Q : ℕ} [NeZero Q] (C : Config k n r Q)

def changeCost := 1 + 576 * (C.p - 1)

theorem one_changeCost : 1 ≤ C.changeCost := by unfold changeCost; linarith [C.plo]

theorem cut_M₀ (t : ℕ) : Controls C.changeCost (cut t) C.M₀ := by
  refine of_eval (zero_le_one.trans C.one_changeCost) C.M₀_nonneg fun x => ?_
  have hp := C.ppos
  have hσ : 0 ≤ C.σ := by unfold σ; positivity
  have he : WithLp.toLp 2 (cut t * x) = Dyadic.flipAt t (WithLp.toLp 2 x) := by
    ext i
    rw [Dyadic.flipAt_apply]
    by_cases h : i.val < t <;> simp [cut,h]
  rw [eval_M₀,eval_M₀, he, mul_left_comm C.changeCost]
  apply mul_le_mul_of_nonneg_left _ hσ
  have h := (abs_le.mp (Dyadic.W_flipAt (dvd_of_eq C.labels.symm)
    (by linarith [C.plo] : 8/9 ≤ C.p) C.phi t (WithLp.toLp 2 x))).2
  rw [abs_of_pos (sub_pos.mpr C.plo)] at h
  unfold changeCost
  linarith

theorem cut_total (t : ℕ) :
    Controls C.changeCost (fun i : Col k n r => cut t i.1.1.1) C.total ∧
    Controls C.changeCost (fun i : Col k n r => cut t i.1.2.1) C.total := by
  let s (i : Pair k n) := cut t i.1
  have h := Label.identity C.one_changeCost (cut_sq t (k := k))
  have hI : Controls C.changeCost s 1 := Label.identity C.one_changeCost fun _ => cut_sq _ _
  have hP : Controls C.changeCost s C.P := h.left C.P₀_nonneg
  have hU : Controls C.changeCost s C.U := h.left C.U₀_nonneg
  have hD : Controls C.changeCost s C.D := h.left (Form.main_nonneg _)
  have hZ : Controls C.changeCost s C.Z := h.left C.Z₀_nonneg
  have hM : Controls C.changeCost s C.M := (C.cut_M₀ t).left C.U₀_nonneg
  have h1 := nonneg_one (I := Fin r)
  have h2 := nonneg_one (I := Pair k n)
  constructor
  · have hc := (hI.left C.P_nonneg).add (hD.left C.U_nonneg)
    have hw := ((hc.left h1).add (((hP.left C.M_nonneg).left h1).scale (sq_nonneg C.B))).add
      ((hM.left C.M_nonneg).left C.last_nonneg)
    exact hw.add (((hZ.left h2).add (hI.left C.Z_nonneg)).left h1)
  · have hc := (hP.right h2).add (hU.right C.D_nonneg)
    have hw := ((hc.left h1).add (((hM.right C.P_nonneg).left h1).scale (sq_nonneg C.B))).add
      ((hM.right C.M_nonneg).left C.last_nonneg)
    exact hw.add (((hI.right C.Z_nonneg).add (hZ.right h2)).left h1)

end Config
end SCSUpdate.SharpModel
