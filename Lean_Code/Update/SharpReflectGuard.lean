module

public import Lean_Code.Update.SharpReflectCore

@[expose] public section

/-! Guards are estimated along each column using the weighted energy and
along the one modified row using its ordinary Euclidean norm. -/
noncomputable section
open Finset Matrix
open scoped MatrixOrder Kronecker
namespace SCSUpdate.SharpModel.Config
open Form
variable {k n r Q : ℕ} [NeZero Q] (C : Config k n r Q)
local notation "I" => Fin (2*n)
variable {γ : ℝ} (h : C.Small γ)

lemma neg_form {G : Type} [Fintype G] (A : Form G) (x : G → ℝ) :
    eval A (fun i => -x i) = eval A x := by
  simp [eval,Read.form]

include h
lemma flip_guard (t : ℕ) (x : I → ℝ) :
    eval C.Z₀ (flip t x) - eval C.Z₀ x ≤ 9408*γ*eval C.D₀ x := by
  have he : Even Q := ⟨8*(2*n),by linarith [C.period]⟩
  have ha := Scalar.mask_alternating he C.sites C.m2
  have hh := Dyadic.guards_flip (dvd_of_eq C.sites.symm) C.qlo (by linarith [C.qhi])
    (by linarith [C.m2] : 0 < C.m) ha t (WithLp.toLp 2 x) C.subset C.T
  rw [C.eval_Z₀,C.eval_Z₀,C.eval_D₀]
  refine (le_abs_self _).trans (hh.trans ?_)
  rw [← mul_assoc,mul_comm _ (9408:ℝ)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.guard (by norm_num))
    (Dyadic.W_nonneg _ C.qpos.le _)

lemma isolated_guard (t : I) (x : I → ℝ) :
    eval C.Z₀ (fun i => if i = t then -x i else x i) - eval C.Z₀ x ≤ 30000*γ*eval C.D₀ x := by
  have hh : (fun i => if i = t then -x i else x i) = flip (t.val+1) (flip t.val x) := by
    funext i
    unfold flip
    split_ifs <;> first | simp | omega
    all_goals omega
  rw [hh]
  have hp := eval_nonneg C.Dpos x
  have he : eval C.D₀ (flip t x) ≤ 2*eval C.D₀ x := by
    linarith [C.flip_D h t.val x,mul_le_mul_of_nonneg_right h.small hp]
  linarith [C.flip_guard h t.val x,C.flip_guard h (t.val+1) (flip t x),
    mul_le_mul_of_nonneg_left he h.pos.le,mul_nonneg h.pos.le hp]

lemma column_guard (x y : Patch n → ℝ)
    (hy : ∀ j, eval C.Z₀ (fun i => y (i,j)) - eval C.Z₀ (fun i => x (i,j)) ≤
      30000*γ*eval C.D₀ (fun i => x (i,j))) :
    eval (C.Z₀ ⊗ₖ (1 : Form I)) y - eval (C.Z₀ ⊗ₖ (1 : Form I)) x ≤
      60000*γ*eval C.baseForm x := by
  have he := eval_mono C.lower_D x
  rw [tensor_one,eval_smul] at he
  rw [tensor_one,tensor_one,← sum_sub_distrib]
  refine (sum_le_sum (fun j _ => hy j)).trans ?_
  rw [← mul_sum]
  linarith [mul_le_mul_of_nonneg_left he h.pos.le]


lemma horizontal_local (t : I) (x : Patch n → ℝ) :
    eval C.localForm (horizontal t x) ≤ (1+3000000*γ) * eval C.localForm x := by
  have hc := C.column_guard h x (horizontal t x) (fun j => by
    refine (C.flip_guard h t.val (fun i => x (i,j))).trans ?_
    linarith [mul_nonneg h.pos.le (eval_nonneg C.Dpos (fun i => x (i,j)))])
  have he : eval ((1 : Form I) ⊗ₖ C.Z₀) (horizontal t x) = eval ((1 : Form I) ⊗ₖ C.Z₀) x := by
    rw [one_tensor,one_tensor]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i < t
    · simp only [horizontal,hi,ite_true]
      exact neg_form _ _
    · simp [horizontal,hi]
  have hg := mul_nonneg h.pos.le (eval_nonneg C.guardForm_pos x)
  rw [localForm,eval_add,eval_add,guardForm,eval_add,eval_add,he]
  rw [guardForm,eval_add] at hg
  linarith [C.horizontal_base h t x,mul_nonneg h.pos.le (eval_nonneg C.baseForm_pos x)]

lemma partial_local (t : I) (v : ℕ) (x : Patch n → ℝ) :
    eval C.localForm (partialRow t v x) ≤ (1+3000000*γ) * eval C.localForm x := by
  have hc := C.column_guard h x (partialRow t v x) (fun j => by
    by_cases hj : j.val < v
    · simp only [partialRow,hj,and_true]
      exact C.isolated_guard h t _
    · simp only [partialRow,hj,and_false,ite_false,sub_self]
      exact mul_nonneg (by have := h.pos; positivity) (eval_nonneg C.Dpos _))
  have he : eval ((1 : Form I) ⊗ₖ C.Z₀) (partialRow t v x) - eval ((1 : Form I) ⊗ₖ C.Z₀) x ≤
      2500000*γ*eval C.baseForm x := by
    rw [one_tensor,one_tensor,← sum_sub_distrib,sum_eq_single t]
    · simp only [partialRow, true_and]
      refine (C.flip_guard h v (fun j => x (t,j))).trans ?_
      have hl := (eval_mono C.D₀_upper _).trans (C.row_bound_sq x t)
      linarith [mul_le_mul_of_nonneg_left hl h.pos.le,mul_nonneg h.pos.le (eval_nonneg C.baseForm_pos x)]
    · intro i _ hi
      simp [partialRow,hi]
    · simp
  have hg := mul_nonneg h.pos.le (eval_nonneg C.guardForm_pos x)
  rw [localForm,eval_add,eval_add,guardForm,eval_add,eval_add]
  rw [guardForm,eval_add] at hg
  linarith [C.row_base h t v x,mul_nonneg h.pos.le (eval_nonneg C.baseForm_pos x)]

end SCSUpdate.SharpModel.Config
