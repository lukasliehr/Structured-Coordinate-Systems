module

public import Lean_Code.Update.SharpReflectBase

@[expose] public section

/-! Reflection in the first site coordinate or in part of a single row.
Only one entry of the vector of means changes in the latter case. -/
noncomputable section
open Finset Matrix
open scoped MatrixOrder Kronecker
namespace SCSUpdate.SharpModel.Config
open Form
variable {k n r Q : ℕ} [NeZero Q] (C : Config k n r Q)
local notation "I" => Fin (2*n)
variable {γ : ℝ} (h : C.Small γ)

def flip (t : ℕ) (x : I → ℝ) (i : I) := if i.val < t then -x i else x i
def horizontal (t : I) (x : Patch n → ℝ) (i : Patch n) :=
  if i.1 < t then -x i else x i
def partialRow (t : I) (v : ℕ) (x : Patch n → ℝ) (i : Patch n) :=
  if i.1 = t ∧ i.2.val < v then -x i else x i

lemma flip_sq (t : ℕ) (x : I → ℝ) : eval 1 (flip t x) = eval 1 x := by
  rw [eval_one,eval_one]
  exact sum_congr rfl fun _ _ => by unfold flip; split <;> simp

lemma Dpos : 0 ≤ C.D₀ := main_nonneg _

include h
lemma flip_D (t : ℕ) (x : I → ℝ) :
    eval C.D₀ (flip t x) ≤ eval C.D₀ x + 576*γ*eval C.D₀ x := by
  have he := Dyadic.W_flipAt (dvd_of_eq C.sites.symm) C.qlo (by linarith [C.qhi]) t
    (WithLp.toLp 2 x)
  rw [abs_of_neg (sub_neg.mpr C.qhi)] at he
  rw [C.eval_D₀,C.eval_D₀]
  have hu := mul_le_mul_of_nonneg_right h.q (Dyadic.W_nonneg C.m C.qpos.le (WithLp.toLp 2 x))
  change Dyadic.W C.m C.q (Dyadic.flipAt t (WithLp.toLp 2 x)) ≤ _
  linarith [(abs_le.mp he).2]

lemma horizontal_base (t : I) (x : Patch n → ℝ) :
    eval C.baseForm (horizontal t x) ≤ (1+30000*γ) * eval C.baseForm x := by
  have hu : C.means (horizontal t x) = flip t (C.means x) := by
    funext i
    by_cases hi : i < t
    · simp [horizontal,means,μ,flip,hi,Fin.lt_def.mp hi]
    · simp [horizontal,means,μ,flip,hi,mt Fin.lt_def.mpr hi]
  have hh (i : I) : eval C.P₀ (fun j => horizontal t x (i,j)) =
      eval C.P₀ (fun j => x (i,j)) := by
    by_cases hi : i < t
    · have he := scalar_eval C.P₀ (fun j => x (i,j)) (-1)
      simp only [horizontal,hi,ite_true]
      norm_num at he
      exact he
    · simp [horizontal,hi]
  rw [C.eval_baseForm,C.eval_baseForm,hu]
  simp_rw [hh]
  have hp := sum_nonneg (s := univ) (fun (i : I) _ =>
    eval_nonneg C.P₀_nonneg (fun j => x (i,j)))
  linarith [C.flip_D h t.val (C.means x), mul_nonneg h.pos.le hp,
    mul_nonneg h.pos.le (eval_nonneg C.Dpos (C.means x))]

lemma change_row (t : I) (v : ℕ) (x : Patch n → ℝ) :
    let y := partialRow t v x
    eval C.baseForm y - eval C.baseForm x ≤
      10240*γ*eval C.baseForm x + 576*γ*(eval C.baseForm y + eval C.baseForm x) := by
  intro y
  have he (i : I) (hi : i ≠ t) : (fun j => y (i,j)) = (fun j => x (i,j)) := by
    simp [y,partialRow,hi]
  have ht : (fun j => y (t,j)) = flip v (fun j => x (t,j)) := by simp [y,partialRow]; rfl
  have hμ (i : I) (hi : i ≠ t) : C.means y i = C.means x i := by
    change C.μ (fun j => y (i,j)) = _
    rw [he i hi]; rfl

  let localCost (z : Patch n → ℝ) (i : I) := eval C.P₀ (fun j => z (i,j)) + eval C.U₀ (fun j => z (i,j))
  have hs (z) : (∑ i, localCost z i) + (eval C.D₀ (C.means z) - eval 1 (C.means z)) =
      eval C.baseForm z := by
    simp only [localCost,sum_add_distrib,eval_U₀,eval_one,means,C.eval_baseForm]
    ring
  have hh : ∑ i, localCost y i - ∑ i, localCost x i = localCost y t - localCost x t := by
    rw [← sum_sub_distrib,sum_eq_single t]
    · intro i _ hi
      simp only [localCost,he i hi,sub_self]
    · simp
  have hc : localCost y t - localCost x t ≤ 10240*γ*eval C.baseForm x := by
    have hu := (abs_le.mp (C.PU_energy h (fun j => y (t,j)))).2
    rw [ht,flip_sq] at hu
    unfold localCost
    rw [ht]
    linarith [(abs_le.mp (C.PU_energy h (fun j => x (t,j)))).1,
      mul_le_mul_of_nonneg_left (C.row_bound_sq x t) h.pos.le]
  have hw : (eval C.D₀ (C.means y) - eval C.D₀ (C.means x)) -
      (eval 1 (C.means y) - eval 1 (C.means x)) ≤
      576*γ*(eval C.D₀ (C.means y) + eval C.D₀ (C.means x)) := by
    have hu := Dyadic.row_change (dvd_of_eq C.sites.symm) C.qlo (by linarith [C.qhi]) t
      (WithLp.toLp 2 (C.means y)) (WithLp.toLp 2 (C.means x)) hμ
    rw [abs_of_neg (sub_neg.mpr C.qhi)] at hu
    rw [C.eval_D₀,C.eval_D₀,eval_one,eval_one]
    simp only [PiLp.norm_sq_eq_of_L2,Real.norm_eq_abs,sq_abs] at hu
    refine (abs_le.mp hu).2.trans (mul_le_mul_of_nonneg_right ?_
      (add_nonneg (Dyadic.W_nonneg _ C.qpos.le _) (Dyadic.W_nonneg _ C.qpos.le _)))
    linarith [h.q]
  have hl (z) : eval C.D₀ (C.means z) ≤ eval C.baseForm z := by
    rw [C.eval_baseForm]
    exact le_add_of_nonneg_left (sum_nonneg fun _ _ => eval_nonneg C.P₀_nonneg _)
  linarith [hs x,hs y,mul_le_mul_of_nonneg_left (add_le_add (hl y) (hl x)) h.pos.le]

lemma row_base (t : I) (v : ℕ) (x : Patch n → ℝ) :
    eval C.baseForm (partialRow t v x) ≤ (1+30000*γ)*eval C.baseForm x := by
  let X := eval C.baseForm x
  let Y := eval C.baseForm (partialRow t v x)
  have he : Y - X ≤ 10240*γ*X + 576*γ*(Y+X) := C.change_row h t v x
  have hp : 0 ≤ X := eval_nonneg C.baseForm_pos _
  apply le_of_mul_le_mul_left _ (show 0 < 1-576*γ by linarith [h.small])
  change (1-576*γ)*Y ≤ (1-576*γ)*((1+30000*γ)*X)
  linarith [mul_nonneg h.pos.le hp,mul_le_mul_of_nonneg_right h.small (mul_nonneg h.pos.le hp)]

end SCSUpdate.SharpModel.Config
