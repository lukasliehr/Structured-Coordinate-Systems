module

public import Lean_Code.Update.SharpWrapDefs
public import Lean_Code.Update.SharpModelForms
public import Lean_Code.Update.SharpAxis

@[expose] public section

/-! Exact single-axis identities and error bounds in squared norms. -/
noncomputable section
namespace SCSUpdate.SharpModel.Axis
open SCSUpdate.Lattice
open SCSUpdate.SharpModel.Dyadic
open SCSUpdate.SharpModel.Scalar (Arr)
open SCSUpdate.SharpModel.Cycle (insertAt punctured)
open Finset
open scoped MatrixOrder Kronecker

variable {Q n k r : ℕ} [NeZero Q]

section General
variable {G : Type} [Fintype G] [DecidableEq G] [Zero G]

theorem axes_energy (w : Fin k → G → ℝ) : energy (axes w) = ∑ i, tail (w i) := by
  have he (z : Fin k → G) : axes w z ^ 2 = ∑ i, line w i z ^ 2 := by
    by_cases h : ∃ i, line w i z ≠ 0
    · obtain ⟨i,hi⟩ := h
      have hh : ∀ j, j ≠ i → line w j z = 0 := by
        intro j hj
        have h0 : ∀ j, j ≠ i → z j = 0 := by
          by_contra hn
          rw [line,ite_eq_right (fun h => hn h.1)] at hi
          exact hi rfl
        exact ite_eq_right fun h => h.2 (h0 _ hj)
      rw [axes, sum_eq_single_of_mem i (mem_univ _) (fun j _ hj => hh j hj),
        sum_eq_single_of_mem i (mem_univ _) (fun j _ hj => by rw [hh j hj];simp)]
    push Not at h
    simp [axes,h]
  simp only [energy,he]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => line_energy w i

omit [Fintype G] in
theorem axes_sub (w v : Fin k → G → ℝ) :
    axes w - axes v = axes (w-v) := by
  ext z
  rw [Pi.sub_apply,axes,axes,axes,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by unfold line; split <;> simp

omit [Fintype G] in
theorem axes_zero (w : Fin k → G → ℝ) : axes w 0 = 0 := by simp [axes,line]

theorem energy_sum_le {ι : Type} [Fintype ι] {O : Type} [Fintype O] (f : ι → O → ℝ) :
    energy (fun z => ∑ i, f i z) ≤ (Fintype.card ι:ℝ) * ∑ i, energy (f i) := by
  unfold energy
  rw [sum_comm (f := fun i z => f i z ^ 2),mul_sum]
  exact sum_le_sum fun z _ => by
    simpa only [one_mul,one_pow,nsmul_eq_mul,card_univ,mul_one,sum_const] using
      sum_mul_sq_le_sq_mul_sq univ (fun _ : ι => (1:ℝ)) (fun i => f i z)

end General

def inserted (Q : ℕ) (x : Pair k n → ℝ) (i : Fin k) : Arr Q :=
  insertAt (punctured Q n) (WithLp.toLp 2 fun t => x (i,t))

omit [NeZero Q] in
theorem inserted_zero (hQ : 2*n < Q) (x : Pair k n → ℝ) (i : Fin k) :
    inserted Q x i 0 = 0 := Cycle.insert_other
      (fun h => h.elim fun l hl => Cycle.punctured_ne_zero hQ l hl) _

theorem inserted_total (hQ : 2*n < Q) (x : Pair k n → ℝ) :
    total (inserted Q x) = ∑ i, x i ^ 2 := by
  rw [total,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [energy, ← Cycle.count_sq, inserted, Cycle.insert_norm (Cycle.punctured_inj hQ),
    PiLp.norm_sq_eq_of_L2]
  simp [Real.norm_eq_abs]

omit [NeZero Q] in
theorem arm_shift (v : Arr Q) (i : Pair k n) (z : Fin k → ZMod Q) :
    tensor v (z-point Q i) = v (z i.1-punctured Q n i.2) * ∏ j ∈ univ.erase i.1, v (z j) := by
  rw [tensor,← mul_prod_erase _ _ (mem_univ i.1)]
  simp only [Pi.sub_apply,point,Pi.single_eq_same]
  congr 1
  exact prod_congr rfl fun j hj => by rw [Pi.single_eq_of_ne (ne_of_mem_erase hj),sub_zero]

theorem synth_insert (v : Arr Q) (x : Pair k n → ℝ) (z : Fin k → ZMod Q) :
    synth v (inserted Q x) z = ∑ i, x i * tensor v (z-point Q i) := by
  rw [synth,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  simp only [arm, rows, conv, inserted,arm_shift]
  rw [Cycle.insert_dot, sum_mul]
  exact sum_congr rfl fun j _ => by simp [mul_assoc]
