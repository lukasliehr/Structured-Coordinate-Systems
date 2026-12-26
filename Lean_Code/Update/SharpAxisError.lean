module

public import Lean_Code.Update.SharpAxes

@[expose] public section

/-! The omitted part of the tensor has dimension-independent small energy.
Only its diagonal cost and the scalar pairings with the common factor enter. -/
noncomputable section
open Finset
namespace SCSUpdate.SharpModel.Axis
variable {G : Type} [Fintype G] [DecidableEq G] [Zero G] {k : ℕ}
    {a : G → ℝ} (w : Fin k → G → ℝ)

lemma aggregate (ha : a 0 = 1) :
    energy ((fun z => ∑ i, arm a w i z) - axes w) ≤
      (∑ i, energy (arm a w i - line w i)) +
      (∑ i, pairing (w i) a)^2 * energy a ^ (k-2) := by
  let f (i) := arm a w i - line w i
  let b (i) := pairing (w i) a
  let q := energy a ^ (k-2)
  have he (i j) : (∑ z, f i z * f j z) ≤
      (if i = j then energy (f i) else 0) + b i * (b j * q) := by
    by_cases h : i = j
    · subst j
      rw [ite_eq_left rfl]
      have hp := energy_pos a
      have hh : 0 ≤ b i := sum_nonneg fun _ _ => by positivity
      exact (le_of_eq (by simp [energy,sq] : (∑ z, f i z * f i z) = energy (f i))).trans
        (le_add_of_nonneg_right (by unfold q; positivity))
    rw [ite_eq_right h,zero_add]
    refine le_trans (b := pairing (arm a w i) (arm a w j)) ?_ (cross w i j a h).le
    apply sum_le_sum
    intro z _
    unfold f
    simp only [Pi.sub_apply]
    rcases off_ite w i ha z with hx|hx <;> rcases off_ite w j ha z with hy|hy <;>
      rw [hx,hy] <;> simp only [sub_self,sub_zero,mul_zero,zero_mul]
    · rw [← abs_mul]; exact le_abs_self _
    all_goals positivity
  have hh : energy ((fun z => ∑ i, arm a w i z) - axes w) =
      ∑ i, ∑ j, ∑ z, f i z * f j z := by
    simp only [energy, Pi.sub_apply, axes, ← sum_sub_distrib, sq, sum_mul_sum, f]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [hh]
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => he i j).trans_eq ?_
  simp only [sum_add_distrib, sum_ite_eq, mem_univ, ite_true, ← mul_sum, ← sum_mul]
  change (∑ i, energy (f i)) + _ = (∑ i, energy (f i)) + (∑ i, b i)^2 * q
  ring

lemma pairings (ha : a 0 = 1) :
    (∑ i, pairing (w i) a)^2 ≤
      (k:ℝ) * (2*((∑ i, w i 0 ^ 2) + tail a * total w)) := by
  have hh := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin k => (1:ℝ)) (fun i => pairing (w i) a)
  simp only [one_mul,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have he := sum_le_sum (s := univ) (fun i _ => pairing_sq (w i) ha)
  simp only [← mul_sum, sum_add_distrib] at he
  exact he

section Conv
variable {H : Type} [Fintype H] [DecidableEq H] [AddCommGroup H]

lemma zero_term (a b : H → ℝ) (hb : b 0 = 0) :
    (conv a b 0)^2 ≤ tail a * energy b := by
  have he : tail (fun i => a (-i)) = tail a := by
    apply sum_equiv (Equiv.neg _)
    · simp
    · exact fun _ _ => rfl
  have hh := sum_mul_sq_le_sq_mul_sq (univ.erase 0) b (fun t => a (-t))
  rw [conv, ← sum_erase_add _ _ (mem_univ 0)]
  simp only [zero_sub,hb,zero_mul,add_zero]
  rw [← he,mul_comm, split b,hb,zero_pow (by decide : 2 ≠ 0),add_zero]
  exact hh

lemma profile (a b : H → ℝ) (c : Fin k → ℝ) (x : Fin k → H → ℝ)
    (hb : b 0 = 1) (hx : ∀ i t, x i t = if t = 0 then 0 else c i * b t) (z : Fin k → H) :
    synth a x z + (∑ i, c i)*tensor a z =
      ∑ i, c i * (conv a b (z i) * ∏ j ∈ univ.erase i, a (z j)) := by
  rw [synth,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have he : rows a x i (z i) + c i * a (z i) = c i * conv a b (z i) := by
    rw [rows,conv,conv,← sum_erase_add _ _ (mem_univ 0),
      ← sum_erase_add _ (fun t => b t * a (z i - t)) (mem_univ 0),hx,ite_eq_left rfl,hb,sub_zero]
    rw [zero_mul,add_zero,one_mul,mul_add,mul_sum]
    congr 1
    exact sum_congr rfl fun t ht => by rw [hx,ite_eq_right (ne_of_mem_erase ht),mul_assoc]
  rw [arm, tensor, ← mul_prod_erase _ _ (mem_univ i),← mul_assoc,← add_mul,he,mul_assoc]

end Conv
end SCSUpdate.SharpModel.Axis
