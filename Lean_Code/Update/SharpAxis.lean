module

public import Lean_Code.Update.SharpAxisError

@[expose] public section

/-! Uniform approximation by the outputs on individual axes. -/
noncomputable section
open Finset Filter
open scoped Topology
namespace SCSUpdate.SharpModel.Axis

theorem uniform : Uniform := by
  intro C ε hC he
  let B (t : ℝ) := (Real.exp t - 1) * C + t + (2*t*(1+C))*Real.exp t
  have hc : Continuous B := by unfold B; fun_prop
  have h₁ : ∀ᶠ d in 𝓝[>] (0:ℝ), B d < ε :=
    (hc.continuousWithinAt.tendsto).eventually (gt_mem_nhds (by simpa [B] using he))
  have h₂ : ∀ᶠ d in 𝓝[>] (0:ℝ), Real.exp d < 1+ε :=
    (Real.continuous_exp.continuousWithinAt.tendsto).eventually
      (gt_mem_nhds (by simpa using he))
  obtain ⟨d,hd,hb,hex⟩ := ((show ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d from self_mem_nhdsWithin).and (h₁.and h₂)).exists
  change 0 < d at hd
  refine ⟨d,hd,?_⟩
  intro k Q inst hk a ha hd' hconv
  have ha0 := energy_ge ha
  have ht := tail_pos a
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have ht' : tail a ≤ d := by nlinarith
  have hpow (j) (hj : j ≤ k) : energy a ^ j ≤ Real.exp d := by
    refine (pow_le_pow_right₀ ha0 hj).trans ?_
    have hl : energy a ≤ Real.exp (tail a) := by
      simpa only [split a,ha,one_pow] using (show tail a + a 0 ^ 2 ≤ Real.exp (tail a) by
        rw [ha,one_pow]; exact Real.add_one_le_exp _)
    refine (pow_le_pow_left₀ (energy_pos a) hl _).trans ?_
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr hd'.le
  constructor
  · rw [tensor_tail ha]
    linarith [hpow k le_rfl]
  intro x hx
  let w := rows a x
  have hX := total_pos x
  have hW : total w ≤ C * total x := by
    rw [total,total,mul_sum]
    exact sum_le_sum fun i _ => hconv _
  have hz : (∑ i, w i 0 ^ 2) ≤ tail a * total x := by
    rw [total,mul_sum]
    exact sum_le_sum fun i _ => zero_term a (x i) (hx i)
  have he₁ : (∑ i, energy (arm a w i - line w i)) ≤
      ((Real.exp d - 1)*C + d) * total x := by
    simp_rw [diagonal w _ ha]
    rw [sum_add_distrib, ← mul_sum, add_mul, mul_assoc]
    refine add_le_add (mul_le_mul (sub_le_sub (hpow _ (Nat.sub_le _ _)) le_rfl)
      hW (total_pos w) (sub_nonneg.mpr (Real.one_le_exp hd.le))) ?_
    exact hz.trans (mul_le_mul_of_nonneg_right ht' hX)
  have he₂ : (∑ i, pairing (w i) a) ^ 2 ≤ 2*d*(1+C) * total x := by
    apply (pairings w ha).trans
    calc
      _ ≤ (k:ℝ) * (2*(tail a * total x + tail a * (C * total x))) := by
        gcongr
      _ = 2*((k:ℝ)*tail a)*(1+C) * total x := by ring
      _ ≤ _ := by gcongr
  refine (aggregate w ha).trans ?_
  have h₃ := mul_le_mul he₂ (hpow (k-2) (Nat.sub_le _ _)) (pow_nonneg (energy_pos _) _)
    (by positivity)
  exact (add_le_add he₁ h₃).trans (le_trans (le_of_eq (by unfold B; ring) :
    _ ≤ B d * total x) (mul_le_mul_of_nonneg_right hb.le hX))

end SCSUpdate.SharpModel.Axis
