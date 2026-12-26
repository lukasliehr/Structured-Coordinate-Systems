module

public import Lean_Code.Update.HilbertAssemblyGraph

@[expose] public section

/-! Scheduling the visits by a pairing of two natural numbers gives finite
rounds. For a fixed target i the successive round parameters are exactly
i+1, i+2, ... . -/
noncomputable section
set_option autoImplicit false

open Filter
open scoped Topology
namespace SCSUpdate.Hilbert

def roundOf (n : ℕ) := (Nat.unpair n).1 + (Nat.unpair n).2 + 1

theorem round_pos (n : ℕ) : 0 < roundOf n := Nat.succ_pos _

theorem round_pair (i k : ℕ) : roundOf (Nat.pair i k) = i + k + 1 := by
  simp [roundOf]

theorem round_tendsto : Tendsto roundOf atTop atTop := by
  apply tendsto_atTop.2
  intro m
  filter_upwards [eventually_ge_atTop (Nat.pair m m)] with n hn
  by_contra h
  unfold roundOf at h
  have h₁ : (Nat.unpair n).1 < m := by omega
  have h₂ : (Nat.unpair n).2 < m := by omega
  have ht := (Nat.pair_lt_pair_left _ h₁).trans (Nat.pair_lt_pair_right _ h₂)
  rw [Nat.pair_unpair] at ht
  exact hn.not_gt ht

def scale (j m : ℕ) : ℝ := 1 / (j * Real.sqrt m)

def slack (j m : ℕ) : ℝ := 1 / ((j : ℝ) * m)

def cost (j n : ℕ) := factor (scale j (roundOf n)) (slack j (roundOf n))

def cap (j : ℕ) := factor (1 / (j : ℝ)) (1 / (j : ℝ))

theorem factor_one {δ : ℝ} (hd : 0 ≤ δ) (c : ℝ) : 1 ≤ factor c δ :=
  one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_sqrt.mpr (by nlinarith))

theorem cost_one (j n : ℕ) : 1 ≤ cost j n := factor_one (by unfold slack; positivity) _

theorem cap_one (j : ℕ) : 1 ≤ cap j := factor_one (by positivity) _

theorem cost_le_cap {j : ℕ} (hj : 0 < j) (n : ℕ) : cost j n ≤ cap j := by
  have hr : 1 ≤ (roundOf n : ℝ) := by exact_mod_cast round_pos n
  have hd : slack j (roundOf n) ≤ 1 / (j : ℝ) :=
    div_le_div_of_nonneg_left zero_le_one (by positivity) (le_mul_of_one_le_right (by positivity) hr)
  have hc : scale j (roundOf n) ≤ 1 / (j : ℝ) :=
    div_le_div_of_nonneg_left zero_le_one (by positivity)
      (le_mul_of_one_le_right (by positivity) (Real.one_le_sqrt.mpr hr))
  unfold cost cap factor
  have hs : 0 ≤ scale j (roundOf n) := by unfold scale; positivity
  gcongr

theorem factor_tendsto {a b : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 0)) :
    Tendsto (fun n => factor (a n) (b n)) atTop (𝓝 1) := by
  unfold factor
  simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero, Real.sqrt_one, mul_one]
    using (hb.const_add 1).mul (((ha.const_mul 4).pow 2).const_add 1).sqrt

theorem cost_tendsto {j : ℕ} (hj : 0 < j) : Tendsto (cost j) atTop (𝓝 1) := by
  have hj' : 0 < (j : ℝ) := by positivity
  have hr : Tendsto (fun n => (roundOf n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp round_tendsto
  exact factor_tendsto (((Real.tendsto_sqrt_atTop.comp hr).const_mul_atTop hj').const_div_atTop 1)
    ((hr.const_mul_atTop hj').const_div_atTop 1)

theorem parameters {ε : ℝ} (hε : 0 < ε) :
    ∃ (j : ℕ) (ρ : ℝ), 11 ≤ j ∧ 0 < ρ ∧ ρ < 1 ∧ cap j * (1 + ρ) / (1 - ρ) < 1 + ε := by
  let u (j : ℕ) := 1 / (j : ℝ)
  have hu : Tendsto u atTop (𝓝 0) := tendsto_natCast_atTop_atTop.const_div_atTop _
  have ht : Tendsto cap atTop (𝓝 1) := factor_tendsto hu hu
  have h : Tendsto (fun j => cap j * (1 + u j) / (1 - u j)) atTop (𝓝 1) := by
    have hh := (ht.mul (hu.const_add 1)).div (hu.const_sub 1) (by norm_num)
    rw [add_zero, sub_zero, mul_one, div_one] at hh
    exact hh
  obtain ⟨j,hj,hρ,hk⟩ := ((eventually_ge_atTop 11).and
    ((hu.eventually (gt_mem_nhds zero_lt_one)).and
      (h.eventually (gt_mem_nhds (lt_add_of_pos_right 1 hε))))).exists
  have hj' : 0 < j := by omega
  exact ⟨j, u j, hj, by unfold u; positivity, hρ, hk⟩

theorem scale_sq {j m : ℕ} (hj : 0 < j) (hm : 0 < m) :
    (scale j m / 2)^2 = (1 / (4 * (j : ℝ)^2)) * (m : ℝ)⁻¹ := by
  unfold scale
  rw [div_pow, div_pow, mul_pow, Real.sq_sqrt (by positivity)]
  field_simp
  ring

end SCSUpdate.Hilbert
