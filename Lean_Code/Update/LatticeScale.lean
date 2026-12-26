module

public import Lean_Code.Update.LatticeScaleBounds

@[expose] public section

/-! Simultaneous scale choice for all admissible exponents of the single
bank. After choosing the coarse width, the other scales have polynomial
growth in a common free parameter k. -/
noncomputable section
set_option autoImplicit false

open Filter ShowcaseProofs.D
open scoped ENNReal Topology
namespace SCSUpdate.Lattice

namespace Scale

theorem small_power {x ε : ℝ} (C : ℝ) (hx : x < 0) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, C * (k:ℝ)^x ≤ ε := by
  have ht := ((tendsto_rpow_neg_atTop (neg_pos.mpr hx)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul C
  simp only [neg_neg, Function.comp_def, mul_zero] at ht
  exact ht.eventually (ge_mem_nhds hε)

theorem power_le {x ε : ℝ} (hx : x < 0) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, (k:ℝ)^x ≤ ε := by
  simpa only [one_mul] using small_power 1 hx hε

theorem width_small {s ε : ℝ} (hs : 1 < s) (hε : 0 < ε) :
    ∀ᶠ a : ℕ in atTop, (Sites.width a : ℝ)^(s⁻¹-1) ≤ ε := by
  have hv := sub_neg.mpr (inv_lt_one_of_one_lt₀ hs)
  filter_upwards [power_le hv hε, eventually_gt_atTop 0] with a ha hp
  have h : (a : ℝ) ≤ Sites.width a := by
    exact_mod_cast (show a ≤ Sites.width a by unfold Sites.width; omega)
  exact (Real.rpow_le_rpow_of_nonpos (by positivity) h hv.le).trans ha

theorem Regime.eventually {s ε : ℝ} {F : Scale} {A B a : ℕ} (R : F.Regime s A B)
    (hε : 0 < ε) (ha : 0 < a) (hw : (Sites.width a : ℝ)^(s⁻¹-1) ≤ ε) :
    ∀ᶠ k : ℕ in atTop, F.Bounds s ε k (k^A) a (k^B) := by
  have hs := sub_neg.mpr (inv_lt_one_of_one_lt₀ R.hs)
  have hA : 1 < A := lt_of_le_of_lt R.B0 R.order
  have hA' : (1:ℝ) < A := by exact_mod_cast hA
  have hB : 0 < (B:ℝ) := by exact_mod_cast R.B0
  have hd : (A:ℝ)*(s⁻¹-1) < 0 := mul_neg_of_pos_of_neg (zero_lt_one.trans hA') hs
  filter_upwards [eventually_ge_atTop 2, small_power (2 * base a) R.compare one_pos,
    power_le R.penalty hε, power_le R.ratio hε, small_power (base a) R.test hε,
    small_power 2 R.kernel hε, small_power (2 * base a) R.flat hε,
    small_power (2 * (Sites.width a : ℝ)^2) (neg_neg_of_pos hB) hε,
    power_le (sub_neg.mpr hA') hε, power_le hd hε]
    with k hk hc hp hr ht hkern hf hco hm hdec
  have hk₀ : 0 < k := by omega
  have hk₁ : 1 ≤ (k:ℝ) := by exact_mod_cast hk₀
  have hT (p : ℝ) (h : F.W.covers p) := (E_one h ha hk₁ A).trans (E_le_T h ha hk₁ hc)
  have hrad : k^B ≤ Sites.radius (k^A) a := by
    have hu := Nat.pow_le_pow_right hk₀ R.order.le
    have hw' : 0 < Sites.width a := by unfold Sites.width; omega
    unfold Sites.radius
    exact hu.trans ((show k^A ≤ 3 * k^A by omega).trans
      (Nat.le_mul_of_pos_right _ hw'))
  refine ⟨hk, pow_pos hk₀ A, ha, pow_pos hk₀ B, hrad,
    fun _ h => E_one h ha hk₁ A, fun _ h => E_le_T h ha hk₁ hc,
    fun p h => (estimate_penalty h ha hk₁ (hT p h) A).trans hp,
    fun _ h => (estimate_ratio h ha hk₁ A).trans hr,
    fun p h => (estimate_test h ha hk₁ (hT p h) A).trans ht,
    (estimate_kernel R.hs hk₁ B).trans hkern, fun _ h => (estimate_flat h ha hk₁ A B).trans hf,
    ?_, hw, (estimate_mass ha hk₁ A).trans hm, (estimate_decay R.hs ha hk₁ A).trans hdec⟩
  rw [Nat.cast_pow, div_eq_mul_inv]
  rwa [Real.rpow_neg (by positivity), Real.rpow_natCast] at hco

theorem Regime.available {s : ℝ} {F : Scale} {A B : ℕ} (R : F.Regime s A B) :
    F.Available s := by
  intro ε hε M
  obtain ⟨a,hM,ha,hw⟩ := ((eventually_ge_atTop M).and
    ((eventually_gt_atTop 0).and (width_small R.hs hε))).exists
  refine ⟨a,hM,ha,?_⟩
  intro L
  obtain ⟨k,hk,hb⟩ := ((eventually_ge_atTop L).and (R.eventually hε ha hw)).exists
  exact ⟨k,k^A,k^B,hk,hk.trans (Nat.le_self_pow (R.B0.trans R.order).ne' _),
    hk.trans (Nat.le_self_pow R.B0.ne' _),hb⟩

end Scale

theorem scaleChoice : ScaleChoice := by
  intro s p₀ hs hsp _
  obtain ⟨δ,F,A,B,hδ,hW,R⟩ := Scale.regime hs (hs.trans hsp)
  exact ⟨δ,F,hδ,hW,R.available⟩

end SCSUpdate.Lattice
