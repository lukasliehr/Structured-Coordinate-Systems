module

public import Lean_Code.ShowcaseProofs.D.CyclicOperator
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

/-! The zero-frequency sum estimate and the magnitude bounds on the
fractional-cycle symbol (Showcase-D, prop:D, D4 and D7). -/

noncomputable section

open Finset
open scoped ENNReal

namespace ShowcaseProofs.D

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {N : ℕ} [NeZero N]

theorem abs_sum_le_fractionalDifference {q θ : ℝ} (hpq : p.toReal.HolderConjugate q)
    (hθ : 0 < θ) (hθ' : θ < 1) (f : FiniteLp (ZMod N) ℝ p) :
    |∑ i, f i| ≤ (2 * (N : ℝ)) ^ θ * (N : ℝ) ^ (1 / q) *
      ‖fractionalDifference N hpq.pos θ f‖ := by
  let v := fractionalDifference N hpq.pos θ f
  let ρ := cycleDamping N
  have hv : |∑ i, v i| ≤ (N : ℝ) ^ (1 / q) * ‖v‖ := by
    calc
      _ ≤ ∑ i, |v i| := abs_sum_le_sum_abs _ _
      _ = ∑ i : ZMod N, (1 : ℝ) * |v i| := by simp
      _ ≤ (∑ _i : ZMod N, (1 : ℝ) ^ q) ^ (1 / q) *
          (∑ i, |v i| ^ p.toReal) ^ (1 / p.toReal) :=
        Real.inner_le_Lp_mul_Lq_of_nonneg _ hpq.symm (fun _ _ => zero_le_one) (fun _ _ => abs_nonneg _)
      _ = _ := by
        rw [lp.norm_eq_tsum_rpow hpq.pos, tsum_fintype]
        simp [Real.norm_eq_abs, ZMod.card]
  have hρ : 0 ≤ 1 - ρ := sub_nonneg.mpr (cycleDamping_lt_one N).le
  have hN : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hd : (1 / (2 * (N : ℝ))) ^ θ ≤ (1 - ρ) ^ θ :=
    Real.rpow_le_rpow (by positivity) (one_sub_cycleDamping_bounds N).1 hθ.le
  have hv' : (1 - ρ) ^ θ * |∑ i, f i| ≤ (N : ℝ) ^ (1 / q) * ‖v‖ := by
    change |∑ i, fractionalDifference N hpq.pos θ f i| ≤ _ at hv
    rw [sum_fractionalDifference N hpq.pos hθ hθ', abs_mul,
      abs_of_nonneg (Real.rpow_nonneg hρ _)] at hv
    exact hv
  have h := (mul_le_mul_of_nonneg_right hd (abs_nonneg _)).trans hv'
  rw [one_div, Real.inv_rpow (by positivity : (0 : ℝ) ≤ 2 * N), inv_mul_le_iff₀
    (Real.rpow_pos_of_pos (show 0 < (2 * (N : ℝ)) by positivity) _)] at h
  simpa only [mul_assoc] using h

/-- The two-sided estimate for the symbol holds on every integer lift of
the frequency. The upper bound uses the size of the chosen lift. -/
theorem norm_fractionalSymbol_bounds (N : ℕ) [NeZero N] {θ : ℝ} (hθ : 0 ≤ θ) (u : ℤ) :
    let d := (1 - (cycleDamping N : ℂ) * ZMod.stdAddChar (-(u : ZMod N))) ^ (θ : ℂ)
    (1 / (2 * (N : ℝ))) ^ θ ≤ ‖d‖ ∧
      ‖d‖ ≤ ((1 + 2 * Real.pi * |(u : ℝ)|) / (N : ℝ)) ^ θ := by
  let ρ := cycleDamping N
  let z := ZMod.stdAddChar (-(u : ZMod N))
  have hz : ‖z‖ = 1 := by
    change ‖ZMod.stdAddChar (-(u : ZMod N))‖ = 1
    rw [ZMod.stdAddChar_apply, Circle.norm_coe]
  have hρ : 0 ≤ ρ := (cycleDamping_pos N).le
  have hρ₁ : ρ ≤ 1 := (cycleDamping_lt_one N).le
  have hN : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hlow : 1 - ρ ≤ ‖1 - (ρ : ℂ) * z‖ := by
    have he := norm_sub_norm_le (1 : ℂ) ((ρ : ℂ) * z)
    simpa only [norm_one, norm_mul, hz, mul_one, Complex.norm_real, Real.norm_of_nonneg hρ] using he
  have hx : ‖1 - z‖ ≤ 2 * Real.pi * |(u : ℝ)| / (N : ℝ) := by
    let t : ℝ := -(2 * Real.pi * (u : ℝ) / (N : ℝ))
    have hrepr : z = Complex.exp (Complex.I * (t : ℂ)) := by
      change ZMod.stdAddChar (-(u : ZMod N)) = _
      rw [← Int.cast_neg, ZMod.stdAddChar_coe]
      push_cast [t]
      ring_nf
    have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := t)
    rw [← hrepr, norm_sub_rev, Real.norm_eq_abs, show |t| = 2 * Real.pi * |(u : ℝ)| / (N : ℝ) by
      simp only [t, abs_neg, abs_div, abs_mul, abs_of_nonneg hN.le,
        abs_of_nonneg Real.pi_pos.le, Nat.abs_ofNat]] at h
    exact h
  have hu : ‖1 - (ρ : ℂ) * z‖ ≤ (1 + 2 * Real.pi * |(u : ℝ)|) / (N : ℝ) := by
    calc
      _ = ‖(1 - (ρ : ℂ)) + (ρ : ℂ) * (1 - z)‖ := by congr 1; ring
      _ ≤ ‖1 - (ρ : ℂ)‖ + ‖(ρ : ℂ) * (1 - z)‖ := norm_add_le _ _
      _ = (1 - ρ) + ρ * ‖1 - z‖ := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, norm_mul, Complex.norm_real,
          Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hρ₁), Real.norm_of_nonneg hρ]
      _ ≤ 1 / (N : ℝ) + 2 * Real.pi * |(u : ℝ)| / (N : ℝ) :=
        add_le_add (one_sub_cycleDamping_bounds N).2
          ((mul_le_of_le_one_left (norm_nonneg _) hρ₁).trans hx)
      _ = _ := by ring
  dsimp only
  rw [Complex.norm_cpow_real]
  exact ⟨Real.rpow_le_rpow (by positivity) ((one_sub_cycleDamping_bounds N).1.trans hlow) hθ,
    Real.rpow_le_rpow (norm_nonneg _) hu hθ⟩

end ShowcaseProofs.D
