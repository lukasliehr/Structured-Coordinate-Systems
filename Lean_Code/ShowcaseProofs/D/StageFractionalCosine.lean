module

public import Lean_Code.ShowcaseProofs.D.GraphFractionalCoordinates
public import Lean_Code.ShowcaseProofs.D.CosineGrid
public import Lean_Code.ShowcaseProofs.D.CyclicFrequency
public import Lean_Code.ShowcaseProofs.D.OnePosition

@[expose] public section

/-! Fractional difference estimates for the low-frequency reproducing vector. -/

noncomputable section
open Finset
open scoped ENNReal

namespace ShowcaseProofs.D

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {N : ℕ} [NeZero N]

def stageCosineVector (s : ℕ) (a α : ℝ) : FiniteLp (ZMod N) ℝ p :=
  ⟨fun i => -α * Real.cos (Real.pi * ((i.val : ℝ) + a) / N) ^ (2*s), Memℓp.all _⟩

def stageCosineAmplitude (N s j : ℕ) (a α : ℝ) : ℂ :=
  ((-α : ℝ) : ℂ) * ((2*s).choose j : ℂ) * gridPhase N ((s : ℤ) - j) a / (4 : ℂ)^s

theorem stageCosineVector_expansion (hp : 0 < p.toReal) (s : ℕ) (a α : ℝ) :
    finiteLpOfReal hp (stageCosineVector (N := N) s a α) =
      ∑ j ∈ range (2*s+1), stageCosineAmplitude N s j a α •
        oneCycleCharacter (((s : ℤ) - j : ℤ) : ZMod N) := by
  apply lp.ext
  funext i
  change (↑(-α * Real.cos (Real.pi * ((i.val : ℝ) + a) / N) ^ (2*s)) : ℂ) = _
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, shiftedGrid_cosinePower_expansion,
    lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, oneCycleCharacter_apply]
  rw [mul_div_assoc', mul_sum, sum_div]
  apply sum_congr rfl
  intro j _
  unfold stageCosineAmplitude
  ring

theorem norm_gridPhase (N : ℕ) (u : ℤ) (a : ℝ) : ‖gridPhase N u a‖ = 1 := by
  rw [gridPhase, Complex.norm_exp]
  simp [Complex.div_ofReal_re, Complex.mul_re, Complex.mul_im]

theorem sum_norm_stageCosineAmplitude (N s : ℕ) (a α : ℝ) :
    ∑ j ∈ range (2*s+1), ‖stageCosineAmplitude N s j a α‖ = |α| := by
  simp only [stageCosineAmplitude, norm_div, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_neg, Complex.norm_natCast, norm_gridPhase, mul_one, Complex.norm_ofNat]
  rw [← sum_div, ← mul_sum]
  have hc : (∑ j ∈ range (2*s+1), ((2*s).choose j : ℝ)) = (2:ℝ)^(2*s) := by
    exact_mod_cast Nat.sum_range_choose (2*s)
  rw [hc, pow_mul, show (2 : ℝ)^2 = 4 by norm_num, mul_div_cancel_right₀ _ (by positivity)]

theorem norm_fractionalDifference_mode_le (hp : 0 < p.toReal) {θ : ℝ}
    (hθ : 0 < θ) (hθ' : θ < 1) {s : ℕ} (u : ℤ) (hu : |(u : ℝ)| ≤ s) :
    ‖fractionalDifferenceComplex N hp θ (oneCycleCharacter (u : ZMod N))‖ ≤
      (1 + 2 * Real.pi * s)^θ * (N : ℝ)^(1/p.toReal - θ) := by
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have he : ‖oneCycleCharacter (p := p) (u : ZMod N)‖ = (N : ℝ) ^ (1/p.toReal) := by
    rw [lp.norm_eq_tsum_rpow hp, tsum_fintype]
    simp [oneCycleCharacter_apply, ZMod.stdAddChar_apply, Circle.norm_coe, ZMod.card]
  have hmode : fractionalDifferenceComplex N hp θ (oneCycleCharacter (u : ZMod N)) =
      (1 - (cycleDamping N : ℂ) * ZMod.stdAddChar (-(u : ZMod N))) ^ (θ : ℂ) •
        oneCycleCharacter (u : ZMod N) := fractionalDifferenceComplex_character N hp hθ hθ' _
  rw [hmode, norm_smul, he]
  have hz := (norm_fractionalSymbol_bounds N hθ.le u).2
  have hle : ((1+2*Real.pi*|(u:ℝ)|)/(N:ℝ))^θ ≤ ((1+2*Real.pi*s)/(N:ℝ))^θ :=
    Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right
      (add_le_add_right (mul_le_mul_of_nonneg_left hu (by positivity)) _) hN.le) hθ.le
  refine (mul_le_mul_of_nonneg_right (hz.trans hle) (by positivity)).trans_eq ?_
  rw [Real.div_rpow (by positivity) hN.le, Real.rpow_sub hN]
  ring

theorem norm_fractionalDifference_stageCosineVector (hp : 0 < p.toReal) {θ : ℝ}
    (hθ : 0 < θ) (hθ' : θ < 1) (s : ℕ) (a α : ℝ) :
    ‖fractionalDifference N hp θ (stageCosineVector s a α)‖ ≤
      |α| * ((1 + 2 * Real.pi * s)^θ * (N : ℝ)^(1/p.toReal - θ)) := by
  rw [← norm_finiteLpOfReal hp, ← fractionalDifferenceComplex_ofReal hp hθ hθ',
    stageCosineVector_expansion, map_sum]
  refine (norm_sum_le _ _).trans ?_
  rw [← sum_norm_stageCosineAmplitude N s a α, sum_mul]
  apply sum_le_sum
  intro j hj
  rw [map_smul, norm_smul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply norm_fractionalDifference_mode_le hp hθ hθ'
  rw [abs_le]
  have hj' := mem_range.mp hj
  push_cast
  constructor
  · exact_mod_cast (by omega : - (s : ℤ) ≤ s - (j : ℤ))
  · exact_mod_cast (by omega : (s : ℤ) - j ≤ s)

end ShowcaseProofs.D
