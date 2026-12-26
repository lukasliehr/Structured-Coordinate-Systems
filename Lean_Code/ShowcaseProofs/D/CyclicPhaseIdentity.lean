module

public import Lean_Code.ShowcaseProofs.D.CyclicPhaseBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

@[expose] public section

/-! Identify the smooth phase with the cyclic symbol and its inverse. -/

noncomputable section
open scoped ComplexConjugate

namespace ShowcaseProofs.D

theorem cyclicPhase_eq_cpow (N : ℕ) [NeZero N] (θ v : ℝ) :
    cyclicPhase N θ v = (((‖cyclicSymbol N v‖ : ℝ) : ℂ) / cyclicSymbol N v) ^ (θ : ℂ) := by
  let ζ := cyclicSymbol N v
  have hζ : ζ ≠ 0 := cyclicSymbol_ne_zero N v
  have hnorm : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ
  have ha : ζ.arg ≠ Real.pi := fun h =>
    (cyclicSymbol_re_pos N v).not_gt ((Complex.arg_eq_pi_iff.mp h).1)
  have hlog : (Real.log ‖ζ‖ : ℂ) - Complex.log ζ =
      -(((Complex.log ζ).im : ℂ) * Complex.I) := by
    have he := Complex.re_add_im (Complex.log ζ)
    rw [Complex.log_re] at he
    linear_combination he
  change Complex.exp ((-θ : ℝ) * Complex.I * (Complex.log ζ).im) =
    (((‖ζ‖ : ℝ) : ℂ) / ζ) ^ (θ : ℂ)
  rw [div_eq_mul_inv, Complex.cpow_def_of_ne_zero (mul_ne_zero
      (Complex.ofReal_ne_zero.mpr hnorm.ne') (inv_ne_zero hζ)),
    Complex.log_ofReal_mul hnorm (inv_ne_zero hζ), Complex.log_inv ζ ha, ← sub_eq_add_neg, hlog]
  congr 1
  push_cast
  ring

theorem norm_cyclicPhase (N : ℕ) (θ v : ℝ) : ‖cyclicPhase N θ v‖ = 1 := by
  unfold cyclicPhase
  rw [show ((-θ : ℝ) : ℂ) * Complex.I * ((cyclicSymbolLog N v).im : ℂ) =
      ((-θ * (cyclicSymbolLog N v).im : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

theorem conj_cyclicPhase (N : ℕ) (θ v : ℝ) :
    conj (cyclicPhase N θ v) = cyclicPhase N (-θ) v := by
  simp only [cyclicPhase, ← Complex.exp_conj, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I,
    neg_neg, mul_neg, neg_mul, Complex.ofReal_neg]

theorem weighted_iteratedDeriv_conj_cyclicPhase_le (n : ℕ) (θ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) [NeZero N], 2 ≤ N → ∀ v : ℝ, |v| ≤ 3 / 4 →
      |v| ^ n * ‖iteratedDeriv n (fun u => conj (cyclicPhase N θ u)) v‖ ≤ C := by
  simpa only [conj_cyclicPhase] using weighted_iteratedDeriv_cyclicPhase_le n (-θ)

end ShowcaseProofs.D
