module

public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-! Three integrations by parts for the single-band kernel in ft:bands. -/

noncomputable section
open MeasureTheory
open scoped FourierTransform

namespace ShowcaseProofs.D

theorem norm_bandFourier_le (h : ℝ → ℂ) (s : ℝ) :
    ‖𝓕 h s‖ ≤ ∫ u, ‖h u‖ :=
  VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _

theorem integrable_iteratedDeriv_of_compact {h : ℝ → ℂ} (hs : HasCompactSupport h)
    (hh : ∀ j : ℕ, ContDiff ℝ j h) (j : ℕ) : Integrable (iteratedDeriv j h) := by
  have hcomp (i : ℕ) : HasCompactSupport (iteratedDeriv i h) := by
    induction i with
    | zero => simpa only [iteratedDeriv_zero] using hs
    | succ i hi => rw [iteratedDeriv_succ]; exact hi.deriv
  exact ((contDiff_nat_iff_iteratedDeriv.mp (hh j)).1 j le_rfl).integrable_of_hasCompactSupport (hcomp j)

/-- The compact frequency support makes the integration-by-parts identity
valid. The bound also covers the origin via the zeroth derivative. -/
theorem norm_bandFourierInv_le_of_integrals {h : ℝ → ℂ} (hs : HasCompactSupport h)
    (hh : ∀ j : ℕ, ContDiff ℝ j h) {A : ℝ} (hA : 0 ≤ A)
    (h₀ : (∫ u, ‖h u‖) ≤ A) (h₃ : (∫ u, ‖iteratedDeriv 3 h u‖) ≤ A) (s : ℝ) :
    ‖𝓕⁻ h s‖ ≤ 8 * A / (1 + |s|) ^ (3 : ℕ) := by
  rw [Real.fourierInv_eq_fourier_neg]
  have hs₀ : 0 < 1 + |s| := by positivity
  apply (le_div_iff₀ (pow_pos hs₀ _)).mpr
  have he := congrFun (Real.fourier_iteratedDeriv (N := 3) (n := 3)
    (hh 3) (fun j _ => integrable_iteratedDeriv_of_compact hs hh j) (by norm_num)) (-s)
  have hweighted : |s| ^ (3 : ℕ) * ‖𝓕 h (-s)‖ ≤ A := by
    have hsize : |s| ≤ ‖(2 * (Real.pi : ℂ) * Complex.I * ((-s : ℝ) : ℂ))‖ := by
      simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
        mul_one, abs_neg, abs_of_pos Real.pi_pos]
      nlinarith [abs_nonneg s, Real.pi_gt_three]
    have h := (norm_bandFourier_le (iteratedDeriv 3 h) (-s)).trans h₃
    rw [he, norm_smul, norm_pow] at h
    exact (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) hsize _) (norm_nonneg _)).trans h
  by_cases hsmall : |s| ≤ 1
  · calc
      _ ≤ A * (2 : ℝ) ^ 3 :=
        mul_le_mul ((norm_bandFourier_le h (-s)).trans h₀)
          (pow_le_pow_left₀ hs₀.le (by linarith) _) (by positivity) hA
      _ = _ := by ring
  · calc
      _ ≤ ‖𝓕 h (-s)‖ * (2 * |s|) ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs₀.le (by linarith) _) (norm_nonneg _)
      _ = 8 * (|s| ^ 3 * ‖𝓕 h (-s)‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hweighted (by norm_num)

/-- Differentiate the inverse transform using the first frequency moment. -/
theorem hasDerivAt_bandFourierInv {h : ℝ → ℂ} (hf : Integrable h)
    (hf' : Integrable (fun x : ℝ => x • h x)) (s : ℝ) :
    HasDerivAt (𝓕⁻ h) (𝓕⁻ (fun u : ℝ => (2 * (Real.pi : ℂ) * Complex.I * (u : ℂ)) * h u) s) s := by
  have hg := (Real.hasDerivAt_fourier hf hf' (-s)).scomp s (hasDerivAt_neg s)
  rw [show 𝓕 h ∘ Neg.neg = 𝓕⁻ h from funext (fun x => (Real.fourierInv_eq_fourier_neg h x).symm)] at hg
  have he : 𝓕⁻ (fun u : ℝ => (2 * (Real.pi : ℂ) * Complex.I * (u : ℂ)) * h u) s =
      (-1 : ℝ) • 𝓕 (fun u : ℝ => (-2 * (Real.pi : ℂ) * Complex.I * (u : ℂ)) • h u) (-s) := by
    let q : ℝ → ℂ := fun u => (-2 * (Real.pi : ℂ) * Complex.I * (u : ℂ)) • h u
    have hneg : 𝓕 (-q) (-s) = -(𝓕 q (-s)) := by
      simp only [Real.fourier_eq, Pi.neg_apply, smul_neg, integral_neg]
    change 𝓕⁻ (fun u : ℝ => (2 * (Real.pi : ℂ) * Complex.I * (u : ℂ)) * h u) s = (-1 : ℝ) • 𝓕 q (-s)
    rw [Real.fourierInv_eq_fourier_neg, neg_one_smul, ← hneg]
    have hq : (fun u : ℝ => (2 * (Real.pi : ℂ) * Complex.I * (u : ℂ)) * h u) = -q := by
      funext u
      simp [q, smul_eq_mul, neg_mul]
    rw [hq]
  exact he.symm ▸ hg

end ShowcaseProofs.D
