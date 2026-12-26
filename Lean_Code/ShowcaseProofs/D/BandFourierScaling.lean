module

public import Lean_Code.ShowcaseProofs.D.BandKernelScaling
public import Lean_Code.ShowcaseProofs.D.BandSymbolNorm
public import Lean_Code.ShowcaseProofs.D.BandModulation
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

@[expose] public section

/-! The finite signed kernel is the inverse transform of the band symbol. -/

noncomputable section
open MeasureTheory Finset
open scoped FourierTransform SchwartzMap

namespace ShowcaseProofs.D

theorem fourierInv_comp_inv_mul (h : ℝ → ℂ) {d : ℝ} (hd : 0 < d) (x : ℝ) :
    𝓕⁻ (fun u : ℝ => h (d⁻¹ * u)) x = (d : ℂ) * 𝓕⁻ h (d * x) := by
  rw [Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq_fourier_neg]
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  let f : ℝ → ℂ := fun u => Complex.exp ((↑(-2 * Real.pi * u * (-(d * x))) : ℂ) * Complex.I) • h u
  have he : (fun u => Complex.exp ((↑(-2 * Real.pi * u * -x) : ℂ) * Complex.I) • h (d⁻¹ * u)) =
      fun u => f (d⁻¹ * u) := by
    funext u
    dsimp only [f]
    rw [show -2 * Real.pi * u * -x = -2 * Real.pi * (d⁻¹ * u) * -(d * x) by
      field_simp [hd.ne']]
  rw [he, Measure.integral_comp_inv_mul_left, abs_of_pos hd, Complex.real_smul]

def bandDilation (d : ℝ) (hd : 0 < d) : ℝ ≃L[ℝ] ℝ where
  toLinearEquiv := LinearEquiv.smulOfNeZero ℝ ℝ d⁻¹ (inv_ne_zero hd.ne')
  continuous_toFun := continuous_const.mul continuous_id
  continuous_invFun := continuous_const.mul continuous_id

def bandAtom (d : ℝ) (hd : 0 < d) (h : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (bandDilation d hd) h

@[simp] private theorem bandAtom_apply (d : ℝ) (hd : 0 < d) (h : 𝓢(ℝ, ℂ)) (u : ℝ) :
    bandAtom d hd h u = h (d⁻¹ * u) := by
  rfl

/-- Package the finite sum as a Schwartz symbol before applying Plancherel. -/
def signedBandSchwartz (J : Finset ℤ) (ε : ℤ → ℝ) (h : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  ∑ j ∈ J, (ε j : ℂ) • bandAtom ((2 : ℝ) ^ j) (by positivity) h

theorem signedBandSchwartz_apply (J : Finset ℤ) (ε : ℤ → ℝ) (h : 𝓢(ℝ, ℂ)) (x : ℝ) :
    signedBandSchwartz J ε h x = ∑ j ∈ J, (ε j : ℂ) * h ((2 : ℝ) ^ (-j) * x) := by
  simp [signedBandSchwartz, zpow_neg]

theorem signedBandSchwartz_eq_symbol (P : ℝ) (n : ℤ) (J : Finset ℤ) (ε : ℤ → ℝ)
    (φ : ℝ → ℂ) (h : 𝓢(ℝ, ℂ))
    (hh : (h : ℝ → ℂ) = bandModulation (2 * Real.pi * (n : ℝ) / P) φ) :
    (signedBandSchwartz J ε h : ℝ → ℂ) = signedBandSymbol P n J ε φ := by
  funext x
  rw [signedBandSchwartz_apply]
  unfold signedBandSymbol
  apply sum_congr rfl
  intro j _
  simp only [hh, bandModulation]
  rw [mul_assoc (↑(ε j) : ℂ) (φ _)]
  have he : 2 * Real.pi * (n : ℝ) / P * ((2 : ℝ) ^ (-j) * x) =
      2 * Real.pi * (n : ℝ) * ((2 : ℝ) ^ (-j) * x) / P := by ring
  rw [show (↑(2 * Real.pi * (n : ℝ) / P) : ℂ) * Complex.I * ↑((2 : ℝ) ^ (-j) * x) =
      (↑(2 * Real.pi * (n : ℝ) * ((2 : ℝ) ^ (-j) * x) / P) : ℂ) * Complex.I by
    calc
      _ = ((↑(2 * Real.pi * (n : ℝ) / P) : ℂ) * ↑((2 : ℝ) ^ (-j) * x)) * Complex.I := by ring
      _ = _ := by rw [← Complex.ofReal_mul, he]]

theorem fourierInv_signedBandSchwartz (J : Finset ℤ) (ε : ℤ → ℝ) (h : 𝓢(ℝ, ℂ)) :
    ((𝓕⁻ (signedBandSchwartz J ε h) : 𝓢(ℝ, ℂ)) : ℝ → ℂ) =
      signedBandKernel J ε (𝓕⁻ (h : ℝ → ℂ)) := by
  funext x
  simp only [signedBandSchwartz, signedBandKernel, FourierTransform.fourierInv_sum,
    FourierTransform.fourierInv_smul, _root_.sum_apply, smul_apply, smul_eq_mul]
  apply sum_congr rfl
  intro j _
  have he : (bandAtom ((2 : ℝ) ^ j) (by positivity) h : ℝ → ℂ) =
      fun u : ℝ => h (((2 : ℝ) ^ j)⁻¹ * u) := rfl
  rw [SchwartzMap.fourierInv_coe, he, fourierInv_comp_inv_mul _ (by positivity), mul_assoc]

end ShowcaseProofs.D
