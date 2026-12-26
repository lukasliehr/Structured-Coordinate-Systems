module

public import Lean_Code.ShowcaseProofs.D.BandFourierScaling
public import Lean_Code.ShowcaseProofs.D.BandProfile
public import Lean_Code.ShowcaseProofs.D.BandPlancherel
public import Lean_Code.ShowcaseProofs.D.BandStrongType

@[expose] public section

/-! The signed band multiplier below exponent two, on integrable inputs. -/

noncomputable section
open MeasureTheory
open scoped ENNReal FourierTransform SchwartzMap

namespace ShowcaseProofs.D

def bandMultiplierKernel (P : ℝ) (n : ℤ) (J : Finset ℤ) (ε : ℤ → ℝ) (φ : ℝ → ℂ) : ℝ → ℂ :=
  signedBandKernel J ε (𝓕⁻ (bandModulation (2 * Real.pi * (n : ℝ) / P) φ))

/-- The symbol as a Schwartz function, so the convolution preserves the
Schwartz test space. -/
def bandMultiplierSchwartzSymbol (P : ℝ) (n : ℤ) (J : Finset ℤ) (ε : ℤ → ℝ)
    {φ : ℝ → ℂ} (hc : HasCompactSupport φ) (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) :
    𝓢(ℝ, ℂ) :=
  signedBandSchwartz J ε ((hasCompactSupport_bandModulation (2 * Real.pi * (n : ℝ) / P) hc).toSchwartzMap
    (hφ.mul ((contDiff_const.mul (Complex.ofRealCLM.contDiff)).cexp)))

theorem bandMultiplierSchwartzSymbol_coe (P : ℝ) (n : ℤ) (J : Finset ℤ) (ε : ℤ → ℝ)
    {φ : ℝ → ℂ} (hc : HasCompactSupport φ) (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) :
    (bandMultiplierSchwartzSymbol P n J ε hc hφ : ℝ → ℂ) = signedBandSymbol P n J ε φ :=
  signedBandSchwartz_eq_symbol P n J ε φ _ rfl

theorem bandMultiplierSchwartzSymbol_inverse (P : ℝ) (n : ℤ) (J : Finset ℤ) (ε : ℤ → ℝ)
    {φ : ℝ → ℂ} (hc : HasCompactSupport φ) (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) :
    ((𝓕⁻ (bandMultiplierSchwartzSymbol P n J ε hc hφ) : 𝓢(ℝ, ℂ)) : ℝ → ℂ) =
      bandMultiplierKernel P n J ε φ :=
  fourierInv_signedBandSchwartz J ε _

private theorem bandConvolve_const_mul (c : ℂ) (K f : ℝ → ℂ) (x : ℝ) :
    bandConvolve (fun y => c * K y) f x = c * bandConvolve K f x := by
  simp only [bandConvolve, mul_assoc, integral_const_mul]

theorem bandMultiplier_strong_moment {a b P t : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (ht₁ : 1 < t) (ht₂ : t < 2)
    {φ : ℝ → ℂ} (hc : HasCompactSupport φ) (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hv : ∀ u, ¬ (a ≤ |u| ∧ |u| ≤ b) → φ u = 0) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (n : ℤ) (J : Finset ℤ) (ε : ℤ → ℝ),
      (∀ j ∈ J, |ε j| ≤ 1) → ∀ {f : ℝ → ℂ}, Integrable f → Measurable f →
        (∫⁻ x, ENNReal.ofReal ((‖bandConvolve (bandMultiplierKernel P n J ε φ) f x‖ /
          (2 * (1 + |(n : ℝ)|) ^ (3 : ℕ))) ^ t))
          ≤ C * ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ t) := by
  have hsm (j : ℕ) : ContDiff ℝ j φ := hφ.of_le (by exact_mod_cast le_top)
  obtain ⟨D, hD₀, hD⟩ := exists_bandFourierInv_profile_bounds hc hsm
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hφ.continuous
  let B := ((⌊(Real.log b - Real.log a) / Real.log 2⌋₊ : ℝ) + 1) * M
  have hB₀ : 0 ≤ B := by dsimp [B]; positivity [(norm_nonneg (φ 0)).trans (hM 0)]
  let R := max 1 |2 * Real.pi / P|
  have hR : 1 ≤ R := le_max_left _ _
  let D' := 4 * D * R ^ (3 : ℕ)
  have hD' : 0 ≤ D' := by dsimp [D']; positivity [zero_le_one.trans hR]
  let C₂ := ENNReal.ofReal (B ^ 2)
  let C₁ : ℝ≥0∞ := 3 + 8 * C₂ + ENNReal.ofReal ((32 / 3) * D')
  let C := ENNReal.ofReal t * (C₁ * ENNReal.ofReal (1 / (t - 1)) +
    C₂ * ENNReal.ofReal (1 / (2 - t)))
  refine ⟨C, by dsimp [C, C₁, C₂]; finiteness, ?_⟩
  intro n J ε hε f hf hfmeas
  let A := (1 + |(n : ℝ)|) ^ (3 : ℕ)
  have hA : 1 ≤ A := one_le_pow₀ (by linarith [abs_nonneg (n : ℝ)])
  have hAp : 0 < A := zero_lt_one.trans_le hA
  let d := 2 * Real.pi * (n : ℝ) / P
  have hd : 1 + |d| ≤ R * (1 + |(n : ℝ)|) := by
    dsimp only [d]
    rw [show 2 * Real.pi * (n : ℝ) / P = (2 * Real.pi / P) * (n : ℝ) by ring, abs_mul, mul_add, mul_one]
    exact add_le_add hR (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
  have hscale : (1 + |d|) ^ (3 : ℕ) ≤ R ^ (3 : ℕ) * A := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hd _
  let m := bandMultiplierSchwartzSymbol P n J ε hc hφ
  let K := bandMultiplierKernel P n J ε φ
  let K₀ := fun x => ((A⁻¹ : ℝ) : ℂ) * K x
  let H := 𝓕⁻ (bandModulation d φ)
  have hK : ((𝓕⁻ m : 𝓢(ℝ, ℂ)) : ℝ → ℂ) = K :=
    bandMultiplierSchwartzSymbol_inverse P n J ε hc hφ
  have hK₀ : (((A⁻¹ : ℝ) : ℂ) • (𝓕⁻ m : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ)) =ᵐ[volume] K₀ :=
    Filter.Eventually.of_forall fun x => by rw [smul_apply, smul_eq_mul, hK]
  have hKint : Integrable K₀ :=
    ((((A⁻¹ : ℝ) : ℂ) • (𝓕⁻ m : 𝓢(ℝ, ℂ))) :
      𝓢(ℝ, ℂ)).integrable.congr hK₀
  obtain ⟨hH, _, hH'⟩ := hD d
  have hKdiff : Differentiable ℝ K := differentiable_signedBandKernel J ε hH
  have hK₀diff : Differentiable ℝ K₀ := (differentiable_const _).mul hKdiff
  have hD₀ (x : ℝ) (hx : x ≠ 0) : ‖deriv K₀ x‖ ≤ D' / |x| ^ 2 := by
    have h := norm_deriv_signedBandKernel_le J ε (H := H) hε (by positivity : 0 ≤ D * (1 + |d|) ^ (3 : ℕ))
      hH hH' hx
    change ‖deriv (fun y => ((A⁻¹ : ℝ) : ℂ) * K y) x‖ ≤ _
    rw [((hKdiff x).hasDerivAt.const_mul ((A⁻¹ : ℝ) : ℂ)).deriv, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hAp)]
    calc
      _ ≤ A⁻¹ * (4 * (D * (R ^ (3 : ℕ) * A)) / |x| ^ 2) :=
        mul_le_mul_of_nonneg_left (h.trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hscale hD₀) (by norm_num))
          (by positivity))) (by positivity)
      _ = _ := by dsimp [D']; field_simp [hAp.ne', abs_ne_zero.mpr hx]
  have hB₁ (x : ℝ) : ‖𝓕 K₀ x‖ ≤ B := by
    have he := Real.fourier_congr_ae hK₀ x
    rw [← he, ← SchwartzMap.fourier_coe, FourierTransform.fourier_smul,
      FourierTransform.fourier_fourierInv_eq, smul_apply, smul_eq_mul, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hAp)]
    have hm := norm_signedBandSymbol_le ha hab P n J ε φ x hε hM hv
    rw [show (m : ℝ → ℂ) = signedBandSymbol P n J ε φ from
      bandMultiplierSchwartzSymbol_coe P n J ε hc hφ]
    exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hA)).trans hm
  let Kb := ((((A⁻¹ : ℝ) : ℂ) • (𝓕⁻ m : 𝓢(ℝ, ℂ))) :
      𝓢(ℝ, ℂ)).toBoundedContinuousFunction
  have hM₁ (x : ℝ) : ‖K₀ x‖ ≤ ‖Kb‖ := by
    simpa only [Kb, SchwartzMap.toBoundedContinuousFunction_apply, smul_apply,
      smul_eq_mul, hK] using BoundedContinuousFunction.norm_coe_le_norm Kb x
  have hstrong := bandConvolve_strong_moment K₀ hK₀diff hM₁ hD' hD₀
    (fun g hg hg₂ => bandConvolve_sq_moment_le hKint hK₀diff.continuous hM₁ hB₁ hg hg₂)
    hf hfmeas ht₁ ht₂
  convert hstrong using 1
  apply lintegral_congr
  intro x
  congr 2
  change ‖bandConvolve K f x‖ / (2 * A) = ‖bandConvolve K₀ f x‖ / 2
  rw [bandConvolve_const_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hAp)]
  ring_nf

end ShowcaseProofs.D
