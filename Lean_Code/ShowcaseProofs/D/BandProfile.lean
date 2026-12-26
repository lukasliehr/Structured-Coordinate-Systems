module

public import Lean_Code.ShowcaseProofs.D.BandModulation

@[expose] public section

/-! Decay of the profile and its derivative with the same cubic factor. -/

noncomputable section
open MeasureTheory
open scoped FourierTransform

namespace ShowcaseProofs.D

theorem exists_bandFourierInv_profile_bounds {φ : ℝ → ℂ} (hc : HasCompactSupport φ)
    (hφ : ∀ j : ℕ, ContDiff ℝ j φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d : ℝ,
      let H := 𝓕⁻ (bandModulation d φ)
      Differentiable ℝ H ∧
        (∀ s : ℝ, ‖H s‖ ≤ C * (1 + |d|) ^ (3 : ℕ) / (1 + |s|) ^ (3 : ℕ)) ∧
        (∀ s : ℝ, ‖deriv H s‖ ≤ C * (1 + |d|) ^ (3 : ℕ) / (1 + |s|) ^ (3 : ℕ)) := by
  let ψ (u : ℝ) := (2 * (Real.pi : ℂ) * Complex.I * (u : ℂ)) * φ u
  have hψc : HasCompactSupport ψ := hc.mul_left
  have hψ (j : ℕ) : ContDiff ℝ j ψ := by
    have hcast : ContDiff ℝ j (fun u : ℝ => (u : ℂ)) := Complex.ofRealCLM.contDiff
    exact (contDiff_const.mul hcast).mul (hφ j)
  obtain ⟨C₁, hC₁, hy₁⟩ := integral_norm_iteratedDeriv_bandModulation_le hc hφ
  obtain ⟨C₂, hC₂, hy₂⟩ := integral_norm_iteratedDeriv_bandModulation_le hψc hψ
  let C := 8 * max C₁ C₂
  refine ⟨C, mul_nonneg (by norm_num) (hC₁.trans (le_max_left _ _)), ?_⟩
  intro d
  let H := 𝓕⁻ (bandModulation d φ)
  have hD (s : ℝ) : HasDerivAt H (𝓕⁻ (bandModulation d ψ) s) s := by
    have hh := hasCompactSupport_bandModulation d hc
    have hb := (contDiff_bandModulation d 0 (hφ 0)).continuous
    have hm : Integrable (fun u : ℝ => u • bandModulation d φ u) :=
      (continuous_id.smul hb).integrable_of_hasCompactSupport hh.smul_left
    have he : (fun u : ℝ => (2 * (Real.pi : ℂ) * Complex.I * (u : ℂ)) * bandModulation d φ u) =
      bandModulation d ψ := by
      funext u
      simp only [bandModulation, ψ, mul_assoc]
    rw [← he]
    exact hasDerivAt_bandFourierInv (hb.integrable_of_hasCompactSupport hh) hm s
  refine ⟨fun s => (hD s).differentiableAt, ?_, ?_⟩
  · intro s
    have h := norm_bandFourierInv_le_of_integrals (hasCompactSupport_bandModulation d hc)
      (fun j => contDiff_bandModulation d j (hφ j)) (by positivity : 0 ≤ C₁ * (1 + |d|) ^ (3 : ℕ))
      (by simpa only [iteratedDeriv_zero] using hy₁ d 0 (by decide)) (hy₁ d 3 le_rfl) s
    have hc₁ : 8 * C₁ ≤ C :=
      mul_le_mul_of_nonneg_left (le_max_left C₁ C₂) (by norm_num)
    rw [← mul_assoc] at h
    exact h.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc₁ (by positivity)) (by positivity))
  · intro s
    rw [(hD s).deriv]
    have h := norm_bandFourierInv_le_of_integrals (hasCompactSupport_bandModulation d hψc)
      (fun j => contDiff_bandModulation d j (hψ j)) (by positivity : 0 ≤ C₂ * (1 + |d|) ^ (3 : ℕ))
      (by simpa only [iteratedDeriv_zero] using hy₂ d 0 (by decide)) (hy₂ d 3 le_rfl) s
    have hc₂ : 8 * C₂ ≤ C :=
      mul_le_mul_of_nonneg_left (le_max_right C₁ C₂) (by norm_num)
    rw [← mul_assoc] at h
    exact h.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc₂ (by positivity)) (by positivity))

end ShowcaseProofs.D
