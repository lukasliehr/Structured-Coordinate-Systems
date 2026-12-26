module

public import Lean_Code.ShowcaseProofs.D.BandOperator

@[expose] public section

/-! The one-dimensional band bound on the measurable fibers used by Fubini. -/

noncomputable section
open MeasureTheory
open scoped ENNReal FourierTransform SchwartzMap

namespace ShowcaseProofs.D

theorem exists_bandMultiplierFiberBound {a b P t : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (ht : 1 < t) {φ : ℝ → ℂ}
    (hc : HasCompactSupport φ) (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hv : ∀ u, ¬ (a ≤ |u| ∧ |u| ≤ b) → φ u = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℤ) (J : Finset ℤ) (ε : ℤ → ℝ),
      (∀ j ∈ J, |ε j| ≤ 1) → ∀ {f : ℝ → ℂ}, Integrable f → Measurable f →
        MemLp f (ENNReal.ofReal t) →
        eLpNorm (bandConvolve (bandMultiplierKernel P n J ε φ) f) (ENNReal.ofReal t) volume ≤
          ENNReal.ofReal (C * (1 + |(n : ℝ)|) ^ (3 : ℕ)) * eLpNorm f (ENNReal.ofReal t) volume := by
  rcases lt_trichotomy t 2 with hlt | rfl | hgt
  · obtain ⟨C, hC, h⟩ := bandMultiplier_eLpNorm_le (P := P) ha hab ht hlt hc hφ hv
    exact ⟨C, hC, fun n J ε hε f hf hm _ => h n J ε hε hf hm⟩
  · obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hφ.continuous
    let B := ((⌊(Real.log b - Real.log a) / Real.log 2⌋₊ : ℝ) + 1) * M
    have hB : 0 ≤ B := by dsimp [B]; positivity [(norm_nonneg (φ 0)).trans (hM 0)]
    refine ⟨B, hB, ?_⟩
    intro n J ε hε f hf hfm hfp
    let m := bandMultiplierSchwartzSymbol P n J ε hc hφ
    let K := bandMultiplierKernel P n J ε φ
    let bK := (𝓕⁻ m : 𝓢(ℝ, ℂ)).toBoundedContinuousFunction
    have hK : ((𝓕⁻ m : 𝓢(ℝ, ℂ)) : ℝ → ℂ) = K :=
      bandMultiplierSchwartzSymbol_inverse P n J ε hc hφ
    have hK₀ (x : ℝ) : ‖K x‖ ≤ ‖bK‖ := by
      simpa only [bK, SchwartzMap.toBoundedContinuousFunction_apply, hK] using
        BoundedContinuousFunction.norm_coe_le_norm bK x
    have hKm (x : ℝ) : ‖𝓕 K x‖ ≤ B := by
      rw [← hK, ← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq,
        show (m : ℝ → ℂ) = _ from bandMultiplierSchwartzSymbol_coe P n J ε hc hφ]
      exact norm_signedBandSymbol_le ha hab P n J ε φ x hε hM hv
    have hf₂ : Integrable (fun x => ‖f x‖ ^ 2) :=
      (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp
        (by simpa only [ENNReal.ofReal_ofNat] using hfp)
    have hsq := bandConvolve_sq_moment_le (hK ▸ (𝓕⁻ m : 𝓢(ℝ, ℂ)).integrable)
      (hK ▸ (𝓕⁻ m : 𝓢(ℝ, ℂ)).continuous) hK₀ hKm hf hf₂
    have h₂ : (0 : ℝ) < 2 := by norm_num
    have hg : Integrable (bandConvolve K f) :=
      integrable_bandConvolve (hK ▸ (𝓕⁻ m : 𝓢(ℝ, ℂ)).integrable) hf
    rw [measurable_eLpNorm_ofReal_exponent _ h₂ _ hg.aestronglyMeasurable,
      measurable_eLpNorm_ofReal_exponent _ h₂ _ hf.aestronglyMeasurable]
    have h := ENNReal.rpow_le_rpow hsq (inv_nonneg.mpr h₂.le)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr h₂.le), ENNReal.ofReal_pow hB,
      ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul] at h
    have hb : (2 : ℝ) * (2 : ℝ)⁻¹ = 1 := by norm_num
    simp only [Nat.cast_ofNat, hb, ENNReal.rpow_one, Real.rpow_two] at h ⊢
    refine h.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
    exact le_mul_of_one_le_right hB (one_le_pow₀ (by linarith [abs_nonneg (n : ℝ)]))
  · exact bandMultiplier_eLpNorm_le_high (P := P) ha hab hgt hc hφ hv

end ShowcaseProofs.D
