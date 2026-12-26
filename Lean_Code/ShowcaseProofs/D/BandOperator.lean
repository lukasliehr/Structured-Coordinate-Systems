module

public import Lean_Code.ShowcaseProofs.D.BandHighExponent

@[expose] public section

/-! The signed band estimate on (L_t(mathbb R)), for (1<t<infty). -/

noncomputable section
open MeasureTheory
open scoped ENNReal FourierTransform SchwartzMap

namespace ShowcaseProofs.D

private theorem bandMultiplier_schwartz_two_le {m : 𝓢(ℝ, ℂ)} {M : ℝ}
    (hM₀ : 0 ≤ M) (hM : ∀ x, ‖m x‖ ≤ M) (f : 𝓢(ℝ, ℂ)) :
    ‖(bandMultiplierOnSchwartz m f).toLp 2‖ ≤ M * ‖f.toLp 2‖ := by
  let g := bandMultiplierOnSchwartz m f
  have h (x : ℝ) : (𝓕 g) x = (𝓕 f) x * m x := by
    simp [g, bandMultiplierOnSchwartz, SchwartzMap.fourier_convolution,
      SchwartzMap.pairing_apply_apply, FourierTransform.fourier_fourierInv_eq]
  have hn : eLpNorm (𝓕 g : 𝓢(ℝ, ℂ)) 2 volume ≤
      ENNReal.ofReal M * eLpNorm (𝓕 f : 𝓢(ℝ, ℂ)) 2 volume := by
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul (𝓕 g : 𝓢(ℝ, ℂ)).continuous.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x => by
      rw [h, norm_mul, mul_comm M]
      exact mul_le_mul_of_nonneg_left (hM x) (norm_nonneg _)
  rw [← SchwartzMap.norm_fourier_toL2_eq g, ← SchwartzMap.norm_fourier_toL2_eq f,
    SchwartzMap.toLp, Lp.norm_toLp, SchwartzMap.toLp, Lp.norm_toLp,
    ← ENNReal.toReal_ofReal hM₀, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    ((𝓕 f : 𝓢(ℝ, ℂ)).memLp 2 volume).eLpNorm_ne_top) hn

set_option maxHeartbeats 900000 in
theorem exists_bandMultiplierBound {a b P t : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (ht : 1 < t) {φ : ℝ → ℂ}
    (hc : HasCompactSupport φ) (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hv : ∀ u, ¬ (a ≤ |u| ∧ |u| ≤ b) → φ u = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℤ) (J : Finset ℤ) (ε : ℤ → ℝ),
      (∀ j ∈ J, |ε j| ≤ 1) → ∀ f : 𝓢(ℝ, ℂ),
      ‖(bandMultiplierOnSchwartz (bandMultiplierSchwartzSymbol P n J ε hc hφ) f).toLp
        (ENNReal.ofReal t)‖ ≤ C * (1 + |(n : ℝ)|) ^ (3 : ℕ) * ‖f.toLp (ENNReal.ofReal t)‖ := by
  rcases lt_trichotomy t 2 with ht₂ | rfl | ht₂
  · obtain ⟨C, hC, h⟩ := bandMultiplier_eLpNorm_le (P := P) ha hab ht ht₂ hc hφ hv
    refine ⟨C, hC, ?_⟩
    intro n J ε hε f
    have hnorm (F : 𝓢(ℝ, ℂ)) :
        ‖F.toLp (ENNReal.ofReal t)‖ = (eLpNorm F (ENNReal.ofReal t) volume).toReal := by
      rw [SchwartzMap.toLp, Lp.norm_toLp]
    have hg : (bandMultiplierOnSchwartz (bandMultiplierSchwartzSymbol P n J ε hc hφ) f : ℝ → ℂ) =
        bandConvolve (bandMultiplierKernel P n J ε φ) f := by
      funext x
      simp only [bandMultiplierOnSchwartz_apply, bandMultiplierSchwartzSymbol_inverse]
    have hA : 0 ≤ C * (1 + |(n : ℝ)|) ^ (3 : ℕ) := by positivity
    rw [hnorm, hnorm, hg, ← ENNReal.toReal_ofReal hA, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (f.memLp (ENNReal.ofReal t) volume).eLpNorm_ne_top)
      (h n J ε hε f.integrable f.continuous.measurable)
  · obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hφ.continuous
    let B := ((⌊(Real.log b - Real.log a) / Real.log 2⌋₊ : ℝ) + 1) * M
    have hB : 0 ≤ B := by dsimp [B]; positivity [(norm_nonneg (φ 0)).trans (hM 0)]
    refine ⟨B, hB, ?_⟩
    intro n J ε hε f
    let m := bandMultiplierSchwartzSymbol P n J ε hc hφ
    have hm (x : ℝ) : ‖m x‖ ≤ B := by
      rw [show (m : ℝ → ℂ) = _ from bandMultiplierSchwartzSymbol_coe P n J ε hc hφ]
      exact norm_signedBandSymbol_le ha hab P n J ε φ x hε hM hv
    rw [ENNReal.ofReal_ofNat]
    refine (bandMultiplier_schwartz_two_le hB hm f).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact le_mul_of_one_le_right hB (one_le_pow₀ (by linarith [abs_nonneg (n : ℝ)]))
  · exact bandMultiplier_schwartz_norm_le_high (P := P) ha hab ht₂ hc hφ hv

/-- The estimate holds for the unique continuous extension of the signed
Schwartz multiplier, with a constant independent of the finite band set. -/
theorem exists_signedBandOperator {a b P t : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (ht : 1 < t) {φ : ℝ → ℂ}
    (hc : HasCompactSupport φ) (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hv : ∀ u, ¬ (a ≤ |u| ∧ |u| ≤ b) → φ u = 0) :
    letI : Fact (1 ≤ ENNReal.ofReal t) := ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal ht.le⟩
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℤ) (J : Finset ℤ) (ε : ℤ → ℝ),
      (∀ j ∈ J, |ε j| ≤ 1) →
      ∃ T : Lp ℂ (ENNReal.ofReal t) (volume : Measure ℝ) →L[ℂ] Lp ℂ (ENNReal.ofReal t) volume,
        ‖T‖ ≤ C * (1 + |(n : ℝ)|) ^ (3 : ℕ) ∧
        ∀ f : 𝓢(ℝ, ℂ), T (f.toLp (ENNReal.ofReal t)) =
          (bandMultiplierOnSchwartz (bandMultiplierSchwartzSymbol P n J ε hc hφ) f).toLp (ENNReal.ofReal t) := by
  obtain ⟨C, hC, h⟩ := exists_bandMultiplierBound (P := P) ha hab ht hc hφ hv
  let _ : Fact (1 ≤ ENNReal.ofReal t) := ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal ht.le⟩
  exact ⟨C, hC, fun n J ε hε =>
    exists_bandMultiplierLp (ENNReal.ofReal t) ENNReal.ofReal_ne_top _ (by positivity) (h n J ε hε)⟩

end ShowcaseProofs.D
