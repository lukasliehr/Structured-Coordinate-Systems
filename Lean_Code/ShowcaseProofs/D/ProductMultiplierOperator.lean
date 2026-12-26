module

public import Lean_Code.ShowcaseProofs.D.SchwartzDualNorm

@[expose] public section

/-! Extend the smooth Euclidean product multiplier from Schwartz functions to (L_p). -/

noncomputable section
open MeasureTheory
open scoped ENNReal FourierTransform SchwartzMap ComplexConjugate

namespace ShowcaseProofs.D

def productMultiplierSchwartzCLM {k : ℕ} (m : 𝓢(BandEuclidean k, ℂ)) :
    𝓢(BandEuclidean k, ℂ) →L[ℂ] 𝓢(BandEuclidean k, ℂ) :=
  SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ).flip (𝓕⁻ m)

theorem fourier_productMultiplierSchwartzCLM {k : ℕ} (m f : 𝓢(BandEuclidean k, ℂ))
    (ξ : BandEuclidean k) :
    (𝓕 (productMultiplierSchwartzCLM m f)) ξ = m ξ * (𝓕 f) ξ := by
  rw [productMultiplierSchwartzCLM, SchwartzMap.convolution_flip, SchwartzMap.fourier_convolution,
    FourierTransform.fourier_fourierInv_eq, SchwartzMap.pairing_apply_apply,
    ContinuousLinearMap.mul_apply', mul_comm]

theorem integral_productMultiplierSchwartzCLM_pair {k : ℕ} (m f g : 𝓢(BandEuclidean k, ℂ)) :
    (∫ x, productMultiplierSchwartzCLM m f x * conj (g x)) =
      ∫ x, m x * ((𝓕 f) x * conj ((𝓕 g) x)) := by
  let u := productMultiplierSchwartzCLM m f
  have h := integral_fourier_mul_conj_eq u.integrable g.integrable (u.memLp 2 volume) (g.memLp 2 volume)
  change (∫ x, u x * conj (g x)) = _
  rw [← h]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    simp only [← SchwartzMap.fourier_coe, u, fourier_productMultiplierSchwartzCLM, mul_assoc]

theorem exists_productMultiplierLpBound (k : ℕ) {p : ℝ} (hp : 1 < p) :
    letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le⟩
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (m : 𝓢(BandEuclidean k, ℂ)) {B : ℝ}, 0 ≤ B →
      bandMixedDerivativeBound m B →
      ∃ T : Lp ℂ (ENNReal.ofReal p) (volume : Measure (BandEuclidean k)) →L[ℂ] Lp ℂ (ENNReal.ofReal p) volume,
        ‖T‖ ≤ M * B ∧ ∀ f : 𝓢(BandEuclidean k, ℂ),
          T (f.toLp (ENNReal.ofReal p)) = (productMultiplierSchwartzCLM m f).toLp (ENNReal.ofReal p) := by
  let P := ENNReal.ofReal p
  let _ : Fact (1 ≤ P) := ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le⟩
  let q := Real.conjExponent p
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  obtain ⟨M, hM, hpair⟩ := productMultiplier_fourier_pairing_bound k hpq
  refine ⟨M, hM, ?_⟩
  intro m B hB hm
  have hLp (r : ℝ≥0∞) (f : 𝓢(BandEuclidean k, ℂ)) : lpNorm f r volume = ‖f.toLp r‖ := by
    rw [SchwartzMap.toLp, Lp.norm_toLp, toReal_eLpNorm]
  have hbound (f : 𝓢(BandEuclidean k, ℂ)) :
      ‖(productMultiplierSchwartzCLM m f).toLp P‖ ≤ (M * B) * ‖f.toLp P‖ := by
    apply schwartz_norm_toLp_le_of_pairings hpq (productMultiplierSchwartzCLM m f)
      (mul_nonneg (mul_nonneg hM hB) (norm_nonneg _))
    intro g
    rw [integral_productMultiplierSchwartzCLM_pair]
    simpa only [hLp] using hpair m hB hm f g
  let e := (SchwartzMap.toLpCLM ℂ ℂ P (volume : Measure (BandEuclidean k))).toLinearMap
  let F := e.comp (productMultiplierSchwartzCLM m).toLinearMap
  have hn (f : 𝓢(BandEuclidean k, ℂ)) : ‖F f‖ ≤ (M * B) * ‖e f‖ := hbound f
  have hd : DenseRange e := SchwartzMap.denseRange_toLpCLM ENNReal.ofReal_ne_top
  exact ⟨F.extendOfNorm e, LinearMap.opNorm_extendOfNorm_le hd (mul_nonneg hM hB) hn,
    fun f => LinearMap.extendOfNorm_eq hd ⟨M * B, hn⟩ f⟩

end ShowcaseProofs.D
