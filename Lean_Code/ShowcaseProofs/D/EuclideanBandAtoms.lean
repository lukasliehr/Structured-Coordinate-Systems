import Lean_Code.ShowcaseProofs.D.RectangularBandEstimate
import Lean_Code.ShowcaseProofs.D.BandBoundedInput
import Lean_Code.ShowcaseProofs.D.ProductBandPairing

/-! Euclidean representatives for the atom operators and their pairings. -/

noncomputable section
open MeasureTheory Finset
open scoped ENNReal FourierTransform SchwartzMap ComplexConjugate

namespace ShowcaseProofs.D

def euclideanBandAtom {k : ℕ} (P : ℝ) (n j : Fin k → ℤ) (φ : Fin k → ℝ → ℂ)
    (f : BandEuclidean k → ℂ) (x : BandEuclidean k) : ℂ :=
  bandProductConvolve (fun i => bandAtomKernel P (n i) (j i) (φ i))
    (f ∘ WithLp.toLp 2) x.ofLp

theorem euclideanBandAtom_regular {k : ℕ} (P : ℝ) (n j : Fin k → ℤ) (φ : Fin k → ℝ → ℂ)
    (hc : ∀ i, HasCompactSupport (φ i)) (hφ : ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (φ i))
    {f : BandEuclidean k → ℂ} (hfm : Measurable f) (hf : Integrable f) :
    Measurable (euclideanBandAtom P n j φ f) ∧ Integrable (euclideanBandAtom P n j φ f) ∧
      ∀ {p : ℝ}, 1 < p → MemLp (euclideanBandAtom P n j φ f) (ENNReal.ofReal p) := by
  let e := MeasurableEquiv.toLp 2 (BandCoordinates k)
  have he : MeasurePreserving e := PiLp.volume_preserving_toLp (Fin k)
  let K i := bandAtomKernel P (n i) (j i) (φ i)
  let F := f ∘ e
  let G := bandProductConvolve K F
  have hreg (i : Fin k) := bandAtomKernel_regular P (n i) (j i) (hc i) (hφ i)
  choose M hM using fun i => (hreg i).2.2
  have hF : Integrable F := he.integrable_comp_of_integrable hf
  have hGm : Measurable G := measurable_bandProductConvolve (fun i => (hreg i).1) (hfm.comp e.measurable)
  have hGi : Integrable G := integrable_bandProductConvolve (fun i => (hreg i).2.1) hF
  have hMG (x : BandCoordinates k) : ‖G x‖ ≤ (∏ i, M i) * ∫ y, ‖F y‖ := by
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_const_mul]
    have hFi : Integrable (fun y => bandProductKernel K (x - y) * F y) :=
      hF.bdd_mul (((measurable_bandProductKernel (fun i => (hreg i).1)).comp
        (measurable_const.sub measurable_id)).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun _ => norm_bandProductKernel_le hM _)
    exact integral_mono hFi.norm (hF.norm.const_mul _) fun y => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (norm_bandProductKernel_le hM _) (norm_nonneg _)
  have hᵢ := he.symm.integrable_comp_of_integrable hGi
  have hm := hGm.comp e.symm.measurable
  exact ⟨hm, hᵢ, fun hp => memLp_of_integrable_of_bounded hᵢ hm (fun x => hMG (e.symm x)) hp⟩

theorem integral_euclideanBandAtom_pair {k : ℕ} (P : ℝ) (n n' j : Fin k → ℤ)
    (φ ψ : Fin k → ℝ → ℂ) (hc : ∀ i, HasCompactSupport (φ i)) (hc' : ∀ i, HasCompactSupport (ψ i))
    (hφ : ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (φ i))
    (hψ : ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ψ i))
    {f g : BandEuclidean k → ℂ} (hf : Integrable f) (hg : Integrable g)
    (hfm : Measurable f) (hgm : Measurable g) :
    (∫ x, euclideanBandAtom P n j φ f x * conj (euclideanBandAtom P n' j ψ g x)) =
      ∫ ξ,
        ((∏ i, φ i ((2 : ℝ) ^ (-j i) * ξ i) *
          Complex.exp (((2 * Real.pi * (n i : ℝ) * ((2 : ℝ) ^ (-j i) * ξ i) / P : ℝ) : ℂ) * Complex.I)) *
            𝓕 f ξ) *
        conj ((∏ i, ψ i ((2 : ℝ) ^ (-j i) * ξ i) *
          Complex.exp (((2 * Real.pi * (n' i : ℝ) * ((2 : ℝ) ^ (-j i) * ξ i) / P : ℝ) : ℂ) * Complex.I)) *
            𝓕 g ξ) := by
  obtain ⟨_, hAf, hAfp⟩ := euclideanBandAtom_regular P n j φ hc hφ hfm hf
  obtain ⟨_, hAg, hAgp⟩ := euclideanBandAtom_regular P n' j ψ hc' hψ hgm hg
  rw [← integral_fourier_mul_conj_eq hAf hAg
    (by simpa only [ENNReal.ofReal_ofNat] using hAfp (p := 2) (by norm_num))
    (by simpa only [ENNReal.ofReal_ofNat] using hAgp (p := 2) (by norm_num))]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun ξ => by
    dsimp only
    rw [show 𝓕 (euclideanBandAtom P n j φ f) ξ = _ from fourier_bandProductAtoms P n j φ hc hφ hf ξ,
      show 𝓕 (euclideanBandAtom P n' j ψ g) ξ = _ from fourier_bandProductAtoms P n' j ψ hc' hψ hg ξ]

theorem exists_euclideanBandSquareBound {k : ℕ} {P t : ℝ} (ht : 1 < t)
    (a b : Fin k → ℝ) (ha : ∀ i, 0 < a i) (hab : ∀ i, a i ≤ b i)
    (φ : Fin k → ℝ → ℂ) (hc : ∀ i, HasCompactSupport (φ i))
    (hφ : ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (φ i))
    (hv : ∀ i u, ¬ (a i ≤ |u| ∧ |u| ≤ b i) → φ i u = 0) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (n : Fin k → ℤ) (J : Fin k → Finset ℤ)
      {f : BandEuclidean k → ℂ}, Measurable f → Integrable f → MemLp f (ENNReal.ofReal t) →
      let S := finiteBandSquare (fun j : (i : Fin k) → J i =>
        euclideanBandAtom P n (fun i => (j i : ℤ)) φ f)
      MemLp S (ENNReal.ofReal t) ∧ lpNorm S (ENNReal.ofReal t) volume ≤
        D * (∏ i, (1 + |(n i : ℝ)|) ^ (3 : ℕ)) * lpNorm f (ENNReal.ofReal t) volume := by
  obtain ⟨D, hD, h⟩ := exists_rectangularBandSquareBound (P := P) ht a b ha hab φ hc hφ hv
  refine ⟨D.toReal, ENNReal.toReal_nonneg, ?_⟩
  intro n J f hfm hf hft
  let e := MeasurableEquiv.toLp 2 (BandCoordinates k)
  have he : MeasurePreserving e := PiLp.volume_preserving_toLp (Fin k)
  let F := f ∘ e
  let S := finiteBandSquare (fun j : (i : Fin k) → J i =>
    euclideanBandAtom P n (fun i => (j i : ℤ)) φ f)
  have hSm : Measurable S := by
    unfold S finiteBandSquare
    apply Real.continuous_sqrt.measurable.comp
    exact Finset.measurable_sum _ fun j _ => ((euclideanBandAtom_regular P n _ φ hc hφ hfm hf).1.norm.pow_const (2 : ℕ))
  have hv := h n J (hfm.comp e.measurable) (he.integrable_comp_of_integrable hf) (hft.comp_measurePreserving he)
  have hSe : S ∘ e = fun x => Real.sqrt (∑ j : (i : Fin k) → J i,
      ‖bandProductConvolve (fun i => bandAtomKernel P (n i) (j i : ℤ) (φ i)) F x‖ ^ 2) := rfl
  have hbound : eLpNorm S (ENNReal.ofReal t) volume ≤ D *
      (∏ i, ENNReal.ofReal ((1 + |(n i : ℝ)|) ^ (3 : ℕ))) * eLpNorm f (ENNReal.ofReal t) volume := by
    rw [← eLpNorm_comp_measurePreserving hSm.aestronglyMeasurable he,
      ← eLpNorm_comp_measurePreserving hfm.aestronglyMeasurable he, hSe]
    exact hv
  have hb : (∏ i, ENNReal.ofReal ((1 + |(n i : ℝ)|) ^ (3 : ℕ))) < ⊤ :=
    ENNReal.prod_lt_top fun _ _ => ENNReal.ofReal_lt_top
  have htop := ENNReal.mul_lt_top (ENNReal.mul_lt_top hD hb) hft.2
  refine ⟨⟨hSm.aestronglyMeasurable, hbound.trans_lt htop⟩, ?_⟩
  have hh := ENNReal.toReal_mono htop.ne hbound
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_prod] at hh
  have hnonneg (i : Fin k) : 0 ≤ (1 + |(n i : ℝ)|) ^ (3 : ℕ) := by positivity
  simp only [ENNReal.toReal_ofReal (hnonneg _),
    toReal_eLpNorm hSm.aestronglyMeasurable, toReal_eLpNorm hfm.aestronglyMeasurable] at hh
  exact hh

end ShowcaseProofs.D
