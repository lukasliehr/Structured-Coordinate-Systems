module

public import Lean_Code.ShowcaseProofs.C.LocalHaar
public import Lean_Code.Basis.RealScalars
public import Lean_Code.Basis.Perturbation

@[expose] public section

/-! The real normalized Haar basis with contractive prefixes (Showcase-D, lem:haar). -/

noncomputable section

open PositiveBiorthogonal MeasureTheory StructuredBases
open SchauderTranslates.LpConstruction
open scoped ENNReal

namespace ShowcaseProofs.D

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

private theorem haar_im_eq_zero (n : ℕ) :
    ∀ᵐ x ∂volume, (dyadicHaarVector p n x).im = 0 := by
  cases n with
  | zero =>
    filter_upwards [(gridUnit 0).coe_indicator (𝕜 := ℂ) (p := p)] with x hx
    change (((gridUnit 0).indicator : LebesgueLp ℂ p) x).im = 0
    rw [hx]
    by_cases h : x ∈ (gridUnit 0).carrier <;> simp [Set.indicator_apply, h]
  | succ n =>
    let S := dyadicSplit n
    let c : ℝ := S.parent.length ^ (-1 / p.toReal)
    change ∀ᵐ x ∂volume,
      ((((c : ℂ) • (S.leftChild.indicator - S.rightChild.indicator)) : LebesgueLp ℂ p) x).im = 0
    filter_upwards [Lp.coeFn_smul (c : ℂ) (S.leftChild.indicator - S.rightChild.indicator :
        LebesgueLp ℂ p),
      Lp.coeFn_sub (S.leftChild.indicator : LebesgueLp ℂ p) S.rightChild.indicator,
      S.leftChild.coe_indicator (𝕜 := ℂ) (p := p), S.rightChild.coe_indicator (𝕜 := ℂ) (p := p)]
      with x h₁ h₂ h₃ h₄
    rw [h₁, Pi.smul_apply, smul_eq_mul, h₂, Pi.sub_apply, h₃, h₄]
    by_cases hl : x ∈ S.leftChild.carrier <;> by_cases hr : x ∈ S.rightChild.carrier <;>
      simp [Set.indicator_apply, hl, hr]

abbrev unitMeasure : Measure ℝ := volume.restrict (gridUnit 0).carrier

/-- The unit interval restriction of the normalized Haar system over the reals. -/
theorem exists_realUnitHaar {q : ℝ≥0∞} [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q]
    (hp : p ≠ ∞) :
    ∃ b : SchauderBasis ℝ (Lp ℝ p unitMeasure),
      (∀ n, ‖b n‖ = 1) ∧ (∀ N, ‖b.proj N‖ ≤ 1) ∧
      (b 0 : ℝ → ℝ) =ᵐ[unitMeasure] fun _ => 1 := by
  let s := (gridUnit 0).carrier
  have hs : MeasurableSet s := (gridUnit 0).measurable
  let U := (lpSupportedEquiv p volume s hs).symm
  let b := transport (dyadicHaarBasis (q := q) hp) U.toContinuousLinearEquiv
  have hbext (n : ℕ) : ∀ᵐ x ∂unitMeasure, b n x = dyadicHaarVector p n x := by
    have hn : (lpSupportedEquiv p volume s hs (b n)).val = dyadicHaarVector p n := by
      change (lpSupportedEquiv p volume s hs (U ((dyadicHaarBasis (q := q) hp) n))).val = _
      rw [LinearIsometryEquiv.apply_symm_apply]
      rfl
    have ha := ae_restrict_of_ae (s := s) (lpSupportedEquiv_ae p volume s hs (b n))
    rw [hn] at ha
    filter_upwards [ha, ae_restrict_mem hs] with x hx hxs
    rw [Set.indicator_of_mem hxs] at hx
    exact hx.symm
  let g (n : ℕ) := realPartLp p unitMeasure (b n)
  have hg (n : ℕ) : complexifyLp p unitMeasure (g n) = b n := by
    apply Lp.ext
    filter_upwards [complexifyLp_ae (g n), realPartLp_ae (b n), hbext n,
      ae_restrict_of_ae (s := s) (haar_im_eq_zero (p := p) n)] with x h₁ h₂ h₃ h₄
    rw [h₁]
    change ((realPartLp p unitMeasure (b n) x : ℝ) : ℂ) = _
    rw [h₂, h₃]
    apply Complex.ext <;> simp [h₄]
  refine ⟨realBasis b g hg, fun n => ?_, fun N => ?_, ?_⟩
  · change ‖g n‖ = 1
    rw [← norm_complexifyLp, hg]
    change ‖U ((dyadicHaarBasis (q := q) hp) n)‖ = 1
    rw [U.norm_map]
    exact norm_dyadicHaarVector hp n
  · exact (norm_realBasis_proj_le b g hg N).trans
      (norm_transport_proj_le_of_isometry _ U
        (norm_dyadicHaarBasis_proj_le (q := q) hp) N)
  · change (g 0 : ℝ → ℝ) =ᵐ[unitMeasure] _
    filter_upwards [realPartLp_ae (b 0), hbext 0,
      ae_restrict_of_ae (s := s) ((gridUnit 0).coe_indicator (𝕜 := ℂ) (p := p)),
      ae_restrict_mem hs] with x h₁ h₂ h₃ hx
    change realPartLp p unitMeasure (b 0) x = 1
    rw [h₁, h₂]
    change (((gridUnit 0).indicator : LebesgueLp ℂ p) x).re = 1
    rw [h₃, Set.indicator_of_mem hx]
    simp

end ShowcaseProofs.D
