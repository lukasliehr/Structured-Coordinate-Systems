module

public import Lean_Code.ShowcaseProofs.D.BandLp
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-! Fubini transfers each one-dimensional band estimate to a coordinate. -/

noncomputable section
open MeasureTheory
open scoped ENNReal Convolution

namespace ShowcaseProofs.D

/-- A uniform bound on each one-dimensional fiber gives the same estimate
on the product space. -/
theorem eLpNorm_productFiber_le_ae {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure Y) (ν : Measure X) [SFinite μ] [SFinite ν]
    {f g : Y × X → ℂ} (hf : Measurable f) (hg : Measurable g) {t : ℝ} (ht : 0 < t)
    (C : ℝ≥0∞)
    (h : ∀ᵐ y ∂ν, eLpNorm (fun x => g (x, y)) (ENNReal.ofReal t) μ ≤
      C * eLpNorm (fun x => f (x, y)) (ENNReal.ofReal t) μ) :
    eLpNorm g (ENNReal.ofReal t) (μ.prod ν) ≤
      C * eLpNorm f (ENNReal.ofReal t) (μ.prod ν) := by
  rw [measurable_eLpNorm_ofReal_exponent _ ht _ hg.aestronglyMeasurable,
    measurable_eLpNorm_ofReal_exponent _ ht _ hf.aestronglyMeasurable,
    ← ENNReal.rpow_le_rpow_iff ht, ENNReal.mul_rpow_of_nonneg _ _ ht.le,
    ENNReal.rpow_inv_rpow ht.ne', ENNReal.rpow_inv_rpow ht.ne',
    lintegral_prod_symm' _ (by fun_prop), lintegral_prod_symm' _ (by fun_prop),
    ← lintegral_const_mul _ ((hf.norm.pow_const t).ennreal_ofReal.lintegral_prod_left')]
  apply lintegral_mono_ae
  filter_upwards [h] with y hy
  have hh := ENNReal.rpow_le_rpow hy ht.le
  have hgy : Measurable (fun x => g (x,y)) := hg.comp (measurable_id.prodMk measurable_const)
  have hfy : Measurable (fun x => f (x,y)) := hf.comp (measurable_id.prodMk measurable_const)
  rwa [measurable_eLpNorm_ofReal_exponent _ ht _ hgy.aestronglyMeasurable,
    measurable_eLpNorm_ofReal_exponent _ ht _ hfy.aestronglyMeasurable,
    ENNReal.mul_rpow_of_nonneg _ _ ht.le, ENNReal.rpow_inv_rpow ht.ne',
    ENNReal.rpow_inv_rpow ht.ne'] at hh

theorem eLpNorm_bandFiber_le_ae {X : Type*} [MeasurableSpace X] (ν : Measure X) [SFinite ν]
    {f g : ℝ × X → ℂ} (hf : Measurable f) (hg : Measurable g) {t : ℝ} (ht : 0 < t)
    (C : ℝ≥0∞)
    (h : ∀ᵐ y ∂ν, eLpNorm (fun x => g (x, y)) (ENNReal.ofReal t) volume ≤
      C * eLpNorm (fun x => f (x, y)) (ENNReal.ofReal t) volume) :
    eLpNorm g (ENNReal.ofReal t) (volume.prod ν) ≤
      C * eLpNorm f (ENNReal.ofReal t) (volume.prod ν) :=
  eLpNorm_productFiber_le_ae volume ν hf hg ht C h

theorem ae_integrable_memLp_productFiber {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure Y) (ν : Measure X) [SFinite μ] [SFinite ν] {f : Y × X → ℂ}
    (hf : Measurable f) (hf₁ : Integrable f (μ.prod ν)) {t : ℝ} (ht : 0 < t)
    (hft : MemLp f (ENNReal.ofReal t) (μ.prod ν)) :
    ∀ᵐ y ∂ν, Integrable (fun x => f (x, y)) μ ∧ MemLp (fun x => f (x, y)) (ENNReal.ofReal t) μ := by
  have hm : Measurable (fun z => ENNReal.ofReal (‖f z‖ ^ t)) := (hf.norm.pow_const t).ennreal_ofReal
  have hfin : (∫⁻ z, ENNReal.ofReal (‖f z‖ ^ t) ∂(μ.prod ν)) ≠ ⊤ := by
    intro he
    have hft' := hft.eLpNorm_ne_top
    rw [measurable_eLpNorm_ofReal_exponent _ ht _ hft.aestronglyMeasurable, he, ENNReal.top_rpow_of_pos (inv_pos.mpr ht)] at hft'
    exact hft' rfl
  rw [lintegral_prod_symm' _ hm] at hfin
  filter_upwards [hf₁.prod_left_ae, ae_lt_top hm.lintegral_prod_left' hfin] with y hy₁ hyt
  have hfy : Measurable (fun x => f (x, y)) := hf.comp (measurable_id.prodMk measurable_const)
  refine ⟨hy₁, ?_⟩
  rw [MemLp, measurable_eLpNorm_ofReal_exponent _ ht _ hfy.aestronglyMeasurable]
  exact ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.mpr ht.le) hyt.ne

theorem eLpNorm_bandFiber_le {X : Type*} [MeasurableSpace X] (ν : Measure X) [SFinite ν]
    {f g : ℝ × X → ℂ} (hf : Measurable f) (hg : Measurable g) {t : ℝ} (ht : 0 < t)
    (C : ℝ≥0∞)
    (h : ∀ y, eLpNorm (fun x => g (x, y)) (ENNReal.ofReal t) volume ≤
      C * eLpNorm (fun x => f (x, y)) (ENNReal.ofReal t) volume) :
    eLpNorm g (ENNReal.ofReal t) (volume.prod ν) ≤
      C * eLpNorm f (ENNReal.ofReal t) (volume.prod ν) :=
  eLpNorm_bandFiber_le_ae ν hf hg ht C (Filter.Eventually.of_forall h)

def bandConvolveOnFirst {X : Type*} (K : ℝ → ℂ) (f : ℝ × X → ℂ) (x : ℝ × X) : ℂ :=
  bandConvolve K (fun y => f (y, x.2)) x.1

theorem measurable_bandConvolveOnFirst {X : Type*} [MeasurableSpace X]
    {K : ℝ → ℂ} (hK : Measurable K) {f : ℝ × X → ℂ} (hf : Measurable f) :
    Measurable (bandConvolveOnFirst K f) := by
  have h : Measurable (fun z : (ℝ × X) × ℝ => K (z.1.1 - z.2) * f (z.2, z.1.2)) :=
    (hK.comp ((measurable_fst.comp measurable_fst).sub measurable_snd)).mul
      (hf.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem eLpNorm_bandConvolveOnFirst_le {X : Type*} [MeasurableSpace X] (ν : Measure X) [SFinite ν]
    {K : ℝ → ℂ} (hK : Measurable K) {f : ℝ × X → ℂ} (hf : Measurable f)
    (hf₁ : Integrable f (volume.prod ν)) {t : ℝ} (ht : 0 < t)
    (hft : MemLp f (ENNReal.ofReal t) (volume.prod ν))
    (C : ℝ≥0∞) (h : ∀ {u : ℝ → ℂ}, Measurable u → Integrable u → MemLp u (ENNReal.ofReal t) →
      eLpNorm (bandConvolve K u) (ENNReal.ofReal t) volume ≤ C * eLpNorm u (ENNReal.ofReal t) volume) :
    eLpNorm (bandConvolveOnFirst K f) (ENNReal.ofReal t) (volume.prod ν) ≤
      C * eLpNorm f (ENNReal.ofReal t) (volume.prod ν) := by
  refine eLpNorm_bandFiber_le_ae ν hf (measurable_bandConvolveOnFirst hK hf) ht C ?_
  have hm : Measurable (fun z => ENNReal.ofReal (‖f z‖ ^ t)) := (hf.norm.pow_const t).ennreal_ofReal
  have hfin : (∫⁻ z, ENNReal.ofReal (‖f z‖ ^ t) ∂(volume.prod ν)) ≠ ⊤ := by
    intro he
    have hft' := hft.eLpNorm_ne_top
    rw [measurable_eLpNorm_ofReal_exponent _ ht _ hft.aestronglyMeasurable, he, ENNReal.top_rpow_of_pos (inv_pos.mpr ht)] at hft'
    exact hft' rfl
  rw [lintegral_prod_symm' _ hm] at hfin
  filter_upwards [hf₁.prod_left_ae, ae_lt_top hm.lintegral_prod_left' hfin] with y hy₁ hyt
  have hfy : Measurable (fun x => f (x, y)) := hf.comp (measurable_id.prodMk measurable_const)
  apply h hfy hy₁
  rw [MemLp, measurable_eLpNorm_ofReal_exponent _ ht _ hfy.aestronglyMeasurable]
  exact ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.mpr ht.le) hyt.ne

theorem integrable_bandConvolveOnFirst {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [SFinite ν] {K : ℝ → ℂ} (hKm : Measurable K) (hK : Integrable K)
    {f : ℝ × X → ℂ} (hfm : Measurable f) (hf : Integrable f (volume.prod ν)) :
    Integrable (bandConvolveOnFirst K f) (volume.prod ν) := by
  let g := bandConvolveOnFirst K f
  have hgm : Measurable g := measurable_bandConvolveOnFirst hKm hfm
  apply (integrable_prod_iff' hgm.aestronglyMeasurable).mpr
  refine ⟨hf.prod_left_ae.mono fun y hy => integrable_bandConvolve hK hy, ?_⟩
  have hmeta : Integrable (fun y => ∫ x, ‖f (x, y)‖) ν := hf.integral_norm_prod_right
  refine (hmeta.const_mul (∫ x, ‖K x‖)).mono'
    (hgm.norm.stronglyMeasurable.integral_prod_left' (μ := volume)).aestronglyMeasurable ?_
  filter_upwards [hf.prod_left_ae] with y hy
  let u : ℝ → ℂ := fun x => f (x, y)
  let h := (fun x => ‖u x‖) ⋆[ContinuousLinearMap.mul ℝ ℝ] (fun x => ‖K x‖)
  have hi : Integrable h := hy.norm.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hK.norm
  rw [Real.norm_of_nonneg (integral_nonneg fun x => norm_nonneg (g (x, y)))]
  refine (integral_mono (integrable_bandConvolve hK hy).norm hi fun x => ?_).trans_eq ?_
  · simpa only [g, bandConvolveOnFirst, bandConvolve, h, convolution_def,
      ContinuousLinearMap.mul_apply', norm_mul, mul_comm] using
      norm_integral_le_integral_norm (fun z => K (x - z) * u z)
  · change (∫ x, h x) = _
    dsimp only [h]
    rw [integral_convolution (ContinuousLinearMap.mul ℝ ℝ) hy.norm hK.norm,
      ContinuousLinearMap.mul_apply', mul_comm]

end ShowcaseProofs.D
