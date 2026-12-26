module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

/-! The off-interval kernel bound in the weak (1,1) part of ft:bands. -/

noncomputable section
open MeasureTheory Set Filter

namespace ShowcaseProofs.D

/-- Off the triple interval, the oscillation of the kernel on one translated
interval is bounded by its length times the inverse squared distance. -/
theorem norm_band_kernel_sub_center_le (K : ℝ → ℂ) (hK : Differentiable ℝ K)
    {C : ℝ} (hC : 0 ≤ C) (hD : ∀ z ≠ 0, ‖deriv K z‖ ≤ C / |z| ^ 2)
    {a b x y : ℝ} (hab : a < b) (hy : y ∈ Icc a b)
    (hx : 3 * (b - a) / 2 ≤ |x - (a + b) / 2|) :
    ‖K (x - y) - K (x - (a + b) / 2)‖ ≤
      2 * C * (b - a) / |x - (a + b) / 2| ^ 2 := by
  let c := (a + b) / 2
  let D := |x - c|
  let r := (b - a) / 2
  let W := Icc (x - c - r) (x - c + r)
  have hr : 0 < r := by dsimp [r]; linarith
  have hDx : 3 * r ≤ D := by dsimp [D, c, r]; linarith
  have hDpos : 0 < D := by linarith
  have hyc : |y - c| ≤ r := by
    apply abs_le.mpr
    dsimp [c, r]
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hyW : x - y ∈ W := by
    have h := abs_le.mp hyc
    exact ⟨by linarith [h.2], by linarith [h.1]⟩
  have hcW : x - c ∈ W := ⟨by linarith, by linarith⟩
  have hlower (z : ℝ) (hz : z ∈ W) : D / 2 ≤ |z| := by
    have h : |(x - c) - z| ≤ r := abs_le.mpr ⟨by linarith [hz.2], by linarith [hz.1]⟩
    have htr := abs_add_le z ((x - c) - z)
    rw [show z + (x - c - z) = x - c by ring] at htr
    change D ≤ |z| + |x - c - z| at htr
    linarith
  have hbound (z : ℝ) (hz : z ∈ W) : ‖deriv K z‖ ≤ 4 * C / D ^ 2 := by
    have hp : 0 < D / 2 := by positivity
    have hz₀ : z ≠ 0 := by
      intro he
      have hh := hlower z hz
      rw [he, abs_zero] at hh
      linarith
    calc
      _ ≤ C / |z| ^ 2 := hD z hz₀
      _ ≤ C / (D / 2) ^ 2 :=
        div_le_div_of_nonneg_left hC (by positivity) (pow_le_pow_left₀ hp.le (hlower z hz) _)
      _ = _ := by ring
  have hn := Convex.norm_image_sub_le_of_norm_deriv_le (fun z _ => hK z) hbound (convex_Icc _ _) hcW hyW
  calc
    _ ≤ (4 * C / D ^ 2) * ‖(x - y) - (x - c)‖ := hn
    _ ≤ (4 * C / D ^ 2) * r := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [Real.norm_eq_abs, show x - y - (x - c) = -(y - c) by ring, abs_neg]
      exact hyc
    _ = _ := by dsimp [D, r, c]; ring

/-- The mean-zero bad part gains cancellation off the triple interval. -/
theorem norm_integral_band_badPiece_le (K : ℝ → ℂ) (hK : Differentiable ℝ K)
    {C : ℝ} (hC : 0 ≤ C) (hD : ∀ z ≠ 0, ‖deriv K z‖ ≤ C / |z| ^ 2)
    {a b x : ℝ} (hab : a < b) (f : ℝ → ℂ) (hf : IntegrableOn f (Icc a b))
    (hzero : (∫ y in Icc a b, f y) = 0)
    (hx : 3 * (b - a) / 2 ≤ |x - (a + b) / 2|) :
    ‖∫ y in Icc a b, K (x - y) * f y‖ ≤
      (2 * C * (b - a) / |x - (a + b) / 2| ^ 2) * ∫ y in Icc a b, ‖f y‖ := by
  let c := (a + b) / 2
  let A := 2 * C * (b - a) / |x - c| ^ 2
  let μ := (volume : Measure ℝ).restrict (Icc a b)
  let G (y : ℝ) := K (x - y) - K (x - c)
  have hG : Continuous G := (hK.continuous.comp (continuous_const.sub continuous_id)).sub continuous_const
  have hbound : ∀ᵐ y ∂μ, ‖G y‖ ≤ A := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with y hy
    exact norm_band_kernel_sub_center_le K hK hC hD hab hy hx
  have hgI : Integrable (fun y => G y * f y) μ :=
    hf.bdd_mul hG.aestronglyMeasurable hbound
  have hconst : Integrable (fun y => K (x - c) * f y) μ := hf.const_mul _
  have hcancel : (∫ y, K (x - y) * f y ∂μ) = ∫ y, G y * f y ∂μ := by
    have he : (fun y => K (x - y) * f y) = fun y => G y * f y + K (x - c) * f y := by
      funext y
      dsimp [G]
      ring
    rw [he, integral_add hgI hconst, integral_const_mul, hzero, mul_zero, add_zero]
  have hmono : (∫ y, ‖G y * f y‖ ∂μ) ≤ ∫ y, A * ‖f y‖ ∂μ := by
    apply integral_mono_ae hgI.norm (hf.norm.const_mul _)
    exact hbound.mono fun y hy => by
      change ‖G y * f y‖ ≤ A * ‖f y‖
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)
  rw [integral_const_mul] at hmono
  change ‖∫ y, K (x - y) * f y ∂μ‖ ≤ _
  rw [hcancel]
  exact (norm_integral_le_integral_norm _).trans hmono

end ShowcaseProofs.D
