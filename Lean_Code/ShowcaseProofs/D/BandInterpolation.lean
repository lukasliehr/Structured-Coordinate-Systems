module

public import Lean_Code.ShowcaseProofs.D.BandInterpolationWeights
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

@[expose] public section

/-! Integration of the distribution bounds in the strong (t,t) part of ft:bands. -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal

namespace ShowcaseProofs.D

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  (μ : Measure X) (ν : Measure Y) [SFinite μ]

def bandHigh {X : Type*} (t : ℝ) (f : X → ℝ) (l : ℝ) (x : X) : ℝ≥0∞ :=
  if l < f x then ENNReal.ofReal (l ^ (t - 2)) * ENNReal.ofReal (f x) else 0

def bandLow {X : Type*} (t : ℝ) (f : X → ℝ) (l : ℝ) (x : X) : ℝ≥0∞ :=
  if f x ≤ l then ENNReal.ofReal (l ^ (t - 3)) * ENNReal.ofReal (f x ^ 2) else 0

private theorem bandHigh_measurable {f : X → ℝ} (hf : Measurable f) (t : ℝ) :
    Measurable (fun z : ℝ × X => bandHigh t f z.1 z.2) :=
  Measurable.ite (measurableSet_lt measurable_fst (hf.comp measurable_snd)) (by fun_prop)
    measurable_const

private theorem bandLow_measurable {f : X → ℝ} (hf : Measurable f) (t : ℝ) :
    Measurable (fun z : ℝ × X => bandLow t f z.1 z.2) :=
  Measurable.ite (measurableSet_le (hf.comp measurable_snd) measurable_fst) (by fun_prop)
    measurable_const

theorem lintegral_bandHigh {f : X → ℝ} (hf : Measurable f) (hf₀ : ∀ x, 0 ≤ f x)
    {t : ℝ} (ht : 1 < t) :
    (∫⁻ l in Ioi (0 : ℝ), ∫⁻ x, bandHigh t f l x ∂μ) =
      ENNReal.ofReal (1 / (t - 1)) * ∫⁻ x, ENNReal.ofReal (f x ^ t) ∂μ := by
  have hslice (x : X) : (∫⁻ l in Ioi (0 : ℝ), bandHigh t f l x) =
      ENNReal.ofReal (1 / (t - 1)) * ENNReal.ofReal (f x ^ t) := by
    rw [show (fun l => bandHigh t f l x) =
      (Iio (f x)).indicator (fun l => ENNReal.ofReal (l ^ (t - 2)) * ENNReal.ofReal (f x)) from rfl,
      lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      inter_comm, Ioi_inter_Iio, lintegral_weight_above_cutoff ht (hf₀ x),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  rw [lintegral_lintegral_swap (bandHigh_measurable hf t).aemeasurable]
  simp_rw [hslice]
  exact lintegral_const_mul _ (by fun_prop)

theorem lintegral_bandLow {f : X → ℝ} (hf : Measurable f) (hf₀ : ∀ x, 0 ≤ f x)
    {t : ℝ} (ht₁ : 1 < t) (ht₂ : t < 2) :
    (∫⁻ l in Ioi (0 : ℝ), ∫⁻ x, bandLow t f l x ∂μ) =
      ENNReal.ofReal (1 / (2 - t)) * ∫⁻ x, ENNReal.ofReal (f x ^ t) ∂μ := by
  have hslice (x : X) : (∫⁻ l in Ioi (0 : ℝ), bandLow t f l x) =
      ENNReal.ofReal (1 / (2 - t)) * ENNReal.ofReal (f x ^ t) := by
    rw [show (fun l => bandLow t f l x) =
      (Ici (f x)).indicator (fun l => ENNReal.ofReal (l ^ (t - 3)) * ENNReal.ofReal (f x ^ 2)) from rfl,
      lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
      inter_comm, lintegral_weight_below_cutoff ht₁ ht₂ (hf₀ x),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  rw [lintegral_lintegral_swap (bandLow_measurable hf t).aemeasurable]
  simp_rw [hslice]
  exact lintegral_const_mul _ (by fun_prop)

/-- The layer-cake estimate after the two distribution bounds for the
input above and below the level have been multiplied by the layer weight. -/
theorem bandMoment_le_of_weighted_distribution {f : X → ℝ} {g : Y → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ y, 0 ≤ g y)
    {t : ℝ} (ht₁ : 1 < t) (ht₂ : t < 2) (C₁ C₂ : ℝ≥0∞)
    (hweak : ∀ l > 0,
      ν {y | l < g y} * ENNReal.ofReal (l ^ (t - 1)) ≤
        C₁ * (∫⁻ x, bandHigh t f l x ∂μ) + C₂ * (∫⁻ x, bandLow t f l x ∂μ)) :
    (∫⁻ y, ENNReal.ofReal (g y ^ t) ∂ν) ≤
      (ENNReal.ofReal t * (C₁ * ENNReal.ofReal (1 / (t - 1)) +
        C₂ * ENNReal.ofReal (1 / (2 - t)))) * (∫⁻ x, ENNReal.ofReal (f x ^ t) ∂μ) := by
  have ht : 0 < t := by linarith
  rw [lintegral_rpow_eq_lintegral_meas_lt_mul ν (Eventually.of_forall hg₀) hg.aemeasurable ht]
  have h₁ : Measurable (fun l => C₁ * ∫⁻ x, bandHigh t f l x ∂μ) :=
    measurable_const.mul ((bandHigh_measurable hf t).lintegral_prod_right')
  have h₂ : Measurable (fun l => C₂ * ∫⁻ x, bandLow t f l x ∂μ) :=
    measurable_const.mul ((bandLow_measurable hf t).lintegral_prod_right')
  rw [mul_assoc]
  apply mul_le_mul' le_rfl
  refine (lintegral_mono_ae (g := fun l => C₁ * (∫⁻ x, bandHigh t f l x ∂μ) +
    C₂ * (∫⁻ x, bandLow t f l x ∂μ)) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with l hl
    exact hweak l hl
  · rw [lintegral_add_left h₁, lintegral_const_mul _ (bandHigh_measurable hf t).lintegral_prod_right',
      lintegral_const_mul _ (bandLow_measurable hf t).lintegral_prod_right',
      lintegral_bandHigh μ hf hf₀ ht₁, lintegral_bandLow μ hf hf₀ ht₁ ht₂,
      ← mul_assoc, ← mul_assoc, ← add_mul]

end ShowcaseProofs.D
