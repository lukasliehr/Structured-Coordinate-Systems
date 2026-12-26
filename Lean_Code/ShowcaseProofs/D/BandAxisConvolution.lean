module

public import Lean_Code.ShowcaseProofs.D.BandTensorNorm
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section

/-! Coordinate convolutions and their iterated product estimate. -/

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace ShowcaseProofs.D

abbrev BandCoordinates (k : ℕ) := Fin k → ℝ

def bandAxisConvolve {k : ℕ} (i : Fin (k + 1)) (K : ℝ → ℂ)
    (f : BandCoordinates (k + 1) → ℂ) : BandCoordinates (k + 1) → ℂ :=
  let e := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i
  bandConvolveOnFirst K (f ∘ e.symm) ∘ e

private theorem measurePreserving_bandAxis {k : ℕ} (i : Fin (k + 1)) :
    MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i)
      volume (volume.prod (volume : Measure (BandCoordinates k))) :=
  volume_preserving_piFinSuccAbove (fun _ => ℝ) i

theorem measurable_bandAxisConvolve {k : ℕ} (i : Fin (k + 1)) {K : ℝ → ℂ}
    (hK : Measurable K) {f : BandCoordinates (k + 1) → ℂ} (hf : Measurable f) :
    Measurable (bandAxisConvolve i K f) :=
  let e := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i
  (measurable_bandConvolveOnFirst hK (hf.comp e.symm.measurable)).comp e.measurable

theorem integrable_bandAxisConvolve {k : ℕ} (i : Fin (k + 1)) {K : ℝ → ℂ}
    (hKm : Measurable K) (hK : Integrable K) {f : BandCoordinates (k + 1) → ℂ}
    (hfm : Measurable f) (hf : Integrable f) : Integrable (bandAxisConvolve i K f) :=
  (measurePreserving_bandAxis i).integrable_comp_of_integrable
    (integrable_bandConvolveOnFirst volume hKm hK
      (hfm.comp (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm.measurable)
      ((measurePreserving_bandAxis i).symm.integrable_comp_of_integrable hf))

theorem eLpNorm_bandAxisConvolve_le {k : ℕ} (i : Fin (k + 1)) {K : ℝ → ℂ} (hK : Measurable K)
    {f : BandCoordinates (k + 1) → ℂ} (hf : Measurable f) (hf₁ : Integrable f) {t : ℝ} (ht : 0 < t)
    (hft : MemLp f (ENNReal.ofReal t)) (C : ℝ≥0∞)
    (h : ∀ {u : ℝ → ℂ}, Measurable u → Integrable u → MemLp u (ENNReal.ofReal t) →
      eLpNorm (bandConvolve K u) (ENNReal.ofReal t) volume ≤ C * eLpNorm u (ENNReal.ofReal t) volume) :
    eLpNorm (bandAxisConvolve i K f) (ENNReal.ofReal t) volume ≤
      C * eLpNorm f (ENNReal.ofReal t) volume := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i
  let v := f ∘ e.symm
  have hv : Measurable v := hf.comp e.symm.measurable
  have he := measurePreserving_bandAxis i
  change eLpNorm (bandConvolveOnFirst K v ∘ e) (ENNReal.ofReal t) volume ≤ _
  rw [eLpNorm_comp_measurePreserving (measurable_bandConvolveOnFirst hK hv).aestronglyMeasurable he,
    ← eLpNorm_comp_measurePreserving hf.aestronglyMeasurable he.symm]
  exact eLpNorm_bandConvolveOnFirst_le volume hK hv (he.symm.integrable_comp_of_integrable hf₁)
    ht (hft.comp_measurePreserving he.symm) C h

def iteratedBandConvolution {k : ℕ} (K : Fin (k + 1) → ℝ → ℂ) :
    List (Fin (k + 1)) → (BandCoordinates (k + 1) → ℂ) → BandCoordinates (k + 1) → ℂ
  | [], f => f
  | i :: rest, f => bandAxisConvolve i (K i) (iteratedBandConvolution K rest f)

/-- Repeated Fubini multiplies the one-coordinate operator bounds. -/
theorem iteratedBandConvolution_estimate {k : ℕ} (K : Fin (k + 1) → ℝ → ℂ)
    (hKm : ∀ i, Measurable (K i)) (hK : ∀ i, Integrable (K i)) {t : ℝ} (ht : 0 < t)
    (C : Fin (k + 1) → ℝ≥0∞) (hC : ∀ i, C i < ⊤)
    (h : ∀ i {u : ℝ → ℂ}, Measurable u → Integrable u → MemLp u (ENNReal.ofReal t) →
      eLpNorm (bandConvolve (K i) u) (ENNReal.ofReal t) volume ≤ C i * eLpNorm u (ENNReal.ofReal t) volume)
    (I : List (Fin (k + 1))) {f : BandCoordinates (k + 1) → ℂ}
    (hf : Measurable f) (hf₁ : Integrable f) (hft : MemLp f (ENNReal.ofReal t)) :
    let g := iteratedBandConvolution K I f
    Measurable g ∧ Integrable g ∧ MemLp g (ENNReal.ofReal t) ∧
    eLpNorm g (ENNReal.ofReal t) volume ≤ (I.map C).prod * eLpNorm f (ENNReal.ofReal t) volume := by
  induction I with
  | nil => simp [iteratedBandConvolution, hf, hf₁, hft]
  | cons i rest ih =>
    let v := iteratedBandConvolution K rest f
    rcases ih with ⟨hvm, hv₁, hvt, hv⟩
    have hgm := measurable_bandAxisConvolve i (hKm i) hvm
    have hg := eLpNorm_bandAxisConvolve_le i (hKm i) hvm hv₁ ht hvt (C i) (h i)
    refine ⟨hgm, integrable_bandAxisConvolve i (hKm i) (hK i) hvm hv₁,
      hg.trans_lt (ENNReal.mul_lt_top (hC i) hvt.eLpNorm_lt_top), ?_⟩
    rw [iteratedBandConvolution, List.map_cons, List.prod_cons, mul_assoc]
    exact hg.trans (mul_le_mul' le_rfl hv)

end ShowcaseProofs.D
