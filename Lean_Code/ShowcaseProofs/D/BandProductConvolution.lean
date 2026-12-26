module

public import Lean_Code.ShowcaseProofs.D.BandAxisConvolution

@[expose] public section

/-! The convolution by a separated kernel splits into its coordinate integrals. -/

noncomputable section
open MeasureTheory Finset
open scoped ENNReal Convolution

namespace ShowcaseProofs.D

def bandProductKernel {k : ℕ} (K : Fin k → ℝ → ℂ) (x : BandCoordinates k) : ℂ :=
  ∏ i, K i (x i)

def bandProductConvolve {k : ℕ} (K : Fin k → ℝ → ℂ)
    (f : BandCoordinates k → ℂ) (x : BandCoordinates k) : ℂ :=
  ∫ y, bandProductKernel K (x - y) * f y

theorem integrable_bandProductKernel {k : ℕ} {K : Fin k → ℝ → ℂ} (hK : ∀ i, Integrable (K i)) :
    Integrable (bandProductKernel K) :=
  Integrable.fintype_prod hK

theorem measurable_bandProductKernel {k : ℕ} {K : Fin k → ℝ → ℂ} (hK : ∀ i, Measurable (K i)) :
    Measurable (bandProductKernel K) :=
  Finset.measurable_prod _ fun i _ => (hK i).comp (measurable_pi_apply i)

theorem norm_bandProductKernel_le {k : ℕ} {K : Fin k → ℝ → ℂ} {M : Fin k → ℝ}
    (hM : ∀ i x, ‖K i x‖ ≤ M i) (x : BandCoordinates k) :
    ‖bandProductKernel K x‖ ≤ ∏ i, M i := by
  unfold bandProductKernel
  rw [norm_prod]
  exact prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => hM _ _)

theorem measurable_bandProductConvolve {k : ℕ} {K : Fin k → ℝ → ℂ}
    (hK : ∀ i, Measurable (K i)) {f : BandCoordinates k → ℂ} (hf : Measurable f) :
    Measurable (bandProductConvolve K f) := by
  have h : Measurable (fun z : BandCoordinates k × BandCoordinates k =>
      bandProductKernel K (z.1 - z.2) * f z.2) :=
    ((measurable_bandProductKernel hK).comp (measurable_fst.sub measurable_snd)).mul
      (hf.comp measurable_snd)
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem integrable_bandProductConvolve {k : ℕ} {K : Fin k → ℝ → ℂ} (hK : ∀ i, Integrable (K i))
    {f : BandCoordinates k → ℂ} (hf : Integrable f) : Integrable (bandProductConvolve K f) := by
  have he : bandProductConvolve K f = (f ⋆[ContinuousLinearMap.mul ℂ ℂ] bandProductKernel K) := by
    funext x
    simp [bandProductConvolve, convolution_def, mul_comm]
  rw [he]
  exact hf.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) (integrable_bandProductKernel hK)

theorem integral_norm_bandProductConvolve_le {k : ℕ} {K : Fin k → ℝ → ℂ}
    (hK : ∀ i, Integrable (K i)) {f : BandCoordinates k → ℂ} (hf : Integrable f) :
    (∫ x, ‖bandProductConvolve K f x‖) ≤
      (∫ y, ‖bandProductKernel K y‖) * (∫ y, ‖f y‖) := by
  let h := (fun y => ‖f y‖) ⋆[ContinuousLinearMap.mul ℝ ℝ] (fun y => ‖bandProductKernel K y‖)
  have hk := (integrable_bandProductKernel hK).norm
  have hi : Integrable h := hf.norm.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hk
  refine (integral_mono (integrable_bandProductConvolve hK hf).norm hi fun x => ?_).trans_eq ?_
  · simpa only [h, bandProductConvolve, convolution_def, ContinuousLinearMap.mul_apply', norm_mul,
      mul_comm] using norm_integral_le_integral_norm (fun y => bandProductKernel K (x - y) * f y)
  · dsimp only [h]
    rw [integral_convolution (ContinuousLinearMap.mul ℝ ℝ) hf.norm hk,
      ContinuousLinearMap.mul_apply', mul_comm]

/-- Apply the tail operator, holding the first coordinate fixed. -/
def bandProductConvolveOnTail {k : ℕ} (K : Fin k → ℝ → ℂ)
    (f : ℝ × BandCoordinates k → ℂ) (x : ℝ × BandCoordinates k) : ℂ :=
  bandProductConvolve K (fun y => f (x.1, y)) x.2

theorem measurable_bandProductConvolveOnTail {k : ℕ} {K : Fin k → ℝ → ℂ}
    (hK : ∀ i, Measurable (K i)) {f : ℝ × BandCoordinates k → ℂ} (hf : Measurable f) :
    Measurable (bandProductConvolveOnTail K f) := by
  have h : Measurable (fun z : (ℝ × BandCoordinates k) × BandCoordinates k =>
      bandProductKernel K (z.1.2 - z.2) * f (z.1.1, z.2)) :=
    ((measurable_bandProductKernel hK).comp ((measurable_snd.comp measurable_fst).sub measurable_snd)).mul
      (hf.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem integrable_bandProductConvolveOnTail {k : ℕ} {K : Fin k → ℝ → ℂ}
    (hKm : ∀ i, Measurable (K i)) (hK : ∀ i, Integrable (K i)) {f : ℝ × BandCoordinates k → ℂ}
    (hfm : Measurable f) (hf : Integrable f) : Integrable (bandProductConvolveOnTail K f) := by
  let g := bandProductConvolveOnTail K f
  have hgm : Measurable g := measurable_bandProductConvolveOnTail hKm hfm
  change Integrable g (volume.prod volume)
  apply (integrable_prod_iff hgm.aestronglyMeasurable).mpr
  refine ⟨hf.prod_right_ae.mono (fun y hy => integrable_bandProductConvolve hK hy), ?_⟩
  refine (hf.integral_norm_prod_left.const_mul (∫ y, ‖bandProductKernel K y‖)).mono'
    (hgm.norm.stronglyMeasurable.integral_prod_right' (ν := volume)).aestronglyMeasurable ?_
  filter_upwards [hf.prod_right_ae] with z hz
  rw [Real.norm_of_nonneg (integral_nonneg fun x => norm_nonneg (g (z, x)))]
  exact integral_norm_bandProductConvolve_le hK hz

/-- Fubini splits off the first coordinate of the separated convolution. -/
theorem bandProductConvolve_cons {k : ℕ} {K : Fin (k + 1) → ℝ → ℂ}
    (hK : ∀ i, Measurable (K i)) {M : Fin (k + 1) → ℝ} (hM : ∀ i x, ‖K i x‖ ≤ M i)
    {f : BandCoordinates (k + 1) → ℂ} (hf : Integrable f) (a : ℝ) (b : BandCoordinates k) :
    bandProductConvolve K f (Fin.cons a b) =
      bandConvolve (K 0) (fun z => bandProductConvolve (fun i => K i.succ)
        (fun w => f (Fin.cons z w)) b) a := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0).symm
  have he : MeasurePreserving e :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0).symm
  let F (y : BandCoordinates (k + 1)) := bandProductKernel K (Fin.cons a b - y) * f y
  have hi : Integrable F := hf.bdd_mul
    (((measurable_bandProductKernel hK).comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun _ => norm_bandProductKernel_le hM _)
  have hib := he.integrable_comp_of_integrable hi
  change (∫ y, F y) = _
  rw [← he.integral_comp', Measure.volume_eq_prod]
  change (∫ y, (F ∘ e) y ∂(volume.prod volume)) = _
  rw [integral_prod _ hib]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => by
    have hx (w : BandCoordinates k) : e (z, w) = Fin.cons z w := by
      rw [show e (z, w) = (0 : Fin (k + 1)).insertNth z w from rfl, Fin.insertNth_zero']
    simp only [Function.comp_apply, F, hx, bandProductKernel, Fin.prod_univ_succ, Pi.sub_apply,
      Fin.cons_zero, Fin.cons_succ, bandProductConvolve, mul_assoc, integral_const_mul]

end ShowcaseProofs.D
