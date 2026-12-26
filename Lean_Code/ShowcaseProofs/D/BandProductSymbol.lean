module

public import Lean_Code.ShowcaseProofs.D.BandProductConvolution
public import Lean_Code.ShowcaseProofs.D.ProductFourier
public import Mathlib.Analysis.Fourier.Convolution

@[expose] public section

/-! Identify separated convolutions with their Euclidean Fourier multipliers. -/

noncomputable section
open MeasureTheory
open scoped FourierTransform Convolution

namespace ShowcaseProofs.D

theorem fourier_bandProductConvolve {k : ℕ} {K : Fin k → ℝ → ℂ}
    (hK : ∀ i, Integrable (K i)) {f : BandEuclidean k → ℂ} (hf : Integrable f)
    (ξ : BandEuclidean k) :
    𝓕 (fun x : BandEuclidean k => bandProductConvolve K (f ∘ WithLp.toLp 2) x.ofLp) ξ =
      (∏ i, 𝓕 (K i) (ξ i)) * 𝓕 f ξ := by
  let e := MeasurableEquiv.toLp 2 (BandCoordinates k)
  have he : MeasurePreserving e := PiLp.volume_preserving_toLp (Fin k)
  let H := fun x : BandEuclidean k => bandProductKernel K x.ofLp
  have hH : Integrable H := he.symm.integrable_comp_of_integrable (integrable_bandProductKernel hK)
  have hG : (fun x : BandEuclidean k => bandProductConvolve K (f ∘ WithLp.toLp 2) x.ofLp) =
      f ⋆[ContinuousLinearMap.mul ℂ ℂ] H := by
    funext x
    rw [convolution_def]
    unfold bandProductConvolve
    let g (v : BandEuclidean k) := f v * H (x - v)
    change (∫ y, bandProductKernel K (x.ofLp - y) * f (e y)) = ∫ v, g v
    rw [← he.integral_comp' (f := e)]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun y => by
      change bandProductKernel K (x.ofLp - y) * f (e y) =
        f (e y) * bandProductKernel K (x.ofLp - y)
      exact mul_comm _ _
  rw [hG, Real.fourier_mul_convolution_eq hf hH, mul_comm]
  rw [show 𝓕 H ξ = ∏ i, 𝓕 (K i) (ξ i) from fourier_separatedFactors K ξ]

end ShowcaseProofs.D
