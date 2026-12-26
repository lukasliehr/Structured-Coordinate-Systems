module

public import Lean_Code.ShowcaseProofs.D.BandProductConvolution

@[expose] public section

/-! Product convolution inherits the product of its one-dimensional bounds. -/

noncomputable section
open MeasureTheory Finset Filter
open scoped ENNReal

namespace ShowcaseProofs.D

set_option maxHeartbeats 1000000 in
theorem eLpNorm_bandProductConvolve_le {k : ℕ} (K : Fin k → ℝ → ℂ)
    (hKm : ∀ i, Measurable (K i)) (hK : ∀ i, Integrable (K i))
    (M : Fin k → ℝ) (hM : ∀ i x, ‖K i x‖ ≤ M i) {t : ℝ} (ht : 0 < t)
    (C : Fin k → ℝ≥0∞) (hC : ∀ i, C i < ⊤)
    (h : ∀ i {u : ℝ → ℂ}, Measurable u → Integrable u → MemLp u (ENNReal.ofReal t) →
      eLpNorm (bandConvolve (K i) u) (ENNReal.ofReal t) volume ≤ C i * eLpNorm u (ENNReal.ofReal t) volume)
    {f : BandCoordinates k → ℂ} (hf : Measurable f) (hf₁ : Integrable f)
    (hft : MemLp f (ENNReal.ofReal t)) :
    eLpNorm (bandProductConvolve K f) (ENNReal.ofReal t) volume ≤
      (∏ i, C i) * eLpNorm f (ENNReal.ofReal t) volume := by
  induction k with
  | zero =>
    have he : bandProductConvolve K f = f := by
      funext x
      rw [bandProductConvolve]
      rw [Measure.volume_pi_eq_dirac (0 : BandCoordinates 0)]
      simp only [bandProductKernel, univ_eq_empty, prod_empty, one_mul]
      rw [integral_dirac]
      rw [Subsingleton.elim (0 : BandCoordinates 0) x]
    simp [he]
  | succ k ih =>
    let A := BandCoordinates k
    let μ : Measure A := volume
    let ν : Measure ℝ := volume
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0).symm
    have he : MeasurePreserving e (ν.prod μ) volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0).symm
    have heval (x : ℝ × A) : e x = Fin.cons x.1 x.2 := by
      rw [show e x = (0 : Fin (k + 1)).insertNth x.1 x.2 from rfl, Fin.insertNth_zero']
    let F := f ∘ e
    have hF := hf.comp e.measurable
    have hF₁ := he.integrable_comp_of_integrable hf₁
    have hFt := hft.comp_measurePreserving he
    let L (i : Fin k) := K i.succ
    let v := bandProductConvolveOnTail L F
    have hvm : Measurable v := measurable_bandProductConvolveOnTail (fun i => hKm i.succ) hF
    have hv₁ : Integrable v (ν.prod μ) :=
      integrable_bandProductConvolveOnTail (fun i => hKm i.succ) (fun i => hK i.succ) hF hF₁
    let D := ∏ i : Fin k, C i.succ
    have hD : D < ⊤ := ENNReal.prod_lt_top fun i _ => hC i.succ
    have htail : eLpNorm v (ENNReal.ofReal t) (ν.prod μ) ≤
        D * eLpNorm F (ENNReal.ofReal t) (ν.prod μ) := by
      have hs : MeasurePreserving Prod.swap (μ.prod ν) (ν.prod μ) := Measure.measurePreserving_swap
      rw [← eLpNorm_comp_measurePreserving hvm.aestronglyMeasurable hs,
        ← eLpNorm_comp_measurePreserving hF.aestronglyMeasurable hs]
      refine eLpNorm_productFiber_le_ae μ ν (hF.comp measurable_swap)
        (hvm.comp measurable_swap) ht D ?_
      filter_upwards [ae_integrable_memLp_productFiber μ ν (hF.comp measurable_swap)
        (hs.integrable_comp_of_integrable hF₁) ht (hFt.comp_measurePreserving hs)] with y hy
      have hFy : Measurable (fun x : A => F (y, x)) := hF.comp (measurable_const.prodMk measurable_id)
      have hi := ih (f := fun x : BandCoordinates k => F (y, x))
        L (fun i => hKm i.succ) (fun i => hK i.succ) (fun i => M i.succ)
        (fun i => hM i.succ) (fun i => C i.succ) (fun i => hC i.succ)
        (fun i => h i.succ) hFy hy.1 hy.2
      change eLpNorm (bandProductConvolve L (fun x => F (y, x))) (ENNReal.ofReal t) μ ≤
        D * eLpNorm (fun x => F (y, x)) (ENNReal.ofReal t) μ
      exact hi
    have hvt : MemLp v (ENNReal.ofReal t) (ν.prod μ) :=
      htail.trans_lt (ENNReal.mul_lt_top hD hFt.eLpNorm_lt_top)
    have hsplit : bandProductConvolve K f ∘ e = bandConvolveOnFirst (K 0) v := by
      funext x
      rw [Function.comp_apply, heval, bandProductConvolve_cons hKm hM hf₁]
      simp only [bandConvolveOnFirst, v, bandProductConvolveOnTail, F, Function.comp_apply, heval, L]
    have hgm : Measurable (bandProductConvolve K f) := measurable_bandProductConvolve hKm hf
    rw [← eLpNorm_comp_measurePreserving hgm.aestronglyMeasurable he, hsplit,
      ← eLpNorm_comp_measurePreserving hf.aestronglyMeasurable he, Fin.prod_univ_succ, mul_assoc]
    exact (eLpNorm_bandConvolveOnFirst_le μ (hKm 0) hvm hv₁ ht hvt (C 0) (h 0)).trans
      (mul_le_mul' le_rfl htail)

end ShowcaseProofs.D
