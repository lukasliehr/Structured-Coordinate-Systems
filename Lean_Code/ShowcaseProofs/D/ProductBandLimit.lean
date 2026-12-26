module

public import Lean_Code.ShowcaseProofs.D.DyadicFrequencyPartition
public import Lean_Code.ShowcaseProofs.D.ProductFourier
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-! Rectangular dyadic windows converge to one off the coordinate
hyperplanes, so the frequency pairing converges by domination. -/

noncomputable section
open MeasureTheory Finset Filter
open scoped Topology

namespace ShowcaseProofs.D

def symmetricBandIndices (N : ℕ) : Finset ℤ :=
  (range (2 * N + 1)).image (fun r : ℕ => (r : ℤ) - N)

theorem dyadicAnnular_sum_indices_eq (N : ℕ) (u : ℝ) :
    (∑ j ∈ symmetricBandIndices N, dyadicAnnular ((2 : ℝ) ^ (-j) * u)) =
      ∑ k ∈ range (2 * N + 1), dyadicAnnular ((2 : ℝ) ^ ((N : ℤ) - k) * u) := by
  rw [symmetricBandIndices, sum_image (by
    intro a _ b _ hab
    change (a : ℤ) - N = (b : ℤ) - N at hab
    omega)]
  apply sum_congr rfl
  intro i _
  rw [neg_sub]

def productBandWindow {k : ℕ} (N : ℕ) (x : BandEuclidean k) : ℝ :=
  ∏ i, ∑ j ∈ symmetricBandIndices N, dyadicAnnular ((2 : ℝ) ^ (-j) * x i)

theorem productBandWindow_bounds {k : ℕ} (N : ℕ) (x : BandEuclidean k) :
    0 ≤ productBandWindow N x ∧ productBandWindow N x ≤ 1 := by
  have h (i : Fin k) := dyadicAnnular_sum_bounds N (x i)
  simp_rw [productBandWindow, dyadicAnnular_sum_indices_eq]
  exact ⟨prod_nonneg fun i _ => (h i).1, prod_le_one₀ (fun i _ => (h i).1) (fun i _ => (h i).2)⟩

theorem productBandWindow_eventually_one {k : ℕ} {x : BandEuclidean k} (hx : ∀ i, x i ≠ 0) :
    ∀ᶠ N : ℕ in atTop, productBandWindow N x = 1 := by
  have hall : ∀ᶠ N : ℕ in atTop, ∀ i : Fin k,
      (∑ j ∈ symmetricBandIndices N, dyadicAnnular ((2 : ℝ) ^ (-j) * x i)) = 1 :=
    eventually_all.mpr fun i => by
      simpa only [dyadicAnnular_sum_indices_eq] using dyadicAnnular_sum_eventually_one (hx i)
  filter_upwards [hall] with N hN
  simp only [productBandWindow, hN, prod_const_one]

theorem ae_bandCoordinates_ne_zero (k : ℕ) :
    ∀ᵐ x : BandEuclidean k ∂volume, ∀ i, x i ≠ 0 := by
  apply ae_all_iff.mpr
  intro i
  have hi : ∀ᵐ y : Fin k → ℝ ∂volume, y i ≠ 0 :=
    Measure.ae_eval_ne (fun _ => (volume : Measure ℝ)) i (0 : ℝ)
  exact (PiLp.volume_preserving_ofLp (Fin k)).quasiMeasurePreserving.ae hi

theorem measurable_productBandWindow {k : ℕ} (N : ℕ) :
    Measurable (productBandWindow (k := k) N) :=
  measurable_prod _ fun i _ => measurable_sum _ fun j _ =>
    dyadicAnnular_contDiff.continuous.measurable.comp
      (measurable_const.mul (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable)

theorem tendsto_integral_productBandWindow {k : ℕ} {v : BandEuclidean k → ℂ}
    (hv : Integrable v) :
    Tendsto (fun N => ∫ x, ((productBandWindow N x : ℝ) : ℂ) * v x) atTop (𝓝 (∫ x, v x)) := by
  refine tendsto_integral_of_dominated_convergence (fun x => ‖v x‖)
    (fun N => (Complex.continuous_ofReal.measurable.comp (measurable_productBandWindow N)).aestronglyMeasurable.mul hv.aestronglyMeasurable) hv.norm
    (fun N => Eventually.of_forall fun x => ?_) ?_
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (productBandWindow_bounds N x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (productBandWindow_bounds N x).2
  · filter_upwards [ae_bandCoordinates_ne_zero k] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [productBandWindow_eventually_one hx] with N hN
    simp [hN]

end ShowcaseProofs.D
