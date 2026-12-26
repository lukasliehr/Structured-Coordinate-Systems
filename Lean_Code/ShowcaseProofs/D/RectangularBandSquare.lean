module

public import Lean_Code.ShowcaseProofs.D.BandProductEstimate
public import Lean_Code.ShowcaseProofs.D.RectangularBandKernel

@[expose] public section

/-! The rectangular square-function estimate for convolution by the
separated band kernels. -/

noncomputable section
open MeasureTheory Finset
open scoped ENNReal

namespace ShowcaseProofs.D

theorem eLpNorm_rectangularKernelSquare_le {k : ℕ} {I : Fin k → Type*}
    [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] (K : (i : Fin k) → I i → ℝ → ℂ)
    (hKm : ∀ i j, Measurable (K i j)) (hK : ∀ i j, Integrable (K i j))
    (M : (i : Fin k) → I i → ℝ) (hM : ∀ i j x, ‖K i j x‖ ≤ M i j)
    {t : ℝ} (ht : 0 < t) (C : Fin k → ℝ≥0∞) (hC : ∀ i, C i < ⊤)
    (h : ∀ i (ε : I i → Bool) {u : ℝ → ℂ}, Measurable u → Integrable u →
      MemLp u (ENNReal.ofReal t) →
        eLpNorm (bandConvolve (fun x => ∑ j : I i, (boolSign ε j : ℂ) * K i j x) u)
          (ENNReal.ofReal t) volume ≤ C i * eLpNorm u (ENNReal.ofReal t) volume)
    {f : BandCoordinates k → ℂ} (hf : Measurable f) (hf₁ : Integrable f)
    (hft : MemLp f (ENNReal.ofReal t)) :
    eLpNorm (fun x => Real.sqrt (∑ j : (i : Fin k) → I i,
      ‖bandProductConvolve (fun i => K i (j i)) f x‖ ^ 2)) (ENNReal.ofReal t) volume ≤
      (ENNReal.ofReal (4 * (3 : ℝ) ^ k * (2 : ℝ) ^ (t / 2))) ^ (1 / t) *
        ((∏ i, C i) * eLpNorm f (ENNReal.ofReal t) volume) := by
  let F (j : (i : Fin k) → I i) := bandProductConvolve (fun i => K i (j i)) f
  have hF (j : (i : Fin k) → I i) : Measurable (F j) :=
    measurable_bandProductConvolve (fun i => hKm i (j i)) hf
  refine eLpNorm_rectangular_squareFunction_le volume F hF ht _ ?_
  intro ω
  have he : (fun x => rectangularSignedSum (fun j => F j x) ω) =
      bandProductConvolve (signedAxisKernel K ω) f := by
    funext x
    exact (bandProductConvolve_signed K ω hKm M hM hf₁ x).symm
  rw [he]
  have hsm (i : Fin k) : Measurable (signedAxisKernel K ω i) :=
    Finset.measurable_sum _ fun j _ => measurable_const.mul (hKm i j)
  have hsi (i : Fin k) : Integrable (signedAxisKernel K ω i) :=
    integrable_finsetSum _ fun j _ => (hK i j).const_mul _
  let S (i : Fin k) := ∑ j : I i, M i j
  have hS (i : Fin k) (x : ℝ) : ‖signedAxisKernel K ω i x‖ ≤ S i := by
    unfold signedAxisKernel
    refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
    have he' : ‖(boolSign (ω i) j : ℂ)‖ = 1 := by
      simp only [Complex.norm_real, Real.norm_eq_abs, boolSign]
      split <;> norm_num
    rw [norm_mul, he', one_mul]
    exact hM i j x
  exact eLpNorm_bandProductConvolve_le (signedAxisKernel K ω) hsm hsi S hS ht C hC
    (fun i => h i (ω i)) hf hf₁ hft

end ShowcaseProofs.D
