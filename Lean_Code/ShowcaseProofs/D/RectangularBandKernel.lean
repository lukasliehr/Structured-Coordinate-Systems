module

public import Lean_Code.ShowcaseProofs.D.BandProductConvolution
public import Lean_Code.ShowcaseProofs.D.SignSquareFunction

@[expose] public section

/-! A rectangular sum with product signs is the convolution of the
product of the signed one-coordinate kernels. -/

noncomputable section
open MeasureTheory Finset
open scoped ENNReal

namespace ShowcaseProofs.D

def signedAxisKernel {k : ℕ} {I : Fin k → Type*} [∀ i, Fintype (I i)]
    (K : (i : Fin k) → I i → ℝ → ℂ) (ω : (i : Fin k) → I i → Bool)
    (i : Fin k) (x : ℝ) : ℂ :=
  ∑ j : I i, (boolSign (ω i) j : ℂ) * K i j x

theorem bandProductKernel_signed {k : ℕ} {I : Fin k → Type*} [∀ i, Fintype (I i)]
    (K : (i : Fin k) → I i → ℝ → ℂ) (ω : (i : Fin k) → I i → Bool)
    (x : BandCoordinates k) :
    bandProductKernel (signedAxisKernel K ω) x =
      rectangularSignedSum (fun j : (i : Fin k) → I i => bandProductKernel (fun i => K i (j i)) x) ω := by
  unfold bandProductKernel signedAxisKernel rectangularSignedSum
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro j _
  rw [prod_mul_distrib, mul_comm]

theorem bandProductConvolve_signed {k : ℕ} {I : Fin k → Type*} [∀ i, Fintype (I i)]
    (K : (i : Fin k) → I i → ℝ → ℂ) (ω : (i : Fin k) → I i → Bool)
    (hK : ∀ i j, Measurable (K i j)) (M : (i : Fin k) → I i → ℝ)
    (hM : ∀ i j x, ‖K i j x‖ ≤ M i j)
    {f : BandCoordinates k → ℂ} (hf : Integrable f) (x : BandCoordinates k) :
    bandProductConvolve (signedAxisKernel K ω) f x =
      rectangularSignedSum (fun j : (i : Fin k) → I i =>
        bandProductConvolve (fun i => K i (j i)) f x) ω := by
  let S (j : (i : Fin k) → I i) := ∏ i, (boolSign (ω i) (j i) : ℂ)
  have hi (j : (i : Fin k) → I i) :
      Integrable (fun y => bandProductKernel (fun i => K i (j i)) (x - y) * f y) :=
    hf.bdd_mul (((measurable_bandProductKernel (fun i => hK i (j i))).comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun _ => norm_bandProductKernel_le (fun i => hM i (j i)) _)
  calc
    _ = ∫ y, ∑ j : (i : Fin k) → I i,
        S j * (bandProductKernel (fun i => K i (j i)) (x - y) * f y) := by
      unfold bandProductConvolve
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun y => by
        change bandProductKernel (signedAxisKernel K ω) (x - y) * f y =
          ∑ j, S j * (bandProductKernel (fun i => K i (j i)) (x - y) * f y)
        rw [bandProductKernel_signed, rectangularSignedSum, sum_mul]
        apply sum_congr rfl
        intro j _
        dsimp only [S]
        ring
    _ = _ := by
      rw [integral_finsetSum univ (fun j _ => (hi j).const_mul (S j))]
      unfold rectangularSignedSum bandProductConvolve
      simp only [integral_const_mul, S, mul_comm]

end ShowcaseProofs.D
