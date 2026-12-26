module

public import Lean_Code.ShowcaseProofs.D.RectangularBandSquare
public import Lean_Code.ShowcaseProofs.D.BandFiberBound
public import Lean_Code.ShowcaseProofs.D.BandProductSymbol

@[expose] public section

/-! Apply the product-square estimate to the actual dyadic bands. -/

noncomputable section
open MeasureTheory Finset
open scoped ENNReal FourierTransform SchwartzMap

namespace ShowcaseProofs.D

def bandAtomKernel (P : ℝ) (n j : ℤ) (φ : ℝ → ℂ) (x : ℝ) : ℂ :=
  (((2 : ℝ) ^ j : ℝ) : ℂ) * (𝓕⁻ (bandModulation (2 * Real.pi * (n : ℝ) / P) φ)) ((2 : ℝ) ^ j * x)

theorem bandAtomKernel_eq_single (P : ℝ) (n j : ℤ) (φ : ℝ → ℂ) :
    bandAtomKernel P n j φ = bandMultiplierKernel P n {j} (fun _ => 1) φ := by
  funext x
  simp [bandAtomKernel, bandMultiplierKernel, signedBandKernel]

theorem bandAtomKernel_regular (P : ℝ) (n j : ℤ) {φ : ℝ → ℂ} (hc : HasCompactSupport φ)
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) :
    Measurable (bandAtomKernel P n j φ) ∧ Integrable (bandAtomKernel P n j φ) ∧
      ∃ M : ℝ, ∀ x, ‖bandAtomKernel P n j φ x‖ ≤ M := by
  let m := bandMultiplierSchwartzSymbol P n {j} (fun _ => 1) hc hφ
  let Q : 𝓢(ℝ, ℂ) := 𝓕⁻ m
  have hQ : (Q : ℝ → ℂ) = bandAtomKernel P n j φ :=
    (bandMultiplierSchwartzSymbol_inverse P n {j} (fun _ => 1) hc hφ).trans
      (bandAtomKernel_eq_single P n j φ).symm
  rw [← hQ]
  exact ⟨Q.continuous.measurable, Q.integrable, ‖Q.toBoundedContinuousFunction‖,
    BoundedContinuousFunction.norm_coe_le_norm Q.toBoundedContinuousFunction⟩

theorem fourier_bandAtomKernel (P : ℝ) (n j : ℤ) {φ : ℝ → ℂ} (hc : HasCompactSupport φ)
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (ξ : ℝ) :
    𝓕 (bandAtomKernel P n j φ) ξ = φ ((2 : ℝ) ^ (-j) * ξ) *
      Complex.exp (((2 * Real.pi * (n : ℝ) * ((2 : ℝ) ^ (-j) * ξ) / P : ℝ) : ℂ) * Complex.I) := by
  let m := bandMultiplierSchwartzSymbol P n {j} (fun _ => 1) hc hφ
  have hQ : ((𝓕⁻ m : 𝓢(ℝ, ℂ)) : ℝ → ℂ) = bandAtomKernel P n j φ :=
    (bandMultiplierSchwartzSymbol_inverse P n {j} (fun _ => 1) hc hφ).trans
      (bandAtomKernel_eq_single P n j φ).symm
  rw [← hQ, ← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq,
    show (m : ℝ → ℂ) = _ from bandMultiplierSchwartzSymbol_coe P n {j} (fun _ => 1) hc hφ]
  simp [signedBandSymbol]

theorem fourier_bandProductAtoms {k : ℕ} (P : ℝ) (n j : Fin k → ℤ) (φ : Fin k → ℝ → ℂ)
    (hc : ∀ i, HasCompactSupport (φ i)) (hφ : ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (φ i))
    {f : BandEuclidean k → ℂ} (hf : Integrable f) (ξ : BandEuclidean k) :
    𝓕 (fun x : BandEuclidean k => bandProductConvolve (fun i => bandAtomKernel P (n i) (j i) (φ i))
        (f ∘ WithLp.toLp 2) x.ofLp) ξ =
      (∏ i, φ i ((2 : ℝ) ^ (-j i) * ξ i) *
        Complex.exp (((2 * Real.pi * (n i : ℝ) * ((2 : ℝ) ^ (-j i) * ξ i) / P : ℝ) : ℂ) * Complex.I)) *
        𝓕 f ξ := by
  rw [fourier_bandProductConvolve (fun i => (bandAtomKernel_regular P (n i) (j i) (hc i) (hφ i)).2.1) hf]
  simp_rw [fourier_bandAtomKernel P _ _ (hc _) (hφ _)]

theorem sum_signed_bandAtomKernel (P : ℝ) (n : ℤ) (J : Finset ℤ)
    (ω : J → Bool) (φ : ℝ → ℂ) (x : ℝ) :
    (∑ j : J, (boolSign ω j : ℂ) * bandAtomKernel P n (j : ℤ) φ x) =
      bandMultiplierKernel P n J (fun j => if hj : j ∈ J then boolSign ω ⟨j, hj⟩ else 0) φ x := by
  classical
  unfold bandMultiplierKernel signedBandKernel
  rw [J.sum_subtype (fun _ => Iff.rfl)]
  exact sum_congr rfl fun j _ => by simp [bandAtomKernel, j.property, mul_assoc]

theorem exists_rectangularBandSquareBound {k : ℕ} {P t : ℝ} (ht : 1 < t)
    (a b : Fin k → ℝ) (ha : ∀ i, 0 < a i) (hab : ∀ i, a i ≤ b i)
    (φ : Fin k → ℝ → ℂ) (hc : ∀ i, HasCompactSupport (φ i))
    (hφ : ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (φ i))
    (hv : ∀ i u, ¬ (a i ≤ |u| ∧ |u| ≤ b i) → φ i u = 0) :
    ∃ D : ℝ≥0∞, D < ⊤ ∧ ∀ (n : Fin k → ℤ) (J : Fin k → Finset ℤ)
      {f : BandCoordinates k → ℂ}, Measurable f → Integrable f → MemLp f (ENNReal.ofReal t) →
      eLpNorm (fun x => Real.sqrt (∑ j : (i : Fin k) → J i,
        ‖bandProductConvolve (fun i => bandAtomKernel P (n i) (j i : ℤ) (φ i)) f x‖ ^ 2))
        (ENNReal.ofReal t) volume ≤ D *
          (∏ i, ENNReal.ofReal ((1 + |(n i : ℝ)|) ^ (3 : ℕ))) * eLpNorm f (ENNReal.ofReal t) volume := by
  classical
  have ht' : 0 < t := zero_lt_one.trans ht
  choose C hC hs using fun i => exists_bandMultiplierFiberBound (P := P) (ha i) (hab i) ht
    (hc i) (hφ i) (hv i)
  let C₀ := (ENNReal.ofReal (4 * (3 : ℝ) ^ k * (2 : ℝ) ^ (t / 2))) ^ (1 / t)
  let D := C₀ * ∏ i, ENNReal.ofReal (C i)
  have hD : D < ⊤ := by
    dsimp [D, C₀]
    exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
      (ENNReal.prod_lt_top fun _ _ => ENNReal.ofReal_lt_top)
  refine ⟨D, hD, ?_⟩
  intro n J f hfm hf hft
  let K (i : Fin k) (j : J i) := bandAtomKernel P (n i) (j : ℤ) (φ i)
  have hreg (i : Fin k) (j : J i) := bandAtomKernel_regular P (n i) (j : ℤ) (hc i) (hφ i)
  choose M hM using fun i j => (hreg i j).2.2
  let A (i : Fin k) := (1 + |(n i : ℝ)|) ^ (3 : ℕ)
  let B (i : Fin k) := ENNReal.ofReal (C i * A i)
  have hb (i : Fin k) (ω : J i → Bool) {u : ℝ → ℂ} (hum : Measurable u) (hu : Integrable u)
      (hup : MemLp u (ENNReal.ofReal t)) :
      eLpNorm (bandConvolve (fun x => ∑ j : J i, (boolSign ω j : ℂ) * K i j x) u)
        (ENNReal.ofReal t) volume ≤ B i * eLpNorm u (ENNReal.ofReal t) volume := by
    let ε (j : ℤ) := if hj : j ∈ J i then boolSign ω ⟨j, hj⟩ else 0
    have he (j : ℤ) (hj : j ∈ J i) : |ε j| ≤ 1 := by
      simp only [ε, dite_eq_left hj, boolSign]
      split <;> norm_num
    have hk : (fun x => ∑ j : J i, (boolSign ω j : ℂ) * K i j x) =
        bandMultiplierKernel P (n i) (J i) ε (φ i) := funext
      (sum_signed_bandAtomKernel P (n i) (J i) ω (φ i))
    rw [hk]
    exact hs i (n i) (J i) ε he hu hum hup
  have h := eLpNorm_rectangularKernelSquare_le K (fun i j => (hreg i j).1)
    (fun i j => (hreg i j).2.1) M hM ht' B (fun _ => ENNReal.ofReal_lt_top) hb hfm hf hft
  refine h.trans_eq ?_
  simp only [D, C₀, B, A, ENNReal.ofReal_mul (hC _), prod_mul_distrib, mul_assoc]

end ShowcaseProofs.D
