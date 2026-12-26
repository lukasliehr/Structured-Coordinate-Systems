module

public import Lean_Code.ShowcaseProofs.D.ProductMultiplierBandPair
public import Lean_Code.ShowcaseProofs.D.ProductBandIntegratedExpansion

@[expose] public section

/-! The sum over a rectangle of the fixed Fourier-index pairings has a
summable majorant independent of the rectangle. -/

noncomputable section
open MeasureTheory Finset
open scoped ENNReal FourierTransform SchwartzMap ComplexConjugate

namespace ShowcaseProofs.D

def productBandPairingAt {k : ℕ} (P : ℝ) (m : 𝓢(BandEuclidean k, ℂ))
    (J : Fin k → Finset ℤ) (f g : 𝓢(BandEuclidean k, ℂ)) (n : Fin k → ℤ) : ℂ :=
  ∑ j : (i : Fin k) → J i, localizedBandFourierCoeff m (fun i => (j i : ℤ)) P n *
    ∫ ξ, productBandAtomSymbol P n (fun i => (j i : ℤ)) productBandCutoff ξ *
      ((𝓕 f) ξ * conj ((𝓕 g) ξ))

theorem exists_productBandPairingAt_bound (k : ℕ) {P p q : ℝ} (hP : 8 < P)
    (hpq : p.HolderConjugate q) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (m : 𝓢(BandEuclidean k, ℂ)) {B : ℝ}, 0 ≤ B →
      bandMixedDerivativeBound m B → ∀ (J : Fin k → Finset ℤ) (f g : 𝓢(BandEuclidean k, ℂ))
      (n : Fin k → ℤ),
        ‖productBandPairingAt P m J f g n‖ ≤
          (M * B * lpNorm f (ENNReal.ofReal p) volume * lpNorm g (ENNReal.ofReal q) volume) *
          ∏ i, bandDecayWeight 5 (n i) := by
  obtain ⟨C, hC, hcoeff⟩ := localizedBandFourierCoeff_bound (by linarith : 0 < P) k
  obtain ⟨D, hD, hsq⟩ := exists_euclideanBandSquareBound (P := P) (k := k) hpq.lt
    (fun _ => 1 / 4) (fun _ => 4) (fun _ => by norm_num) (fun _ => by norm_num)
    (fun _ => productBandCutoffComplex) (fun _ => productBandCutoffComplex_support)
    (fun _ => productBandCutoffComplex_smooth) (fun _ => productBandCutoffComplex_vanishes)
  obtain ⟨E, hE, hsq'⟩ := exists_euclideanBandSquareBound (P := P) (k := k) hpq.symm.lt
    (fun _ => 1 / 8) (fun _ => 8) (fun _ => by norm_num) (fun _ => by norm_num)
    (fun _ => productBandLargerCutoffComplex) (fun _ => productBandLargerCutoffComplex_support)
    (fun _ => productBandLargerCutoffComplex_smooth) (fun _ => productBandLargerCutoffComplex_vanishes)
  refine ⟨C * D * E, by positivity, ?_⟩
  intro m B hB hm J f g n
  let u (j : (i : Fin k) → J i) := euclideanBandAtom P n (fun i => (j i : ℤ))
    (fun _ => productBandCutoffComplex) f
  let v (j : (i : Fin k) → J i) := euclideanBandAtom P 0 (fun i => (j i : ℤ))
    (fun _ => productBandLargerCutoffComplex) g
  let c (j : (i : Fin k) → J i) := localizedBandFourierCoeff m (fun i => (j i : ℤ)) P n
  let G₀ := ∏ i, (1 + |(n i : ℝ)|) ^ (3 : ℕ)
  let W := ∏ i, bandDecayWeight 8 (n i)
  have hG : 0 ≤ G₀ := prod_nonneg fun _ _ => by positivity
  have hDN : 0 ≤ D * G₀ * lpNorm f (ENNReal.ofReal p) volume :=
    mul_nonneg (mul_nonneg hD hG) lpNorm_nonneg
  have hW : 0 ≤ W := prod_nonneg fun _ _ => bandDecayWeight_nonneg _ _
  have hcu (j : (i : Fin k) → J i) : ‖c j‖ ≤ C * B * W := hcoeff m hB hm _ _
  have huv (j : (i : Fin k) → J i) : Integrable (fun x => u j x * conj (v j x)) := by
    have hu := (euclideanBandAtom_regular P n (fun i => (j i : ℤ)) (fun _ => productBandCutoffComplex)
      (fun _ => productBandCutoffComplex_support) (fun _ => productBandCutoffComplex_smooth)
      f.continuous.measurable f.integrable).2.2 (p := 2) (by norm_num)
    have hv := (euclideanBandAtom_regular P 0 (fun i => (j i : ℤ)) (fun _ => productBandLargerCutoffComplex)
      (fun _ => productBandLargerCutoffComplex_support) (fun _ => productBandLargerCutoffComplex_smooth)
      g.continuous.measurable g.integrable).2.2 (p := 2) (by norm_num)
    have hu₂ : MemLp (u j) 2 := by simpa only [ENNReal.ofReal_ofNat] using hu
    have hv₂ : MemLp (star (v j)) 2 := by simpa only [ENNReal.ofReal_ofNat] using hv.star
    exact hu₂.integrable_mul hv₂
  obtain ⟨hu, huN⟩ := hsq n J f.continuous.measurable f.integrable (f.memLp _ volume)
  obtain ⟨hv, hvN⟩ := hsq' 0 J g.continuous.measurable g.integrable (g.memLp _ volume)
  have hvN' : lpNorm (finiteBandSquare v) (ENNReal.ofReal q) volume ≤ E * lpNorm g (ENNReal.ofReal q) volume := by
    simpa only [Pi.zero_apply, Int.cast_zero, abs_zero, add_zero, one_pow, prod_const_one, mul_one] using hvN
  have he (j : (i : Fin k) → J i) :
      (∫ x, u j x * conj (v j x)) = ∫ ξ, productBandAtomSymbol P n (fun i => (j i : ℤ))
        productBandCutoff ξ * ((𝓕 f) ξ * conj ((𝓕 g) ξ)) := by
    simpa only [SchwartzMap.fourier_coe] using
      integral_bandAtomPairingWithCutoff P n (fun i => (j i : ℤ))
        f.integrable g.integrable f.continuous.measurable g.continuous.measurable
  rw [productBandPairingAt]
  simp_rw [← he]
  change ‖∑ j, c j * ∫ x, u j x * conj (v j x)‖ ≤ _
  calc
    _ ≤ C * B * W * (lpNorm (finiteBandSquare u) (ENNReal.ofReal p) volume *
        lpNorm (finiteBandSquare v) (ENNReal.ofReal q) volume) :=
      finiteBandPairing_le volume u v c huv (by positivity) hcu hpq hu hv
    _ ≤ C * B * W * ((D * G₀ * lpNorm f (ENNReal.ofReal p) volume) *
        (E * lpNorm g (ENNReal.ofReal q) volume)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul huN hvN' lpNorm_nonneg hDN) (by positivity)
    _ = _ := by
      rw [← productBandDecayWeight_mul_growth n]
      change _ = (C * D * E * B * lpNorm f (ENNReal.ofReal p) volume *
        lpNorm g (ENNReal.ofReal q) volume) * (W * G₀)
      ring

end ShowcaseProofs.D
