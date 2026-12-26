module

public import Lean_Code.ShowcaseProofs.D.ProductFourier
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

@[expose] public section

/-! Repeated integration by parts in each coordinate of a localized symbol. -/

noncomputable section
open MeasureTheory Finset
open scoped FourierTransform SchwartzMap LineDeriv RealInnerProductSpace

namespace ShowcaseProofs.D

def bandLineDerivatives {k : ℕ} (I : List (Fin k)) (g : 𝓢(BandEuclidean k, ℂ)) :
    𝓢(BandEuclidean k, ℂ) :=
  I.foldr (fun i v => ∂_{EuclideanSpace.single i (1 : ℝ)} v) g

def bandLineFactor {k : ℕ} (ξ : BandEuclidean k) (i : Fin k) : ℂ :=
  2 * (Real.pi : ℂ) * Complex.I * (ξ i : ℂ)

theorem fourier_bandLineDerivatives {k : ℕ} (I : List (Fin k)) (g : 𝓢(BandEuclidean k, ℂ))
    (ξ : BandEuclidean k) :
    (𝓕 (bandLineDerivatives I g)) ξ =
      (I.map (bandLineFactor ξ)).prod * (𝓕 g) ξ := by
  induction I with
  | nil => simp [bandLineDerivatives]
  | cons i rest ih =>
    have hgrowth : (fun z : BandEuclidean k => ⟪z, EuclideanSpace.single i (1 : ℝ)⟫).HasTemperateGrowth :=
      ((innerSL ℝ).flip (EuclideanSpace.single i 1)).hasTemperateGrowth
    change (𝓕 (∂_{EuclideanSpace.single i (1 : ℝ)} (bandLineDerivatives rest g) :
      𝓢(BandEuclidean k, ℂ))) ξ = _
    rw [SchwartzMap.fourier_lineDerivOp_eq, smul_apply, SchwartzMap.smulLeftCLM_apply_apply hgrowth,
      EuclideanSpace.inner_single_right, conj_trivial, one_mul, ih]
    simp only [bandLineFactor, List.map_cons, List.prod_cons, smul_eq_mul, Complex.real_smul, mul_assoc]

def bandDerivativeList {k : ℕ} (r : Fin k → ℕ) : List (Fin k) :=
  (List.finRange k).flatMap (fun i => List.replicate (r i) i)

/-- The ordinary derivative counts are the exponents of the Fourier factors. -/
theorem fourier_bandDerivativeList {k : ℕ} (r : Fin k → ℕ) (g : 𝓢(BandEuclidean k, ℂ))
    (ξ : BandEuclidean k) :
    (𝓕 (bandLineDerivatives (bandDerivativeList r) g)) ξ =
      (∏ i, bandLineFactor ξ i ^ r i) * (𝓕 g) ξ := by
  rw [fourier_bandLineDerivatives]
  congr 1
  have hflat (I : List (Fin k)) :
      ((I.flatMap fun i => List.replicate (r i) (bandLineFactor ξ i))).prod =
        (I.map fun i => bandLineFactor ξ i ^ r i).prod := by
    induction I with
    | nil => rfl
    | cons i rest ih => simp [List.prod_append, ih, List.prod_replicate]
  simp only [bandDerivativeList, List.map_flatMap, List.map_replicate, hflat]
  have hp (k : ℕ) (F : Fin k → ℂ) : ((List.finRange k).map F).prod = ∏ i, F i := by
    induction k with
    | zero => simp
    | succ k ih => rw [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map,
        ih, Fin.prod_univ_succ]; rfl
  exact hp _ _

theorem bandFourier_weighted_le_integral {k : ℕ} (r : Fin k → ℕ) (g : 𝓢(BandEuclidean k, ℂ))
    (ξ : BandEuclidean k) :
    (∏ i, (2 * Real.pi * |ξ i|) ^ r i) * ‖(𝓕 g) ξ‖ ≤
      ∫ x, ‖bandLineDerivatives (bandDerivativeList r) g x‖ := by
  have h : ‖(𝓕 (bandLineDerivatives (bandDerivativeList r) g)) ξ‖ ≤
      ∫ x, ‖bandLineDerivatives (bandDerivativeList r) g x‖ := by
    rw [SchwartzMap.fourier_coe]
    exact VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _
  rw [fourier_bandDerivativeList, norm_mul, norm_prod] at h
  simpa only [bandLineFactor, norm_pow, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_eq_abs, Complex.norm_I, mul_one, abs_of_pos Real.pi_pos] using h

theorem tsupport_bandLineDerivatives_subset {k : ℕ} (I : List (Fin k)) (g : 𝓢(BandEuclidean k, ℂ)) :
    tsupport (bandLineDerivatives I g : BandEuclidean k → ℂ) ⊆ tsupport (g : BandEuclidean k → ℂ) := by
  induction I with
  | nil => exact Set.Subset.rfl
  | cons i rest ih =>
    exact (SchwartzMap.tsupport_lineDerivOp_subset (EuclideanSpace.single i (1 : ℝ))
      (bandLineDerivatives rest g)).trans ih

end ShowcaseProofs.D
