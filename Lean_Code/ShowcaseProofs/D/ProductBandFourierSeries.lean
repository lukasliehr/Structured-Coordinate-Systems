module

public import Lean_Code.ShowcaseProofs.D.ProductBandLocalizedCoefficients
public import Lean_Code.ShowcaseProofs.D.TorusBoxFourier

@[expose] public section

/-! Absolute Fourier reconstruction of every localized frequency rectangle. -/

noncomputable section
open Set Finset
open scoped FourierTransform SchwartzMap

namespace ShowcaseProofs.D

def localizedBandTorus {k : ℕ} (m : 𝓢(BandEuclidean k, ℂ)) (j : Fin k → ℤ) {P : ℝ} (hP : 4 < P) :
    C(UnitAddTorus (Fin k), ℂ) :=
  scaledTorusBoxLift P
    ⟨localizedBandSchwartz m j, (localizedBandSchwartz m j).continuous⟩
    (by
      intro x hx
      simp only [not_forall, Set.mem_Ioo, not_and_or, not_lt] at hx
      obtain ⟨i, hi⟩ := hx
      change localizedBandSchwartz m j (P • WithLp.toLp 2 x) = 0
      rw [localizedBandSchwartz_apply]
      apply localizedBandSymbol_eq_zero m j i
      right
      change 2 ≤ |P * x i|
      rw [abs_mul, abs_of_pos (by linarith : 0 < P)]
      have ha : (1 : ℝ) / 2 ≤ |x i| := by
        rcases hi with hi | hi
        · linarith [neg_le_abs (x i)]
        · exact hi.trans (le_abs_self _)
      nlinarith)

theorem localizedBandTorus_apply {k : ℕ} (m : 𝓢(BandEuclidean k, ℂ)) (j : Fin k → ℤ)
    {P : ℝ} (hP : 4 < P) (x : BandCoordinates k)
    (hx : ∀ i, x i ∈ Icc (-(1 / 2) : ℝ) (1 / 2)) :
    localizedBandTorus m j hP (fun i => (x i : UnitAddCircle)) =
      localizedBandSchwartz m j (P • WithLp.toLp 2 x) := by
  unfold localizedBandTorus
  exact scaledTorusBoxLift_apply P _ _ x hx

def localizedBandFourierCoeff {k : ℕ} (m : 𝓢(BandEuclidean k, ℂ)) (j : Fin k → ℤ)
    (P : ℝ) (n : Fin k → ℤ) : ℂ :=
  (((P ^ k)⁻¹ : ℝ) : ℂ) *
    (𝓕 (localizedBandSchwartz m j)) (WithLp.toLp 2 (fun i => (n i : ℝ) / P))

theorem localizedBandTorus_coeff {k : ℕ} (m : 𝓢(BandEuclidean k, ℂ)) (j : Fin k → ℤ)
    {P : ℝ} (hP : 4 < P) (n : Fin k → ℤ) :
    UnitAddTorus.mFourierCoeff (localizedBandTorus m j hP) n = localizedBandFourierCoeff m j P n := by
  rw [localizedBandTorus, scaledTorusBoxLift_coeff (by linarith : 0 < P)]
  change (((P ^ k)⁻¹ : ℝ) : ℂ) *
    𝓕 (localizedBandSchwartz m j : BandEuclidean k → ℂ)
      (WithLp.toLp 2 (fun i => (n i : ℝ) / P)) = _
  rw [← SchwartzMap.fourier_coe]
  rfl

theorem localizedBandFourierCoeff_bound {P : ℝ} (hP : 0 < P) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : 𝓢(BandEuclidean k, ℂ)) {B : ℝ}, 0 ≤ B →
      bandMixedDerivativeBound m B → ∀ j n : Fin k → ℤ,
        ‖localizedBandFourierCoeff m j P n‖ ≤ (C * B) * ∏ i, bandDecayWeight 8 (n i) := by
  obtain ⟨D, hD, h⟩ := localizedBandSchwartz_fourierCoeff_bound k hP
  have hP₀ : 0 ≤ (P ^ k)⁻¹ := inv_nonneg.mpr (pow_nonneg hP.le _)
  refine ⟨(P ^ k)⁻¹ * D, mul_nonneg hP₀ hD, ?_⟩
  intro m B hB hm j n
  rw [localizedBandFourierCoeff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hP₀]
  exact (mul_le_mul_of_nonneg_left (h m hB hm j n) hP₀).trans_eq (by ring)

theorem hasSum_localizedBandFourierSeries {k : ℕ} {P : ℝ} (hP : 4 < P)
    (m : 𝓢(BandEuclidean k, ℂ)) {B : ℝ} (hB : 0 ≤ B) (hm : bandMixedDerivativeBound m B)
    (j : Fin k → ℤ) (x : BandEuclidean k) (hx : ∀ i, |x i| ≤ P / 2) :
    HasSum (fun n : Fin k → ℤ => localizedBandFourierCoeff m j P n *
      ∏ i, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n i : ℂ) * (x i : ℂ) / (P : ℂ)))
      (localizedBandSchwartz m j x) := by
  have hP₀ : 0 < P := by linarith
  obtain ⟨C, hC, hh⟩ := localizedBandFourierCoeff_bound hP₀ k
  let F := localizedBandTorus m j hP
  have hs : Summable (localizedBandFourierCoeff m j P) := by
    apply Summable.of_norm
    exact ((summable_productBandDecayWeight k (by decide : 1 < 8)).mul_left (C * B)).of_nonneg_of_le
      (fun _ => norm_nonneg _) (hh m hB hm j)
  have hcoeff : Summable (UnitAddTorus.mFourierCoeff F) :=
    hs.congr (fun n => (localizedBandTorus_coeff m j hP n).symm)
  let y (i : Fin k) : ℝ := x i / P
  have hy (i : Fin k) : y i ∈ Icc (-(1 / 2) : ℝ) (1 / 2) := by
    apply abs_le.mp
    dsimp only [y]
    rw [abs_div, abs_of_pos hP₀, div_le_iff₀ hP₀]
    linarith [hx i]
  have hx' : P • (WithLp.toLp 2 y : BandEuclidean k) = x := by
    ext i
    change P * ((x i) / P) = x i
    field_simp
  have hval : F (fun i => (y i : UnitAddCircle)) = localizedBandSchwartz m j x := by
    rw [show F (fun i => (y i : UnitAddCircle)) =
      localizedBandSchwartz m j (P • WithLp.toLp 2 y) from localizedBandTorus_apply m j hP y hy, hx']
  have h := UnitAddTorus.hasSum_mFourier_series_apply_of_summable hcoeff
    (fun i => (y i : UnitAddCircle))
  rw [hval] at h
  convert h using 1
  funext n
  rw [show UnitAddTorus.mFourierCoeff F n = localizedBandFourierCoeff m j P n from
    localizedBandTorus_coeff m j hP n, smul_eq_mul, unitTorusMonomial_eq]
  congr 1
  apply prod_congr rfl
  intro i _
  congr 1
  simp only [y, Complex.ofReal_div]
  ring

end ShowcaseProofs.D
