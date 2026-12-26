module

public import Lean_Code.ShowcaseProofs.D.FiniteGridPairing
public import Lean_Code.ShowcaseProofs.D.ProductBandLocalizedCoefficients

@[expose] public section

/-! For each fixed smooth periodic symbol, its lattice convolution kernel is absolutely summable. -/

noncomputable section
open MeasureTheory Finset
open scoped FourierTransform SchwartzMap ComplexConjugate RealInnerProductSpace

namespace ShowcaseProofs.D

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

private def finiteGridCutoffSymbol {k : ℕ} (m : C(UnitAddTorus (Fin k), ℂ))
    (hm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (m ∘ finiteGridTorusMap)) :
    𝓢(BandEuclidean k, ℂ) :=
  (show HasCompactSupport (fun x => m (finiteGridTorusMap x) *
      (finiteGridPartitionProduct x : ℂ)) from
    ((finiteGridPartitionProduct_hasCompactSupport k).comp_left Complex.ofReal_zero).mul_left).toSchwartzMap
      (hm.mul (Complex.ofRealCLM.contDiff.comp (finiteGridPartitionProduct_smooth k)))

private theorem finiteGridKernel_eq_fourier {k : ℕ} (m : C(UnitAddTorus (Fin k), ℂ))
    (hm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (m ∘ finiteGridTorusMap)) (j : Fin k → ℤ) :
    finiteGridKernel m j = 𝓕 (finiteGridCutoffSymbol m hm) (integerGridPoint (-j)) := by
  let F : C(UnitAddTorus (Fin k), ℂ) := UnitAddTorus.mFourier j * m
  have hF : Continuous (F ∘ finiteGridTorusMap) :=
    F.continuous.comp (finiteGridTorusMap_continuous k)
  have hper := integral_finiteGridPartitionProduct (F ∘ finiteGridTorusMap) hF (fun n x => by
    simp)
  calc
    finiteGridKernel m j = ∫ t, F t := by
      simp only [finiteGridKernel, UnitAddTorus.mFourierCoeff, neg_neg, smul_eq_mul]
      rfl
    _ = ∫ x in finiteGridUnitCell k, (F ∘ finiteGridTorusMap) x :=
      (integral_finiteGridUnitCell_torus F).symm
    _ = ∫ x, (F ∘ finiteGridTorusMap) x * (finiteGridPartitionProduct x : ℂ) := hper.symm
    _ = _ := by
      rw [SchwartzMap.fourier_coe, Real.fourier_eq']
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        change (UnitAddTorus.mFourier j (finiteGridTorusMap x) * m (finiteGridTorusMap x)) * _ =
          Complex.exp ((↑(-2 * Real.pi * ⟪x, integerGridPoint (-j)⟫) : ℂ) * Complex.I) *
            (m (finiteGridTorusMap x) * (finiteGridPartitionProduct x : ℂ))
        rw [show Complex.exp ((↑(-2 * Real.pi * ⟪x, integerGridPoint (-j)⟫) : ℂ) * Complex.I) =
          integerGridPhase (-j) x by rw [integerGridPhase, real_inner_comm],
          integerGridPhase_eq_mFourier, neg_neg, mul_assoc]

theorem summable_norm_finiteGridKernel {k : ℕ} (m : C(UnitAddTorus (Fin k), ℂ))
    (hm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (m ∘ finiteGridTorusMap)) :
    Summable (fun j => ‖finiteGridKernel m j‖) := by
  let g := finiteGridCutoffSymbol m hm
  let I := Fintype.piFinset (fun _ : Fin k => Icc 0 8)
  let A := ∑ r ∈ I, ∫ x, ‖bandLineDerivatives (bandDerivativeList r) g x‖
  have hA (r : Fin k → ℕ) (hr : ∀ i, r i ≤ 8) :
      (∫ x, ‖bandLineDerivatives (bandDerivativeList r) g x‖) ≤ A := by
    refine single_le_sum (f := fun u : Fin k → ℕ =>
      ∫ x, ‖bandLineDerivatives (bandDerivativeList u) g x‖)
      (fun _ _ => integral_nonneg fun _ => norm_nonneg _) ?_
    exact Fintype.mem_piFinset.mpr fun i => mem_Icc.mpr ⟨Nat.zero_le _, hr i⟩
  let D := (max 1 ((1 : ℝ) / Real.pi)) ^ (8 * k) * A
  refine ((summable_productBandDecayWeight k (show 1 < 8 by decide)).mul_left D).of_nonneg_of_le
    (fun _ => norm_nonneg _) fun j => ?_
  rw [finiteGridKernel_eq_fourier m hm]
  have h := norm_bandFourierCoeff_le g hA (P := 1) (by norm_num) (-j)
  simpa only [div_one, integerGridPoint, Pi.neg_apply, Int.cast_neg, bandDecayWeight, abs_neg, D] using h

end ShowcaseProofs.D
