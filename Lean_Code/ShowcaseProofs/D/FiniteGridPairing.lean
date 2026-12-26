module

public import Lean_Code.ShowcaseProofs.D.FiniteGridPeriodization
public import Lean_Code.ShowcaseProofs.D.ProductMultiplierOperator
public import Lean_Code.ShowcaseProofs.D.TorusBoxFourier

@[expose] public section

/-! Identify encoded Euclidean pairings with the periodized lattice convolution. -/

noncomputable section
open MeasureTheory Set Finset
open scoped FourierTransform SchwartzMap ComplexConjugate RealInnerProductSpace

namespace ShowcaseProofs.D

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

def finiteGridTorusMap {k : ℕ} (x : BandEuclidean k) : UnitAddTorus (Fin k) :=
  fun i => (x i : UnitAddCircle)

theorem finiteGridTorusMap_continuous (k : ℕ) : Continuous (finiteGridTorusMap (k := k)) :=
  continuous_pi fun i => (AddCircle.continuous_mk' (1 : ℝ)).comp
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous

@[simp] theorem finiteGridTorusMap_add_integerGridPoint {k : ℕ} (x : BandEuclidean k)
    (j : Fin k → ℤ) : finiteGridTorusMap (x + integerGridPoint j) = finiteGridTorusMap x := by
  ext i
  change ((x i + (j i : ℝ) : ℝ) : UnitAddCircle) = (x i : UnitAddCircle)
  rw [AddCircle.coe_add, ← zsmul_one, AddCircle.coe_zsmul,
    AddCircle.coe_period, smul_zero, add_zero]

theorem integerGridPhase_eq_mFourier {k : ℕ} (j : Fin k → ℤ) (x : BandEuclidean k) :
    integerGridPhase j x = UnitAddTorus.mFourier (-j) (finiteGridTorusMap x) := by
  unfold finiteGridTorusMap
  rw [torusBox_negMonomial_eq (P := 1) (by norm_num) j x.ofLp]
  simp only [one_smul, WithLp.toLp_ofLp, div_one, integerGridPoint, integerGridPhase, real_inner_comm]

def finiteGridPolynomial {k : ℕ} (J : Finset (Fin k → ℤ)) (a : (Fin k → ℤ) → ℂ) :
    C(UnitAddTorus (Fin k), ℂ) :=
  ∑ j ∈ J, a j • UnitAddTorus.mFourier (-j)

@[simp] theorem finiteGridPolynomial_apply {k : ℕ} (J : Finset (Fin k → ℤ))
    (a : (Fin k → ℤ) → ℂ) (x : UnitAddTorus (Fin k)) :
    finiteGridPolynomial J a x = ∑ j ∈ J, a j * UnitAddTorus.mFourier (-j) x := by
  simp [finiteGridPolynomial, ContinuousMap.sum_apply, smul_eq_mul]

def finiteGridKernel {k : ℕ} (m : UnitAddTorus (Fin k) → ℂ) (j : Fin k → ℤ) : ℂ :=
  UnitAddTorus.mFourierCoeff m (-j)

theorem integral_finiteGridUnitCell_torus {k : ℕ} (F : UnitAddTorus (Fin k) → ℂ) :
    (∫ x in finiteGridUnitCell k, F (finiteGridTorusMap x)) = ∫ t, F t := by
  let e := MeasurableEquiv.toLp 2 (BandCoordinates k)
  have he : MeasurePreserving e := PiLp.volume_preserving_toLp (Fin k)
  have hh := UnitAddTorus.mFourierCoeff_eq_integral F 0 (fun _ => 0)
  simp only [UnitAddTorus.mFourierCoeff, neg_zero, UnitAddTorus.mFourier_zero, zero_add,
    ContinuousMap.one_apply, one_smul] at hh
  have hE : e '' {x : BandCoordinates k | ∀ i, x i ∈ Ioc (0 : ℝ) 1} =
      finiteGridUnitCell k := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hz
    · intro hx
      exact ⟨x.ofLp, hx, WithLp.toLp_ofLp 2 x⟩
  rw [← hE, he.setIntegral_image_emb e.measurableEmbedding]
  exact hh.symm

theorem integral_finiteGridPolynomial_pair {k : ℕ} (m : C(UnitAddTorus (Fin k), ℂ))
    (J S : Finset (Fin k → ℤ)) (a b : (Fin k → ℤ) → ℂ) :
    (∫ t, m t * (finiteGridPolynomial J a t * conj (finiteGridPolynomial S b t))) =
      ∑ l ∈ S, ∑ j ∈ J, (a j * conj (b l)) * finiteGridKernel m (l - j) := by
  let F (l j : Fin k → ℤ) : C(UnitAddTorus (Fin k), ℂ) :=
    (a j * conj (b l)) • (UnitAddTorus.mFourier (l - j) * m)
  have hF (l j : Fin k → ℤ) :
      (∫ x, F l j x) = (a j * conj (b l)) * finiteGridKernel m (l - j) := by
    change (∫ x, (a j * conj (b l)) * (UnitAddTorus.mFourier (l - j) x * m x)) = _
    rw [integral_const_mul]
    simp only [finiteGridKernel, UnitAddTorus.mFourierCoeff, neg_neg, smul_eq_mul]
  have he (x : UnitAddTorus (Fin k)) :
      m x * (finiteGridPolynomial J a x * conj (finiteGridPolynomial S b x)) =
        ∑ l ∈ S, ∑ j ∈ J, F l j x := by
    simp only [finiteGridPolynomial_apply, map_sum, mul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [sum_mul, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_mul, ← UnitAddTorus.mFourier_neg, neg_neg]
    change _ = (a j * conj (b l)) * (UnitAddTorus.mFourier (l-j) x * m x)
    rw [sub_eq_add_neg, UnitAddTorus.mFourier_add]
    ring
  simp_rw [he]
  rw [integral_finsetSum S (fun l _ => integrable_finsetSum J (fun j _ => (F l j).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)))]
  apply sum_congr rfl
  intro l _
  rw [integral_finsetSum J (fun j _ => (F l j).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  exact sum_congr rfl fun j _ => hF l j

theorem integral_finiteGridEncode_pair {k : ℕ} [NeZero k]
    (m : C(UnitAddTorus (Fin k), ℂ))
    (hm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (m ∘ finiteGridTorusMap))
    (J S : Finset (Fin k → ℤ)) (a b : (Fin k → ℤ) → ℂ) :
    (∫ x, productMultiplierSchwartzCLM (finiteGridSymbol (m ∘ finiteGridTorusMap) hm)
      (finiteGridEncode J a) x * conj (finiteGridEncode S b x)) =
      ∑ l ∈ S, ∑ j ∈ J, (a j * conj (b l)) * finiteGridKernel m (l - j) := by
  let F := fun t => m t * (finiteGridPolynomial J a t * conj (finiteGridPolynomial S b t))
  have hF : Continuous F := by
    exact m.continuous.mul ((finiteGridPolynomial J a).continuous.mul
      (Complex.continuous_conj.comp (finiteGridPolynomial S b).continuous))
  rw [integral_productMultiplierSchwartzCLM_pair, ← integral_finiteGridPolynomial_pair]
  change _ = ∫ t, F t
  have hper := integral_finiteGridPartitionProduct (F ∘ finiteGridTorusMap)
    (hF.comp (finiteGridTorusMap_continuous k)) (fun j x => by simp [Function.comp_def])
  rw [← integral_finiteGridUnitCell_torus F]
  change _ = ∫ x in finiteGridUnitCell k, (F ∘ finiteGridTorusMap) x
  rw [← hper]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    dsimp only
    rw [fourier_finiteGridEncode, fourier_finiteGridEncode]
    simp only [integerGridPhase_eq_mFourier, ← finiteGridPolynomial_apply, map_mul]
    let u := finiteGridPolynomial J a (finiteGridTorusMap x)
    let v := conj (finiteGridPolynomial S b (finiteGridTorusMap x))
    let z := (𝓕 (finiteGridBumpSchwartz k)) x
    let M := finiteGridSymbol (m ∘ finiteGridTorusMap) hm x
    change M * ((u * z) * (v * conj z)) = _
    rw [show M * ((u * z) * (v * conj z)) = (M * (z * conj z)) * (u * v) by ring]
    change (finiteGridSymbol (m ∘ finiteGridTorusMap) hm x * (z * conj z)) * (u * v) = _
    rw [finiteGridSymbol_cancel]
    simp only [F, Function.comp_def, u, v]
    ring

end ShowcaseProofs.D
