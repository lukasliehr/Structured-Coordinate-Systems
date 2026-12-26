module

public import Lean_Code.ShowcaseProofs.D.UnitTorusBoxLift
public import Lean_Code.ShowcaseProofs.D.ProductFourier
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section

/-! The Fourier coefficients on the frequency cube are samples of the
Euclidean Fourier transform of the supported function. -/

noncomputable section
open MeasureTheory Set Finset
open scoped FourierTransform RealInnerProductSpace

namespace ShowcaseProofs.D

theorem unitTorusMonomial_eq {k : ℕ} (n : Fin k → ℤ) (x : BandCoordinates k) :
    UnitAddTorus.mFourier n (fun i => (x i : UnitAddCircle)) =
      ∏ i, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n i : ℂ) * (x i : ℂ)) := by
  simp [UnitAddTorus.mFourier, fourier_coe_apply]

theorem torusBox_negMonomial_eq {k : ℕ} {P : ℝ} (hP : 0 < P) (n : Fin k → ℤ)
    (x : BandCoordinates k) :
    UnitAddTorus.mFourier (-n) (fun i => (x i : UnitAddCircle)) =
      Complex.exp ((↑(-2 * Real.pi *
        ⟪P • (WithLp.toLp 2 x : BandEuclidean k), (WithLp.toLp 2 (fun i => (n i : ℝ) / P) : BandEuclidean k)⟫)
        : ℂ) * Complex.I) := by
  rw [unitTorusMonomial_eq, ← Complex.exp_sum]
  congr 1
  simp only [Pi.neg_apply, Int.cast_neg, PiLp.inner_apply, RCLike.inner_apply', conj_trivial]
  push_cast
  rw [mul_sum, sum_mul]
  apply sum_congr rfl
  intro i _
  rw [show (P • (WithLp.toLp 2 x : BandEuclidean k)) i = P * x i from rfl, Complex.ofReal_mul]
  change (2 : ℂ) * ↑Real.pi * Complex.I * (-(n i : ℂ)) * (x i : ℂ) =
    -2 * ↑Real.pi * ((↑P * (x i : ℂ)) * ((n i : ℂ) / ↑P)) * Complex.I
  have hP' : (P : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hP.ne'
  field_simp

/-- A continuous function on frequency space supported in the interior of
the period cube descends continuously to the unit torus after rescaling. -/
def scaledTorusBoxLift {k : ℕ} (P : ℝ) (g : C(BandEuclidean k, ℂ))
    (hg : ∀ x : BandCoordinates k, (¬∀ i, x i ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) →
      g (P • WithLp.toLp 2 x) = 0) : C(UnitAddTorus (Fin k), ℂ) :=
  unitTorusBoxLift ⟨fun x => g (P • WithLp.toLp 2 x),
    g.continuous.comp ((PiLp.continuous_toLp 2 _).const_smul P)⟩
    (fun x => hg x.val)

theorem scaledTorusBoxLift_apply {k : ℕ} (P : ℝ) (g : C(BandEuclidean k, ℂ))
    (hg : ∀ x : BandCoordinates k, (¬∀ i, x i ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) →
      g (P • WithLp.toLp 2 x) = 0)
    (x : BandCoordinates k) (hx : ∀ i, x i ∈ Icc (-(1 / 2) : ℝ) (1 / 2)) :
    scaledTorusBoxLift P g hg (fun i => (x i : UnitAddCircle)) = g (P • WithLp.toLp 2 x) :=
  unitTorusBoxLift_apply _ _ ⟨x, fun i _ => hx i⟩

theorem scaledTorusBoxLift_coeff {k : ℕ} {P : ℝ} (hP : 0 < P) (g : C(BandEuclidean k, ℂ))
    (hg : ∀ x : BandCoordinates k, (¬∀ i, x i ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) →
      g (P • WithLp.toLp 2 x) = 0) (n : Fin k → ℤ) :
    UnitAddTorus.mFourierCoeff (scaledTorusBoxLift P g hg) n =
      (((P ^ k)⁻¹ : ℝ) : ℂ) * 𝓕 (g : BandEuclidean k → ℂ) (WithLp.toLp 2 (fun i => (n i : ℝ) / P)) := by
  let ξ : BandEuclidean k := WithLp.toLp 2 (fun i => (n i : ℝ) / P)
  let H : BandEuclidean k → ℂ := fun v => Complex.exp ((↑(-2 * Real.pi * ⟪v, ξ⟫) : ℂ) * Complex.I) * g v
  let e := MeasurableEquiv.toLp 2 (BandCoordinates k)
  have he : MeasurePreserving e := PiLp.volume_preserving_toLp (Fin k)
  rw [UnitAddTorus.mFourierCoeff_eq_integral _ _ (fun _ => -(1 / 2)),
    show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num]
  calc
    _ = ∫ x : BandCoordinates k in {x | ∀ i, x i ∈ Ioc (-(1 / 2) : ℝ) (1 / 2)}, H (P • e x) := by
      apply setIntegral_congr_fun (MeasurableSet.univ_pi' fun _ => measurableSet_Ioc)
      intro x hx
      change UnitAddTorus.mFourier (-n) (fun i => (x i : UnitAddCircle)) •
        scaledTorusBoxLift P g hg (fun i => (x i : UnitAddCircle)) = H (P • e x)
      rw [scaledTorusBoxLift_apply P g hg x (fun i => ⟨(hx i).1.le, (hx i).2⟩),
        torusBox_negMonomial_eq hP n x]
      rfl
    _ = ∫ x : BandCoordinates k, H (P • e x) := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have hn : ¬∀ i, x i ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) :=
        fun hh => hx (fun i => Ioo_subset_Ioc_self (hh i))
      change _ * g (P • WithLp.toLp 2 x) = 0
      rw [hg x hn, mul_zero]
    _ = _ := by
      rw [he.integral_comp' (f := e) (fun v => H (P • v)),
        Measure.integral_comp_smul_of_nonneg _ _ (hR := hP.le),
        finrank_euclideanSpace_fin, Complex.real_smul, Real.fourier_eq']
      rfl

end ShowcaseProofs.D
