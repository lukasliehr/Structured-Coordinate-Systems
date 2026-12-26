module

public import Lean_Code.ShowcaseProofs.D.ProductFourier
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-! The normalized bump used for encoding lattice arrays in ft:grid. -/

noncomputable section
open MeasureTheory Finset Set Filter
open scoped FourierTransform RealInnerProductSpace

namespace ShowcaseProofs.D

def finiteGridBump (k : ℕ) [NeZero k] : ContDiffBump (0 : BandEuclidean k) where
  rIn := 1 / (20 * k : ℝ)
  rOut := 1 / (10 * k : ℝ)
  rIn_pos := by
    have : 0 < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
    positivity
  rIn_lt_rOut := by
    have hk : 0 < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
    apply one_div_lt_one_div_of_lt (by positivity : 0 < (10 * k : ℝ))
    linarith

def finiteGridBumpReal (k : ℕ) [NeZero k] : BandEuclidean k → ℝ :=
  (finiteGridBump k).normed volume

def finiteGridBumpComplex (k : ℕ) [NeZero k] (x : BandEuclidean k) : ℂ :=
  finiteGridBumpReal k x

theorem finiteGridBumpReal_nonneg (k : ℕ) [NeZero k] (x : BandEuclidean k) :
    0 ≤ finiteGridBumpReal k x := (finiteGridBump k).nonneg_normed x

theorem finiteGridBumpReal_integral (k : ℕ) [NeZero k] : (∫ x, finiteGridBumpReal k x) = 1 :=
  (finiteGridBump k).integral_normed

theorem finiteGridBumpComplex_integrable (k : ℕ) [NeZero k] :
    Integrable (finiteGridBumpComplex k) :=
  Complex.ofRealCLM.integrable_comp (finiteGridBump k).integrable_normed

theorem finiteGridBumpComplex_smooth (k : ℕ) [NeZero k] :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (finiteGridBumpComplex k) :=
  Complex.ofRealCLM.contDiff.comp (finiteGridBump k).contDiff_normed

theorem finiteGridBumpComplex_support (k : ℕ) [NeZero k] :
    HasCompactSupport (finiteGridBumpComplex k) :=
  ((finiteGridBump k).hasCompactSupport_normed (μ := volume)).mono' (by
    intro x hx
    exact subset_closure (fun he => hx (by simp [finiteGridBumpComplex, finiteGridBumpReal, he])))

theorem finiteGridBump_coordinate_bound {k : ℕ} [NeZero k] {x : BandEuclidean k}
    (hx : finiteGridBumpReal k x ≠ 0) (i : Fin k) : |x i| ≤ 1 / (10 * k : ℝ) := by
  have hx' : x ∈ Function.support ((finiteGridBump k).normed volume) := hx
  rw [ContDiffBump.support_normed_eq] at hx'
  have hnorm : ‖x‖ < 1 / (10 * k : ℝ) := by
    simpa only [Metric.mem_ball, dist_zero_right, finiteGridBump] using hx'
  exact (show |x i| ≤ ‖x‖ by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i).trans hnorm.le

private theorem gridInner_bound {k : ℕ} [NeZero k] {x ξ : BandEuclidean k}
    (hx : finiteGridBumpReal k x ≠ 0) (hξ : ∀ i, |ξ i| ≤ 3 / 4) :
    |⟪x, ξ⟫| ≤ 3 / 40 := by
  rw [PiLp.inner_apply]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp only [RCLike.inner_apply', conj_trivial, abs_mul]
  calc
    _ ≤ ∑ i : Fin k, (1 / (10 * k : ℝ)) * (3 / 4) :=
      sum_le_sum fun i _ => mul_le_mul (finiteGridBump_coordinate_bound hx i) (hξ i)
        (abs_nonneg _) (by positivity)
    _ = _ := by
      have hk : (k : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne k
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hk]
      ring

/-- The Fourier transform of the encoding bump is separated from zero on
the cube where the periodic extension will be cut off. -/
theorem norm_finiteGridBump_fourier_sub_one_le {k : ℕ} [NeZero k] {ξ : BandEuclidean k}
    (hξ : ∀ i, |ξ i| ≤ 3 / 4) :
    ‖𝓕 (finiteGridBumpComplex k) ξ - 1‖ ≤ 2 * Real.pi * (3 / 40) := by
  let f := finiteGridBumpComplex k
  let e (x : BandEuclidean k) := Complex.exp ((↑(-2 * Real.pi * ⟪x, ξ⟫) : ℂ) * Complex.I)
  have hf : Integrable f := finiteGridBumpComplex_integrable k
  have h1 : (∫ x, f x) = 1 := by
    calc
      _ = ((∫ x, finiteGridBumpReal k x : ℝ) : ℂ) := integral_ofReal
      _ = _ := by rw [finiteGridBumpReal_integral, Complex.ofReal_one]
  have he (x : BandEuclidean k) : ‖e x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hi : Integrable (fun x => e x * f x) :=
    hf.bdd_mul (by dsimp [e]; fun_prop) (Eventually.of_forall fun x => (he x).le)
  rw [Real.fourier_eq', ← h1]
  change ‖(∫ x, e x * f x) - ∫ x, f x‖ ≤ _
  rw [← integral_sub hi hf]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hconst : (∫ x, (2 * Real.pi * (3 / 40)) * finiteGridBumpReal k x) =
      2 * Real.pi * (3 / 40) := by rw [integral_const_mul, finiteGridBumpReal_integral, mul_one]
  rw [← hconst]
  refine integral_mono (hi.sub hf).norm ((finiteGridBump k).integrable_normed.const_mul _)
    fun x => ?_
  change ‖e x * f x - f x‖ ≤ (2 * Real.pi * (3 / 40)) * finiteGridBumpReal k x
  rw [show e x * f x - f x = (e x - 1) * f x by ring, norm_mul,
    show ‖f x‖ = finiteGridBumpReal k x by
      exact (Complex.norm_real _).trans (Real.norm_of_nonneg (finiteGridBumpReal_nonneg k x))]
  by_cases hx : finiteGridBumpReal k x = 0
  · simp [hx]
  · refine mul_le_mul_of_nonneg_right ?_ (finiteGridBumpReal_nonneg k x)
    have hsmall : ‖e x - 1‖ ≤ |(-2 * Real.pi) * ⟪x, ξ⟫| := by
      simpa [e, mul_comm, Real.norm_eq_abs] using
        (Real.norm_exp_I_mul_ofReal_sub_one_le (x := (-2 * Real.pi) * ⟪x, ξ⟫))
    have habs : |(-2 : ℝ) * Real.pi| = 2 * Real.pi := by
      rw [neg_mul, abs_neg, abs_of_pos (by positivity)]
    rw [abs_mul, habs] at hsmall
    exact hsmall.trans (mul_le_mul_of_nonneg_left (gridInner_bound hx hξ) (by positivity))

theorem norm_finiteGridBump_fourier_gt_half {k : ℕ} [NeZero k] {ξ : BandEuclidean k}
    (hξ : ∀ i, |ξ i| ≤ 3 / 4) :
    (1 : ℝ) / 2 < ‖𝓕 (finiteGridBumpComplex k) ξ‖ := by
  have hb := norm_finiteGridBump_fourier_sub_one_le hξ
  have ht := norm_sub_norm_le (1 : ℂ) (𝓕 (finiteGridBumpComplex k) ξ)
  rw [norm_one, norm_sub_rev] at ht
  nlinarith [Real.pi_lt_d2]

end ShowcaseProofs.D
