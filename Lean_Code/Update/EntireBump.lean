module

public import Lean_Code.Update.EntireRealize
public import Lean_Code.PositiveTranslates.Analytic.GaussianLp

@[expose] public section

/-! A wide, low Gaussian can have arbitrarily small norm at the current
controlled exponent and arbitrarily large norm at any smaller exponent. -/

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace SCSUpdate.Density.Entire
variable {s : ℝ} {D : Set ℝ} {even : Bool} {n m : ℕ}
open StructuredBases.PositiveTranslates
open scoped Real

def bump (σ : ℝ) (z : ℂ) : ℂ := Complex.exp (-(z^2)/(σ:ℂ)^2)

theorem bump_norm {σ : ℝ} (hσ : 0 < σ) (z : ℂ) :
    ‖bump σ z‖ = Real.exp ((z.im^2-z.re^2)/σ^2) := by
  have h := norm_gaussKernel hσ z
  rw [gaussKernel, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h
  exact mul_left_cancel₀ (by positivity : (√π * σ)⁻¹ ≠ 0) h

theorem bump_moments {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    Integrable (fun x => gaussBump σ 0 x * Real.exp (t*x)) := by
  have h := (integrable_cexp_quadratic (b := ((1 / σ ^ 2 : ℝ) : ℂ))
    (by rw [Complex.ofReal_re]; positivity) (t : ℂ) 0).norm
  refine h.congr (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [Complex.norm_exp, gaussBump, ← Real.exp_add]
  congr 1
  simp [pow_two]
  ring

theorem bump_regular {σ : ℝ} (hσ : 0 < σ) : Regular (bump σ) (gaussBump σ 0) := by
  refine ⟨by unfold bump; fun_prop, fun x => by simp [bump, gaussBump], gaussBump_nonneg _ _,
    ?_, bump_moments hσ⟩
  intro R ε he
  let T := |R^2 - σ^2 * Real.log ε| + 1
  have ht : 1 ≤ T := by unfold T; linarith [abs_nonneg (R^2 - σ^2 * Real.log ε)]
  refine ⟨R + T, fun b hb z hz => ?_⟩
  rw [bump_norm hσ, ← Real.exp_log he]
  apply Real.exp_le_exp.mpr
  rw [div_le_iff₀ (by positivity : 0 < σ^2)]
  have hre : T ≤ |z.re - b| := by
    rw [abs_sub_comm]
    have := (Complex.abs_re_le_norm z).trans hz
    linarith [abs_sub_abs_le_abs_sub b z.re]
  have him := sq_le_sq.mpr ((Complex.abs_im_le_norm z).trans (hz.trans (le_abs_self R)))
  have ht' : R^2 - σ^2 * Real.log ε ≤ T := by
    unfold T
    exact (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
  simp only [Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.sub_re, Complex.ofReal_re]
  nlinarith [sq_abs (z.re - b), abs_nonneg (z.re - b)]

def gaussian (even : Bool) : Seed even :=
  ⟨bump 1, gaussBump 1 0, bump_regular one_pos, fun _ => Real.exp_pos _,
    fun _ x => by simp [gaussBump]⟩

theorem bump_disk {σ : ℝ} (hσ : 1 ≤ σ) {z : ℂ} {r : ℝ} (hz : ‖z‖ ≤ r) :
    ‖bump σ z‖ ≤ Real.exp (r^2) := by
  rw [bump_norm (by linarith : 0 < σ)]
  apply Real.exp_le_exp.mpr
  have h := sq_le_sq.mpr ((Complex.abs_im_le_norm z).trans (hz.trans (le_abs_self r)))
  rw [div_le_iff₀ (by positivity : 0 < σ^2)]
  exact le_trans ((sub_le_self _ (sq_nonneg _)).trans h)
    (le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ hσ))

def amplitude (u σ : ℝ) : ℝ := σ ^ (-u⁻¹)
def wideNorm (u r σ : ℝ) := σ ^ (r⁻¹ - u⁻¹) * (√(π/r)) ^ r⁻¹

theorem wide_eq {σ r : ℝ} (hσ : 0 < σ) (hr : 1 ≤ r) (u : ℝ) :
    eLpNorm (amplitude u σ • gaussBump σ 0) (.ofReal r) volume = .ofReal (wideNorm u r σ) := by
  let : Fact (1 ≤ ENNReal.ofReal r) := ⟨ENNReal.one_le_ofReal.mpr hr⟩
  have ha : 0 ≤ amplitude u σ := by unfold amplitude; positivity
  rw [eLpNorm_const_smul, eLpNorm_gaussBump ENNReal.ofReal_ne_top hσ,
    ENNReal.toReal_ofReal (by linarith : 0 ≤ r), ← ofReal_norm, Real.norm_of_nonneg ha,
    ← ENNReal.ofReal_mul ha, wideNorm, Real.mul_rpow hσ.le (Real.sqrt_nonneg _),
    ← mul_assoc, amplitude, ← Real.rpow_add hσ]
  congr 3
  ring

theorem exists_wide {p t ε : ℝ} (ht : 1 < t) (htp : t < p) (he : 0 < ε)
    (R M : ℝ) :
    ∃ (F : ℂ → ℂ) (v : Raw), Regular F v ∧ Function.Even v ∧
      (∀ z : ℂ, ‖z‖ ≤ R → ‖F z‖ ≤ ε) ∧ (∀ x, ‖v x‖ ≤ ε) ∧
      eLpNorm v (.ofReal p) volume ≤ .ofReal ε ∧
      .ofReal M < eLpNorm v (.ofReal t) volume := by
  obtain ⟨u, htu, hup⟩ := exists_between htp
  have ht0 : 0 < t := by linarith
  have hu0 := ht0.trans htu
  have ha : Tendsto (amplitude u) atTop (𝓝 0) := tendsto_rpow_neg_atTop (inv_pos.mpr hu0)
  have he1 : Tendsto (wideNorm u p) atTop (𝓝 0) := by
    have hh := sub_pos.mpr (one_div_lt_one_div_of_lt hu0 hup)
    simp only [one_div] at hh
    simpa only [neg_sub, zero_mul] using!
      (tendsto_rpow_neg_atTop hh).mul_const ((√(π/p)) ^ p⁻¹)
  have he2 : Tendsto (wideNorm u t) atTop atTop := by
    have hh := sub_pos.mpr (one_div_lt_one_div_of_lt ht0 htu)
    simp only [one_div] at hh
    exact (tendsto_rpow_atTop hh).atTop_mul_const (by positivity)
  have hd := (ha.mul_const (Real.exp (R^2))).eventually
    (gt_mem_nhds (by simpa using he : 0 * Real.exp (R^2) < ε))
  obtain ⟨σ, hσ, h1, h2, h3, h4⟩ :=
    ((eventually_ge_atTop (1:ℝ)).and ((ha.eventually (gt_mem_nhds he)).and
      (hd.and ((he1.eventually (gt_mem_nhds he)).and
        (he2.eventually (eventually_gt_atTop M)))))).exists
  have hσ0 := zero_lt_one.trans_le hσ
  have hac : 0 ≤ amplitude u σ := by unfold amplitude; positivity
  refine ⟨_, amplitude u σ • gaussBump σ 0, (bump_regular hσ0).scale hac, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    simp [gaussBump]
  · intro z hz
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hac]
    exact (mul_le_mul_of_nonneg_left (bump_disk hσ hz) hac).trans h2.le
  · intro x
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hac,
      Real.norm_of_nonneg (gaussBump_nonneg _ _ _)]
    refine (mul_le_of_le_one_right hac ?_).trans h1.le
    exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg _)) (sq_nonneg _))
  · rw [wide_eq hσ0 (ht.trans htp).le]
    exact ENNReal.ofReal_le_ofReal h3.le
  · rw [wide_eq hσ0 ht.le]
    exact (ENNReal.ofReal_lt_ofReal_iff (by unfold wideNorm; positivity)).mpr h4

end SCSUpdate.Density.Entire
