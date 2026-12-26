module

public import Lean_Code.Update.EntireSmooth

@[expose] public section

/-! L¹ approximation by Gaussian convolution, using strong continuity of
translation. The supremum estimate then gives a common approximation over
any bounded set of finite exponents above one. -/

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace SCSUpdate.Density.Entire
open StructuredBases.PositiveTranslates
open scoped Real ComplexOrder
variable {w : Raw} {η T σ : ℝ}
open ShowcaseProofs (translate_ae_congr norm_translate continuous_translate translate_zero)

def changeL1 (w : Raw) (b : ℝ) := ∫ x, ‖w (x-b) - w x‖

namespace Input
variable (h : Input w η T)
include h

theorem change_eq (b : ℝ) :
    changeL1 w b = ‖ShowcaseProofs.translate b (memLp_one_iff_integrable.mpr h.int |>.toLp w) -
      (memLp_one_iff_integrable.mpr h.int).toLp w‖ := by
  let v := (memLp_one_iff_integrable.mpr h.int).toLp w
  have hv : (v : ℝ → ℝ) =ᵐ[volume] w := MemLp.coeFn_toLp _
  rw [L1.norm_eq_integral_norm]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (ShowcaseProofs.translate b v) v, translate_ae_congr b v hv, hv]
    with x h1 h2 h3
  change _ = ‖(ShowcaseProofs.translate b v - v) x‖
  rw [h1, Pi.sub_apply, h2, h3]

theorem change_cont : Continuous (changeL1 w) := by
  rw [funext h.change_eq]
  exact ((continuous_translate ENNReal.one_ne_top _).sub continuous_const).norm

theorem change_limit : Tendsto (fun a : ℝ => ∫ t, gaussReal 1 t * changeL1 w (a*t))
    (𝓝 0) (𝓝 0) := by
  let v := (memLp_one_iff_integrable.mpr h.int).toLp w
  let F (a t : ℝ) := gaussReal 1 t * changeL1 w (a*t)
  have ht : Tendsto (fun a => ∫ t, F a t) (𝓝 (0:ℝ)) (𝓝 (∫ _ : ℝ, (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (f := fun _ => 0)
      (fun t => gaussReal 1 t * (‖v‖ + ‖v‖)) ?_ ?_ ((integrable_gaussReal one_pos).mul_const _)
      (Eventually.of_forall fun t => ?_)
    · exact Eventually.of_forall fun a => ((continuous_gaussReal 1).mul
        (h.change_cont.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
    · refine Eventually.of_forall fun a => Eventually.of_forall fun t => ?_
      dsimp only [F]
      rw [h.change_eq, norm_mul, norm_norm, Real.norm_of_nonneg (gaussReal_nonneg zero_le_one _)]
      refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_)
        (gaussReal_nonneg zero_le_one _)
      rw [norm_translate]
    · have h0 : changeL1 w 0 = 0 := by rw [h.change_eq, ShowcaseProofs.translate_zero, sub_self, norm_zero]
      have hlim := ((h.change_cont.tendsto ((0:ℝ)*t)).comp
        ((tendsto_id : Tendsto id (𝓝 (0:ℝ)) (𝓝 0)).mul_const t)).const_mul (gaussReal 1 t)
      simpa only [zero_mul, h0, mul_zero] using! hlim
  simpa only [integral_zero] using ht

theorem l1_error (hσ : 0 < σ) :
    ∫ x, ‖smooth w σ x - w x‖ ≤ ∫ t, gaussReal 1 t * changeL1 w (σ*t) := by
  let F (x y : ℝ) := gaussReal σ y * w (x-y) - w x * gaussReal σ y
  have hg := integrable_gaussReal hσ
  have hi : Integrable (Function.uncurry F) (volume.prod volume) :=
    (hg.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) h.int).sub (h.int.mul_prod hg)
  have he (x : ℝ) : ∫ y, F x y = smooth w σ x - w x := by
    have hu := (h.int.comp_sub_left x).bdd_mul (continuous_gaussReal σ).aestronglyMeasurable
      (c := (√π * σ)⁻¹) (Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (gaussReal_nonneg hσ.le _), gaussReal]
        exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (sq_nonneg _))))
    rw [show (∫ y, F x y) = _ from integral_sub hu (hg.const_mul (w x)), integral_const_mul,
      integral_gaussReal hσ, mul_one, smooth,
      ← integral_sub_left_eq_self (fun u => w u * gaussReal σ (x-u)) volume x]
    simp only [sub_sub_cancel, mul_comm]
  have hscale : ∫ y, gaussReal σ y * changeL1 w y =
      ∫ t, gaussReal 1 t * changeL1 w (σ*t) := by
    have h := Measure.integral_comp_mul_left (fun y => gaussReal σ y * changeL1 w y) σ
    rw [abs_of_pos (inv_pos.mpr hσ), smul_eq_mul] at h
    apply mul_left_cancel₀ (inv_ne_zero hσ.ne')
    rw [← h, ← integral_const_mul]
    apply integral_congr_ae
    refine Eventually.of_forall fun t => ?_
    dsimp only
    rw [← mul_assoc]
    congr 1
    unfold gaussReal
    have hs : -((σ*t)^2) / σ^2 = -(t^2)/1^2 := by field_simp
    rw [hs, ← mul_assoc, mul_one, mul_inv_rev]
  rw [← hscale]
  calc
    _ ≤ ∫ x, ∫ y, ‖F x y‖ := by
      have hh := ((h.regular hσ).integrable.sub h.int).norm
      apply integral_mono hh hi.norm.integral_prod_left
      intro x
      change ‖smooth w σ x - w x‖ ≤ _
      rw [← he x]
      exact norm_integral_le_integral_norm _
    _ = ∫ y, ∫ x, ‖F x y‖ :=
      integral_integral_swap (f := fun x y => ‖F x y‖) hi.norm
    _ = _ := by
      apply integral_congr_ae
      refine Eventually.of_forall fun y => ?_
      dsimp only [changeL1]
      rw [← integral_const_mul]
      apply integral_congr_ae
      refine Eventually.of_forall fun x => ?_
      dsimp only [F]
      rw [mul_comm (w x), ← mul_sub, norm_mul, Real.norm_of_nonneg (gaussReal_nonneg hσ.le _)]

/-- The input will be chosen with amplitude at most one half. Hence the
pointwise error is at most one and every power above one is bounded by the
first power. -/
theorem approximate (hη : η ≤ 1/2) {ε : ℝ} (he : 0 < ε) (M : ℝ) :
    ∃ σ > 0, ∀ p : ℝ, 1 ≤ p → p ≤ M →
      eLpNorm (smooth w σ - w) (.ofReal p) volume < .ofReal ε := by
  let δ := min ε 1
  have hd : 0 < δ := lt_min he one_pos
  have hpos : ∀ᶠ σ : ℝ in 𝓝[>] 0, 0 < σ := self_mem_nhdsWithin
  obtain ⟨σ, hσ, hsmall⟩ := (hpos.and
    ((h.change_limit.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))).eventually
      (gt_mem_nhds (Real.rpow_pos_of_pos hd M)))).exists
  change 0 < σ at hσ
  let f := smooth w σ - w
  have hm : AEStronglyMeasurable f volume := (h.regular hσ).integrable.1.sub h.meas
  have h1 : eLpNorm f 1 volume < .ofReal (δ^M) := by
    have hi := ((h.regular hσ).integrable.sub h.int).norm
    have ht : ∫ x, ‖f x‖ < δ^M := (h.l1_error hσ).trans_lt hsmall
    have he := ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => norm_nonneg _)
    change ENNReal.ofReal (∫ x, ‖f x‖) = ∫⁻ x, ENNReal.ofReal ‖f x‖ at he
    simp only [ofReal_norm] at he
    rw [eLpNorm_one_eq_lintegral_enorm hm, ← he]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ht
  have hu : ∀ᵐ x, ‖f x‖ₑ ≤ 1 := by
    filter_upwards [h.bound] with x hx
    rw [← ofReal_norm, ENNReal.ofReal_le_one]
    exact (norm_sub_le _ _).trans ((add_le_add (h.smooth_sup hσ x) hx).trans (by linarith))
  refine ⟨σ, hσ, fun p hp hM => ?_⟩
  have h0 := zero_lt_one.trans_le hp
  rw [← ENNReal.rpow_lt_rpow_iff h0, epow_of_measurable h0 hm, ENNReal.ofReal_rpow_of_nonneg he.le h0.le]
  have hc : δ^M ≤ ε^p :=
    (Real.rpow_le_rpow_of_exponent_ge hd (min_le_right _ _) hM).trans
      (Real.rpow_le_rpow hd.le (min_le_left _ _) h0.le)
  refine lt_of_le_of_lt ?_ (h1.trans_le (ENNReal.ofReal_le_ofReal hc))
  rw [eLpNorm_one_eq_lintegral_enorm hm]
  apply lintegral_mono_ae
  filter_upwards [hu] with x hx
  exact (ENNReal.rpow_le_rpow_of_exponent_ge hx hp).trans_eq (ENNReal.rpow_one _)

end Input
end SCSUpdate.Density.Entire
