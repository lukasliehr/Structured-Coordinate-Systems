module

public import Lean_Code.Update.EntireBump

@[expose] public section

/-! Smoothing the bounded auxiliary input, which need not be a step function.
The convolution preserves the sign and supremum bound, and has all moments. -/

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace SCSUpdate.Density.Entire
open StructuredBases.PositiveTranslates
open scoped Real ComplexOrder
variable {w : Raw} {η T σ : ℝ}

structure Input (w : Raw) (η T : ℝ) : Prop where
  meas : AEStronglyMeasurable w volume
  nonneg : ∀ᵐ x, 0 ≤ w x
  bound : ∀ᵐ x, ‖w x‖ ≤ η
  supp : ∀ᵐ x, T < |x| → w x = 0

def smooth (w : Raw) (σ : ℝ) (x : ℝ) := ∫ u, w u * gaussReal σ (x-u)
def lift (w : Raw) : ℝ → ℂ := fun t => w t

namespace Input
variable (h : Input w η T)
include h

theorem on_support : ∀ᵐ x, x ∉ Icc (-T) T → lift w x = 0 := by
  filter_upwards [h.supp] with x hx hnot
  rw [lift, hx (lt_of_not_ge (fun he => hnot (abs_le.mp he))), Complex.ofReal_zero]

theorem moments : Moments w := by
  intro t
  let I := Icc (-T) T
  have hi : IntegrableOn (fun x => Real.exp (t*x)) I :=
    (show Continuous (fun x => Real.exp (t*x)) by fun_prop).continuousOn.integrableOn_compact
      isCompact_Icc
  have hj := (hi.integrable_indicator measurableSet_Icc).bdd_mul h.meas h.bound
  apply hj.congr
  filter_upwards [h.supp] with x hx
  by_cases hm : x ∈ I
  · rw [indicator_of_mem hm]
  · rw [indicator_of_notMem hm, hx (lt_of_not_ge fun he => hm (abs_le.mp he)), zero_mul, zero_mul]

theorem int : Integrable w := by
  simpa only [zero_mul, Real.exp_zero, mul_one] using h.moments 0

theorem int_lift : Integrable (lift w) := h.int.ofReal

theorem pos_lift : ∀ᵐ x, 0 ≤ lift w x :=
  h.nonneg.mono fun _ hx => Complex.zero_le_real.mpr hx

theorem smooth_sup (hσ : 0 < σ) (x : ℝ) : ‖smooth w σ x‖ ≤ η := by
  have hi := (integrable_gaussReal hσ).comp_sub_left x
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ u, η * gaussReal σ (x-u) := by
      apply integral_mono_ae (hi.bdd_mul h.meas h.bound).norm (hi.const_mul _)
      filter_upwards [h.bound] with u hu
      rw [norm_mul, Real.norm_of_nonneg (gaussReal_nonneg hσ.le _)]
      exact mul_le_mul_of_nonneg_right hu (gaussReal_nonneg hσ.le _)
    _ = η := by
      rw [integral_const_mul, integral_sub_left_eq_self, integral_gaussReal hσ, mul_one]

theorem smooth_moments (hσ : 0 < σ) : Moments (smooth w σ) := by
  intro t
  have hG : Integrable (fun x => gaussReal σ x * Real.exp (t*x)) := by
    simpa only [gaussReal, gaussBump, sub_zero, mul_assoc] using
      (bump_moments hσ t).const_mul ((√π * σ)⁻¹)
  have hc := (h.moments t).integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hG
  refine hc.congr (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [convolution_def, smooth, ← integral_mul_const]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  change (w y * Real.exp (t*y)) * (gaussReal σ (x-y) * Real.exp (t*(x-y))) = _
  rw [show t*(x-y) = t*x - t*y by ring, Real.exp_sub]
  field_simp

theorem smooth_escape (hσ : 0 < σ) : Escape (gaussSmooth σ (lift w)) := by
  intro R ε he
  let c := (√π * σ)⁻¹
  let B := ∫ u, ‖lift w u‖
  have hc : 0 < c := by unfold c; positivity
  have hb : 0 ≤ B := integral_nonneg fun _ => norm_nonneg _
  let δ := ε / (B*c+1)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨M,hM⟩ := (bump_regular hσ).escape (R+T) δ hδ
  refine ⟨M, fun b hbm z hz => ?_⟩
  have hi := integrable_gaussSmooth_integrand hσ h.int_lift (z-b)
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ u, ‖lift w u‖ * (c * δ) := by
      apply integral_mono_ae hi.norm (h.int_lift.norm.mul_const _)
      filter_upwards [h.on_support] with u hu
      by_cases hout : u ∈ Icc (-T) T
      · have hbump := hM b hbm (z-u) ((norm_sub_le _ _).trans
          (add_le_add hz (by rw [Complex.norm_real,Real.norm_eq_abs]; exact abs_le.mpr hout)))
        rw [norm_mul, sub_right_comm]
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        rw [gaussKernel, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le]
        exact mul_le_mul_of_nonneg_left hbump hc.le
      · simp [hu hout]
    _ = B * (c * δ) := integral_mul_const _ _
    _ ≤ ε := by
      have hh : δ * (B*c+1) = ε := div_mul_cancel₀ _ (by positivity)
      linarith

theorem regular (hσ : 0 < σ) : Regular (gaussSmooth σ (lift w)) (smooth w σ) := by
  refine ⟨differentiable_gaussSmooth hσ h.int_lift h.on_support, fun x => ?_, fun x => ?_,
    h.smooth_escape hσ, h.smooth_moments hσ⟩
  · simpa only [lift, Complex.ofReal_re, smooth] using
      gaussSmooth_ofReal_eq (σ := σ) h.pos_lift x
  · exact integral_nonneg_of_ae (h.nonneg.mono fun _ hu => mul_nonneg hu (gaussReal_nonneg hσ.le _))

end Input
end SCSUpdate.Density.Entire
