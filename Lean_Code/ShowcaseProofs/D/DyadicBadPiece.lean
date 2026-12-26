module

public import Lean_Code.ShowcaseProofs.D.DyadicDifferentiation

@[expose] public section

/-! The mean and mean-zero part on a selected dyadic interval. -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal

namespace ShowcaseProofs.D

def dyadicMean (f : ℝ → ℂ) (j k : ℤ) : ℂ :=
  (((2 : ℝ) ^ j)⁻¹ : ℝ) • ∫ x in dyadicInterval j k, f x

def dyadicBadPiece (f : ℝ → ℂ) (j k : ℤ) : ℝ → ℂ :=
  (dyadicInterval j k).indicator (fun x => f x - dyadicMean f j k)

private theorem volume_dyadicInterval_ne_top (j k : ℤ) :
    volume (dyadicInterval j k) ≠ ∞ := by rw [volume_dyadicInterval]; exact ENNReal.ofReal_ne_top

theorem norm_dyadicMean_le (f : ℝ → ℂ) (j k : ℤ) :
    ‖dyadicMean f j k‖ ≤ ((2 : ℝ) ^ j)⁻¹ * ∫ x in dyadicInterval j k, ‖f x‖ := by
  rw [dyadicMean, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ ((2 : ℝ) ^ j)⁻¹)]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)

theorem norm_dyadicMean_le_twice_level {f : ℝ → ℂ} (hf : Integrable f) {t : ℝ}
    (i : DyadicBadIndex f t) : ‖dyadicMean f i.val.1 i.val.2‖ ≤ 2 * t := by
  refine (norm_dyadicMean_le f i.val.1 i.val.2).trans ?_
  refine (mul_le_mul_of_nonneg_left (integral_maximalDyadicBad_upper hf i) (by positivity)).trans_eq ?_
  have hz : (2 : ℝ) ^ i.val.1 ≠ 0 := (by positivity : 0 < (2 : ℝ) ^ i.val.1).ne'
  rw [mul_left_comm, inv_mul_cancel₀ hz, mul_one]

theorem integrable_dyadicBadPiece {f : ℝ → ℂ} (hf : Integrable f) (j k : ℤ) :
    Integrable (dyadicBadPiece f j k) := by
  rw [dyadicBadPiece, integrable_indicator_iff (measurableSet_dyadicInterval j k)]
  exact hf.integrableOn.sub
    (integrableOn_const (volume_dyadicInterval_ne_top j k))

theorem integral_dyadicBadPiece_zero {f : ℝ → ℂ} (hf : Integrable f) (j k : ℤ) :
    (∫ x, dyadicBadPiece f j k x) = 0 := by
  rw [dyadicBadPiece, integral_indicator (measurableSet_dyadicInterval j k)]
  have hi : IntegrableOn (fun _ => dyadicMean f j k) (dyadicInterval j k) :=
    integrableOn_const (volume_dyadicInterval_ne_top j k)
  rw [integral_sub hf.integrableOn hi, setIntegral_const, measureReal_def, volume_dyadicInterval,
    ENNReal.toReal_ofReal (by positivity), dyadicMean, smul_smul,
    mul_inv_cancel₀ (by positivity : (2 : ℝ)^j ≠ 0), one_smul, sub_self]

theorem integral_norm_dyadicBadPiece_le {f : ℝ → ℂ} (hf : Integrable f) (j k : ℤ) :
    (∫ x, ‖dyadicBadPiece f j k x‖) ≤ 2 * ∫ x in dyadicInterval j k, ‖f x‖ := by
  let I := dyadicInterval j k
  let c := dyadicMean f j k
  let A := (2 : ℝ) ^ j
  have hA : 0 < A := by positivity
  have hc : IntegrableOn (fun _ => ‖c‖) I :=
    integrableOn_const (volume_dyadicInterval_ne_top j k)
  have hnorm : (fun x => ‖dyadicBadPiece f j k x‖) = I.indicator (fun x => ‖f x - c‖) := by
    funext x
    by_cases hx : x ∈ I
    · simp [dyadicBadPiece, I, c, indicator_of_mem hx]
    · simp [dyadicBadPiece, I, c, indicator_of_notMem hx]
  rw [hnorm, integral_indicator (measurableSet_dyadicInterval j k)]
  have hfm : IntegrableOn (fun x => f x - c) I :=
    hf.integrableOn.sub (integrableOn_const (volume_dyadicInterval_ne_top j k))
  calc
    _ ≤ ∫ x in I, ‖f x‖ + ‖c‖ :=
      integral_mono hfm.norm (hf.norm.integrableOn.add hc) (fun _ => norm_sub_le _ _)
    _ = (∫ x in I, ‖f x‖) + A * ‖c‖ := by
      rw [integral_add hf.norm.integrableOn hc, setIntegral_const, measureReal_def]
      change _ + (volume (dyadicInterval j k)).toReal • ‖c‖ = _
      rw [volume_dyadicInterval, ENNReal.toReal_ofReal hA.le, smul_eq_mul]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (norm_dyadicMean_le f j k) hA.le
      change A * ‖c‖ ≤ A * (A⁻¹ * ∫ x in I, ‖f x‖) at h
      rw [← mul_assoc, mul_inv_cancel₀ hA.ne', one_mul] at h
      linarith

end ShowcaseProofs.D
