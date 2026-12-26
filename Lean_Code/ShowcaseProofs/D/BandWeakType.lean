module

public import Lean_Code.ShowcaseProofs.D.BandBadSum
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

@[expose] public section

/-! The dyadic weak (1,1) estimate for a bounded differentiable convolution kernel. -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal

namespace ShowcaseProofs.D

theorem bandConvolve_weak_one (K : ℝ → ℂ) (hK : Differentiable ℝ K)
    {M C C₂ : ℝ} (hM : ∀ x, ‖K x‖ ≤ M) (hC : 0 ≤ C)
    (hD : ∀ z ≠ 0, ‖deriv K z‖ ≤ C / |z| ^ 2)
    (h₂ : ∀ g : ℝ → ℂ, Integrable g → Integrable (fun x => ‖g x‖ ^ 2) →
      (∫⁻ x, ENNReal.ofReal (‖bandConvolve K g x‖ ^ 2)) ≤
        ENNReal.ofReal C₂ * ∫⁻ x, ENNReal.ofReal (‖g x‖ ^ 2))
    {f : ℝ → ℂ} (hf : Integrable f) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal t * volume {x | t < ‖bandConvolve K f x‖} ≤
      (3 + 8 * ENNReal.ofReal C₂ + ENNReal.ofReal ((32 / 3) * C)) *
        ENNReal.ofReal (∫ x, ‖f x‖) := by
  let U := ⋃ i : DyadicBadIndex f t, dyadicTriple i.val.1 i.val.2
  let g := dyadicGoodPart f t
  let b := f - g
  let S := {x | t / 2 < ‖bandConvolve K g x‖}
  let V := {x | t / 2 < ‖bandConvolve K b x‖}
  let A : ℝ := ∫ x, ‖f x‖
  have hA : 0 ≤ A := integral_nonneg fun _ => norm_nonneg _
  have ht' : 0 < t / 2 := by positivity
  have hg : Integrable g := (dyadicGoodPart_L1 hf t).1
  have hb : Integrable b := hf.sub hg
  have hg₂ := dyadicGoodPart_L2 hf ht
  have hV : MeasurableSet V :=
    measurableSet_lt measurable_const (continuous_bandConvolve hK.continuous hM hb).norm.measurable
  have hSmarkov : ENNReal.ofReal ((t / 2) ^ 2) * volume S ≤
      ∫⁻ x, ENNReal.ofReal (‖bandConvolve K g x‖ ^ 2) := by
    have hm := (continuous_bandConvolve hK.continuous hM hg).norm.measurable.pow_const (2 : ℕ)
    refine (mul_le_mul' le_rfl (measure_mono fun x hx => ?_)).trans
      (mul_meas_ge_le_lintegral (μ := volume) hm.ennreal_ofReal _)
    exact ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ ht'.le (show t / 2 ≤ ‖bandConvolve K g x‖ from hx.le) _)
  have hS : ENNReal.ofReal t * volume S ≤ 8 * ENNReal.ofReal C₂ * ENNReal.ofReal A := by
    have hscale : ENNReal.ofReal t =
        ENNReal.ofReal (4 / t) * ENNReal.ofReal ((t / 2) ^ 2) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
      ring
    have hi : (∫⁻ x, ENNReal.ofReal (‖g x‖ ^ 2)) ≤ ENNReal.ofReal (2 * t) * ENNReal.ofReal A := by
      rw [← ofReal_integral_eq_lintegral_ofReal hg₂.1 (Eventually.of_forall fun _ => sq_nonneg _),
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal hg₂.2
    calc
      _ = ENNReal.ofReal (4 / t) * (ENNReal.ofReal ((t / 2) ^ 2) * volume S) := by
        rw [← mul_assoc, ← hscale]
      _ ≤ ENNReal.ofReal (4 / t) * (ENNReal.ofReal C₂ * (ENNReal.ofReal (2 * t) * ENNReal.ofReal A)) :=
        mul_le_mul' le_rfl (hSmarkov.trans ((h₂ g hg hg₂.1).trans (mul_le_mul' le_rfl hi)))
      _ = _ := by
        rw [mul_left_comm (ENNReal.ofReal (4 / t)), ← mul_assoc (ENNReal.ofReal (4 / t)),
          ← ENNReal.ofReal_mul (by positivity)]
        have he : (4 / t) * (2 * t) = 8 := by field_simp; norm_num
        rw [he, ENNReal.ofReal_ofNat, ← mul_assoc, mul_comm (ENNReal.ofReal C₂)]
  have hVmarkov : ENNReal.ofReal (t / 2) * volume (V ∩ Uᶜ) ≤
      ∫⁻ x in Uᶜ, ‖bandConvolve K b x‖ₑ := by
    rw [← Measure.restrict_apply hV]
    refine (mul_le_mul' le_rfl (measure_mono fun x hx => ?_)).trans
      (mul_meas_ge_le_lintegral (μ := volume.restrict Uᶜ)
        (continuous_bandConvolve hK.continuous hM hb).measurable.enorm _)
    change ENNReal.ofReal (t / 2) ≤ ‖bandConvolve K b x‖ₑ
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (show t / 2 ≤ ‖bandConvolve K b x‖ from hx.le)
  have hVbound : ENNReal.ofReal t * volume (V ∩ Uᶜ) ≤
      ENNReal.ofReal ((32 / 3) * C) * ENNReal.ofReal A := by
    have hscale : ENNReal.ofReal t = 2 * ENNReal.ofReal (t / 2) := by
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1; ring
    rw [hscale, mul_assoc]
    refine (mul_le_mul' le_rfl (hVmarkov.trans (lintegral_bandBadSum_le K hK hM hC hD hf t))).trans_eq ?_
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (show 0 ≤ (32 / 3 : ℝ) * C by positivity)]
    congr 1
    ring
  have hsub : {x | t < ‖bandConvolve K f x‖} ⊆ U ∪ S ∪ (V ∩ Uᶜ) := by
    intro x hx
    by_cases hUx : x ∈ U
    · exact Or.inl (Or.inl hUx)
    by_cases hSx : x ∈ S
    · exact Or.inl (Or.inr hSx)
    by_cases hVx : x ∈ V
    · exact Or.inr ⟨hVx, hUx⟩
    exfalso
    have he : bandConvolve K f x = bandConvolve K g x + bandConvolve K b x := by
      rw [bandConvolve_sub hK.continuous hM hf hg]
      ring
    have hle := (norm_add_le (bandConvolve K g x) (bandConvolve K b x)).trans
      (add_le_add (le_of_not_gt hSx) (le_of_not_gt hVx))
    rw [← he, add_halves] at hle
    exact hx.not_ge hle
  have hU := (dyadic_badUnion_measure_budget hf ht).2
  calc
    _ ≤ ENNReal.ofReal t * (volume U + volume S + volume (V ∩ Uᶜ)) := by
      refine mul_le_mul' le_rfl ((measure_mono hsub).trans ((measure_union_le _ _).trans ?_))
      exact add_le_add (measure_union_le _ _) le_rfl
    _ ≤ _ := by
      rw [mul_add, mul_add, add_mul, add_mul]
      exact add_le_add (add_le_add hU hS) hVbound

end ShowcaseProofs.D
