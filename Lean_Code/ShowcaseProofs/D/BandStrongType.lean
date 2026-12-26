module

public import Lean_Code.ShowcaseProofs.D.BandWeakType
public import Lean_Code.ShowcaseProofs.D.BandInterpolation

@[expose] public section

/-! Distribution splitting for the strong estimate in ft:bands. -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal

namespace ShowcaseProofs.D

theorem bandConvolve_strong_moment (K : ℝ → ℂ) (hK : Differentiable ℝ K)
    {M C C₂ : ℝ} (hM : ∀ x, ‖K x‖ ≤ M) (hC : 0 ≤ C)
    (hD : ∀ z ≠ 0, ‖deriv K z‖ ≤ C / |z| ^ 2)
    (h₂ : ∀ g : ℝ → ℂ, Integrable g → Integrable (fun x => ‖g x‖ ^ 2) →
      (∫⁻ x, ENNReal.ofReal (‖bandConvolve K g x‖ ^ 2)) ≤
        ENNReal.ofReal C₂ * ∫⁻ x, ENNReal.ofReal (‖g x‖ ^ 2))
    {f : ℝ → ℂ} (hf : Integrable f) (hfmeas : Measurable f)
    {t : ℝ} (ht₁ : 1 < t) (ht₂ : t < 2) :
    let C₁ : ℝ≥0∞ := 3 + 8 * ENNReal.ofReal C₂ + ENNReal.ofReal ((32 / 3) * C)
    (∫⁻ x, ENNReal.ofReal ((‖bandConvolve K f x‖ / 2) ^ t)) ≤
      (ENNReal.ofReal t * (C₁ * ENNReal.ofReal (1 / (t - 1)) +
        ENNReal.ofReal C₂ * ENNReal.ofReal (1 / (2 - t)))) *
        ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ t) := by
  let C₁ : ℝ≥0∞ := 3 + 8 * ENNReal.ofReal C₂ + ENNReal.ofReal ((32 / 3) * C)
  have hgmeas : Measurable (fun x => ‖bandConvolve K f x‖ / 2) :=
    (continuous_bandConvolve hK.continuous hM hf).norm.measurable.div_const 2
  apply bandMoment_le_of_weighted_distribution volume volume hfmeas.norm hgmeas
    (fun _ => norm_nonneg _) (fun _ => by positivity) ht₁ ht₂ C₁ (ENNReal.ofReal C₂)
  intro l hl
  let S : Set ℝ := {x | l < ‖f x‖}
  let a := S.indicator f
  let b := Sᶜ.indicator f
  have hS : MeasurableSet S := measurableSet_lt measurable_const hfmeas.norm
  have ha : Integrable a := hf.indicator hS
  have hb : Integrable b := hf.indicator hS.compl
  have hba : b = f - a := by
    funext x
    by_cases hx : x ∈ S <;> simp [a, b, hx, Pi.sub_apply]
  have hb₂ : Integrable (fun x => ‖b x‖ ^ 2) := by
    refine (hb.norm.const_mul l).mono' ?_ (Eventually.of_forall fun x => ?_)
    · exact ((hfmeas.indicator hS.compl).norm.pow_const (2 : ℕ)).aestronglyMeasurable
    · have hx : ‖b x‖ ≤ l := by
        by_cases hx : x ∈ S
        · simpa [b, hx] using hl.le
        · simpa [b, hx] using le_of_not_gt (show ¬ l < ‖f x‖ from hx)
      rw [Real.norm_of_nonneg (sq_nonneg _), sq]
      exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  let A : Set ℝ := {x | l < ‖bandConvolve K a x‖}
  let B : Set ℝ := {x | l < ‖bandConvolve K b x‖}
  have hsub : {x | l < ‖bandConvolve K f x‖ / 2} ⊆ A ∪ B := by
    intro x hx
    by_contra hn
    have ha' : ‖bandConvolve K a x‖ ≤ l := le_of_not_gt (fun h => hn (Or.inl h))
    have hb' : ‖bandConvolve K b x‖ ≤ l := le_of_not_gt (fun h => hn (Or.inr h))
    have he : bandConvolve K f x = bandConvolve K a x + bandConvolve K b x := by
      rw [hba, bandConvolve_sub hK.continuous hM hf ha]
      ring
    have hle := (norm_add_le (bandConvolve K a x) (bandConvolve K b x)).trans
      (add_le_add ha' hb')
    rw [← he] at hle
    exact (show l < ‖bandConvolve K f x‖ / 2 from hx).not_ge (by linarith)
  have ha₁ := bandConvolve_weak_one K hK hM hC hD h₂ ha hl
  have hbmarkov : ENNReal.ofReal (l ^ 2) * volume B ≤
      ∫⁻ x, ENNReal.ofReal (‖bandConvolve K b x‖ ^ 2) := by
    have hm := (continuous_bandConvolve hK.continuous hM hb).norm.measurable.pow_const (2 : ℕ)
    refine (mul_le_mul' le_rfl (measure_mono fun x hx => ?_)).trans
      (mul_meas_ge_le_lintegral (μ := volume) hm.ennreal_ofReal _)
    exact ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ hl.le (show l ≤ ‖bandConvolve K b x‖ from hx.le) _)
  have hH : (∫⁻ x, bandHigh t (fun y => ‖f y‖) l x) =
      ENNReal.ofReal (l ^ (t - 2)) * ENNReal.ofReal (∫ x, ‖a x‖) := by
    have he (x : ℝ) : bandHigh t (fun y => ‖f y‖) l x =
        ENNReal.ofReal (l ^ (t - 2)) * ENNReal.ofReal ‖a x‖ := by
      by_cases hx : l < ‖f x‖
      · simp [bandHigh, a, show x ∈ S from hx, hx]
      · simp [bandHigh, a, show x ∉ S from hx, hx]
    simp_rw [he]
    rw [lintegral_const_mul _ (by fun_prop),
      ← ofReal_integral_eq_lintegral_ofReal ha.norm (Eventually.of_forall fun _ => norm_nonneg _)]
  have hL : (∫⁻ x, bandLow t (fun y => ‖f y‖) l x) =
      ENNReal.ofReal (l ^ (t - 3)) * ∫⁻ x, ENNReal.ofReal (‖b x‖ ^ 2) := by
    have he (x : ℝ) : bandLow t (fun y => ‖f y‖) l x =
        ENNReal.ofReal (l ^ (t - 3)) * ENNReal.ofReal (‖b x‖ ^ 2) := by
      by_cases hx : l < ‖f x‖
      · simp [bandLow, b, show x ∈ S from hx, not_le.mpr hx]
      · simp [bandLow, b, show x ∉ S from hx, le_of_not_gt hx]
    simp_rw [he]
    exact lintegral_const_mul _ ((hfmeas.indicator hS.compl).norm.pow_const (2 : ℕ)).ennreal_ofReal
  have hpow (k : ℕ) : ENNReal.ofReal (l ^ (t - 1 - k)) * ENNReal.ofReal (l ^ k) =
      ENNReal.ofReal (l ^ (t - 1)) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_natCast, ← Real.rpow_add hl]
    congr 2
    ring
  have hpow₁ : ENNReal.ofReal (l ^ (t - 2)) * ENNReal.ofReal l = ENNReal.ofReal (l ^ (t - 1)) := by
    simpa only [Nat.cast_one, pow_one, show t - 1 - 1 = t - 2 by ring] using hpow 1
  have hpow₂ : ENNReal.ofReal (l ^ (t - 3)) * ENNReal.ofReal (l ^ 2) =
      ENNReal.ofReal (l ^ (t - 1)) := by
    simpa only [Nat.cast_ofNat, show t - 1 - 2 = t - 3 by ring] using hpow 2
  rw [hH, hL]
  calc
    _ ≤ (volume A + volume B) * ENNReal.ofReal (l ^ (t - 1)) :=
      mul_le_mul' ((measure_mono hsub).trans (measure_union_le _ _)) le_rfl
    _ = ENNReal.ofReal (l ^ (t - 2)) * (ENNReal.ofReal l * volume A) +
        ENNReal.ofReal (l ^ (t - 3)) * (ENNReal.ofReal (l ^ 2) * volume B) := by
      rw [add_mul, ← mul_assoc, ← mul_assoc, hpow₁, hpow₂, mul_comm (volume A), mul_comm (volume B)]
    _ ≤ _ := by
      rw [mul_left_comm C₁, mul_left_comm (ENNReal.ofReal C₂)]
      exact add_le_add (mul_le_mul' le_rfl ha₁)
        (mul_le_mul' le_rfl (hbmarkov.trans (h₂ b hb hb₂)))

end ShowcaseProofs.D
