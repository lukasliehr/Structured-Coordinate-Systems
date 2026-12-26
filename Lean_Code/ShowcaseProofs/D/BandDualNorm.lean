module

public import Lean_Code.ShowcaseProofs.D.BandLp
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

@[expose] public section

/-! The (L_p) norm is recovered by the Hölder extremizer for (p>2). -/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal ComplexConjugate

namespace ShowcaseProofs.D

theorem lpNorm_ofReal_eq_normMoment {f : ℝ → ℂ} (hf : AEStronglyMeasurable f volume)
    {t : ℝ} (ht : 0 < t) :
    lpNorm f (ENNReal.ofReal t) volume = (∫ x, ‖f x‖ ^ t) ^ t⁻¹ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by positivity) ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal ht.le]

theorem lpNorm_le_of_test_bound {u : ℝ → ℂ} (hu : Integrable u) (hum : Measurable u)
    {M : ℝ} (hM : ∀ x, ‖u x‖ ≤ M) {p q : ℝ} (hp : 2 < p) (hpq : p.HolderConjugate q)
    (hup : MemLp u (ENNReal.ofReal p)) {B : ℝ} (hB : 0 ≤ B)
    (hTest : ∀ v : ℝ → ℂ, Integrable v → Measurable v → MemLp v (ENNReal.ofReal q) →
      ‖∫ x, conj (v x) * u x‖ ≤ B * lpNorm v (ENNReal.ofReal q) volume) :
    lpNorm u (ENNReal.ofReal p) volume ≤ B := by
  have hp₂ : 0 < p - 2 := by linarith
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  let v : ℝ → ℂ := fun x => (‖u x‖ ^ (p - 2) : ℝ) • u x
  have hvmeas : Measurable v := (hum.norm.pow_const _).smul hum
  have hv : Integrable v := by
    refine (hu.norm.const_mul (M ^ (p - 2))).mono' hvmeas.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    change ‖(‖u x‖ ^ (p - 2) : ℝ) • u x‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _) (hM x) hp₂.le)
      (norm_nonneg _)
  have hnv (x : ℝ) : ‖v x‖ = ‖u x‖ ^ (p - 1) := by
    change ‖(‖u x‖ ^ (p - 2) : ℝ) • u x‖ = _
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    rw [← Real.rpow_add_one' (norm_nonneg _) (show p - 2 + 1 ≠ 0 by linarith),
      show p - 2 + 1 = p - 1 by ring]
  have hqpow (x : ℝ) : ‖v x‖ ^ q = ‖u x‖ ^ p := by
    rw [hnv, ← Real.rpow_mul (norm_nonneg _), hpq.sub_one_mul_conj]
  have huP : Integrable (fun x => ‖u x‖ ^ p) := by
    simpa only [ENNReal.toReal_ofReal hpq.pos.le] using
      hup.integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
  have hvQ : MemLp v (ENNReal.ofReal q) := by
    apply (integrable_norm_rpow_iff hv.aestronglyMeasurable (ENNReal.ofReal_ne_zero_iff.mpr hpq.symm.pos)
      ENNReal.ofReal_ne_top).mp
    simpa only [ENNReal.toReal_ofReal hpq.symm.pos.le, hqpow] using huP
  have hprod (x : ℝ) : conj (v x) * u x = ((‖u x‖ ^ p : ℝ) : ℂ) := by
    rw [show v x = ((‖u x‖ ^ (p - 2) : ℝ) : ℂ) * u x by rfl,
      map_mul, Complex.conj_ofReal, mul_assoc, ← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, ← Real.rpow_natCast,
      ← Real.rpow_add_of_nonneg (norm_nonneg _) hp₂.le (by norm_num)]
    norm_num
  let Z := ∫ x, ‖u x‖ ^ p
  have hZ : 0 ≤ Z := integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _
  have hInt : (∫ x, conj (v x) * u x) = (Z : ℂ) := by
    simp_rw [hprod]
    exact integral_ofReal
  have h := hTest v hv hvmeas hvQ
  rw [hInt, Complex.norm_real, Real.norm_of_nonneg hZ,
    lpNorm_ofReal_eq_normMoment hv.aestronglyMeasurable hpq.symm.pos] at h
  simp only [hqpow] at h
  rw [lpNorm_ofReal_eq_normMoment hu.aestronglyMeasurable hpq.pos]
  change Z ^ p⁻¹ ≤ B
  by_cases hz : Z = 0
  · simp [hz, Real.zero_rpow hpq.inv_pos.ne', hB]
  · have hz' : 0 < Z := hZ.lt_of_ne (Ne.symm hz)
    have hfactor : Z ^ p⁻¹ * Z ^ q⁻¹ = Z := by
      rw [← Real.rpow_add hz', hpq.inv_add_inv_eq_one, Real.rpow_one]
    have hm : Z ^ p⁻¹ * Z ^ q⁻¹ ≤ B * Z ^ q⁻¹ := by rw [hfactor]; exact h
    exact le_of_mul_le_mul_right hm (Real.rpow_pos_of_pos hz' q⁻¹)

end ShowcaseProofs.D
