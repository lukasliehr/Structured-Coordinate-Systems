module

public import Lean_Code.ShowcaseProofs.D.ProductMultiplierPairingBound
public import Mathlib.MeasureTheory.Function.Holder

@[expose] public section

/-! Recover an (L_p) bound from pairings on the dense Schwartz test space. -/

noncomputable section
open MeasureTheory
open scoped ENNReal SchwartzMap ComplexConjugate

namespace ShowcaseProofs.D

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private def schwartzLpPairing {P Q : ℝ≥0∞} [Fact (1 ≤ P)] [Fact (1 ≤ Q)]
    [ENNReal.HolderConjugate P Q] (u : 𝓢(E, ℂ)) : Lp ℂ Q (volume : Measure E) →L[ℂ] ℂ :=
  (ContinuousLinearMap.mul ℂ ℂ).lpPairing volume P Q (u.toLp P volume)

private theorem schwartz_pairing_bound_dense {P Q : ℝ≥0∞} [Fact (1 ≤ P)] [Fact (1 ≤ Q)]
    [ENNReal.HolderConjugate P Q] (hQ : Q ≠ ⊤) (u : 𝓢(E, ℂ)) {B : ℝ}
    (h : ∀ g : 𝓢(E, ℂ), ‖∫ x, u x * conj (g x)‖ ≤ B * ‖g.toLp Q volume‖)
    (w : Lp ℂ Q (volume : Measure E)) :
    ‖schwartzLpPairing (P := P) u w‖ ≤ B * ‖w‖ := by
  let ad := schwartzLpPairing (P := P) (Q := Q) u
  have htest (g : 𝓢(E, ℂ)) : ‖ad (g.toLp Q volume)‖ ≤ B * ‖g.toLp Q volume‖ := by
    let G := g.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ)
    have hG (x : E) : G x = conj (g x) := rfl
    have he : eLpNorm G Q volume = eLpNorm g Q volume :=
      eLpNorm_congr_norm_ae G.continuous.aestronglyMeasurable g.continuous.aestronglyMeasurable (.of_forall fun x => by simp [hG])
    have hp : ad (g.toLp Q volume) = ∫ x, u x * conj (G x) := by
      dsimp only [ad, schwartzLpPairing]
      rw [ContinuousLinearMap.lpPairing_eq_integral]
      apply integral_congr_ae
      filter_upwards [u.coeFn_toLp P volume, g.coeFn_toLp Q volume] with x hx hx'
      rw [ContinuousLinearMap.mul_apply', hx, hx', hG, starRingEnd_self_apply]
    have hGn : ‖G.toLp Q volume‖ = ‖g.toLp Q volume‖ := by rw [SchwartzMap.norm_toLp, SchwartzMap.norm_toLp, he]
    rw [hp, ← hGn]
    exact h G
  let e : 𝓢(E, ℂ) →L[ℝ] Lp ℂ Q (volume : Measure E) := SchwartzMap.toLpCLM ℝ ℂ Q volume
  have hd : DenseRange e := SchwartzMap.denseRange_toLpCLM hQ
  have hclosed : IsClosed {w | ‖ad w‖ ≤ B * ‖w‖} :=
    isClosed_le ad.continuous.norm (continuous_const.mul continuous_norm)
  exact hd.induction_on w hclosed htest

private theorem schwartz_pairing_extremizer {p q : ℝ} (hpq : p.HolderConjugate q)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    [ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal q)]
    (u : 𝓢(E, ℂ)) :
    ∃ w : Lp ℂ (ENNReal.ofReal q) (volume : Measure E),
      schwartzLpPairing (P := ENNReal.ofReal p) u w = ((∫ x, ‖u x‖ ^ p : ℝ) : ℂ) ∧
      ‖w‖ = (∫ x, ‖u x‖ ^ p) ^ q⁻¹ := by
  let P := ENNReal.ofReal p
  let Q := ENNReal.ofReal q
  let ad := schwartzLpPairing (P := P) (Q := Q) u
  let v (x : E) := (‖u x‖ ^ (p - 2) : ℝ) • conj (u x)
  have hvm : Measurable v := (u.continuous.measurable.norm.pow_const _).smul
    (Complex.continuous_conj.measurable.comp u.continuous.measurable)
  have hnv (x : E) : ‖v x‖ = ‖u x‖ ^ (p - 1) := by
    by_cases hx : u x = 0
    · simp [v, hx, Real.zero_rpow hpq.sub_one_ne_zero]
    · have hz : ‖u x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
      change ‖(‖u x‖ ^ (p - 2) : ℝ) • conj (u x)‖ = _
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), Complex.norm_conj,
        ← Real.rpow_add_one hz, show p - 2 + 1 = p - 1 by ring]
  have hpower (x : E) : ‖v x‖ ^ q = ‖u x‖ ^ p := by
    rw [hnv, ← Real.rpow_mul (norm_nonneg _), hpq.sub_one_mul_conj]
  have hup : MemLp u P := u.memLp _ volume
  have hi : Integrable (fun x => ‖u x‖ ^ p) := by
    simpa only [P, ENNReal.toReal_ofReal hpq.pos.le] using
      hup.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hpq.pos) ENNReal.ofReal_ne_top
  have hv : MemLp v Q := (integrable_norm_rpow_iff hvm.aestronglyMeasurable
    (ENNReal.ofReal_ne_zero_iff.mpr hpq.symm.pos) ENNReal.ofReal_ne_top).mp
    (by simpa only [Q, ENNReal.toReal_ofReal hpq.symm.pos.le, hpower] using hi)
  let Z := ∫ x, ‖u x‖ ^ p
  have hZ : 0 ≤ Z := integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  have hprod (x : E) : u x * v x = ((‖u x‖ ^ p : ℝ) : ℂ) := by
    by_cases hx : u x = 0
    · simp [v, hx, Real.zero_rpow hpq.pos.ne']
    · rw [show v x = ((‖u x‖ ^ (p - 2) : ℝ) : ℂ) * conj (u x) by rfl,
        mul_left_comm, mul_comm (u x), ← Complex.normSq_eq_conj_mul_self,
        Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, ← Real.rpow_natCast,
        ← Real.rpow_add (norm_pos_iff.mpr hx)]
      norm_num
  have heval : ad (hv.toLp v) = (Z : ℂ) := by
    dsimp only [ad, schwartzLpPairing]
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    have he : (∫ x, ContinuousLinearMap.mul ℂ ℂ (u.toLp P volume x) (hv.toLp v x)) =
        ∫ x, u x * v x := by
      apply integral_congr_ae
      filter_upwards [u.coeFn_toLp P volume, hv.coeFn_toLp] with x hx hy
      rw [ContinuousLinearMap.mul_apply', hx, hy]
    rw [he]
    simp_rw [hprod]
    exact integral_ofReal
  have hZq : ‖hv.toLp v‖ = Z ^ q⁻¹ := by
    rw [Lp.norm_toLp, toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal
      (ENNReal.ofReal_ne_zero_iff.mpr hpq.symm.pos) ENNReal.ofReal_ne_top hv.aestronglyMeasurable,
      ENNReal.toReal_ofReal hpq.symm.pos.le]
    simp_rw [hpower]
    rfl
  exact ⟨hv.toLp v, heval, hZq⟩

theorem schwartz_norm_toLp_le_of_pairings {p q : ℝ} (hpq : p.HolderConjugate q)
    (u : 𝓢(E, ℂ)) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ g : 𝓢(E, ℂ), ‖∫ x, u x * conj (g x)‖ ≤ B * ‖g.toLp (ENNReal.ofReal q) volume‖) :
    ‖u.toLp (ENNReal.ofReal p) volume‖ ≤ B := by
  let P := ENNReal.ofReal p
  let Q := ENNReal.ofReal q
  let _ : Fact (1 ≤ P) := ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hpq.lt.le⟩
  let _ : Fact (1 ≤ Q) := ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hpq.symm.lt.le⟩
  have : ENNReal.HolderConjugate P Q := ENNReal.holderConjugate_iff.mpr hpq.inv_add_inv_ennreal
  obtain ⟨w, heval, hZq⟩ := schwartz_pairing_extremizer hpq u
  let Z := ∫ x, ‖u x‖ ^ p
  have hZ : 0 ≤ Z := integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  have hZp : ‖u.toLp P volume‖ = Z ^ p⁻¹ := by
    rw [SchwartzMap.norm_toLp' (ENNReal.ofReal_ne_zero_iff.mpr hpq.pos)
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hpq.pos.le]
  have hb := schwartz_pairing_bound_dense (P := P) (Q := Q) ENNReal.ofReal_ne_top u h w
  rw [heval, Complex.norm_real, Real.norm_of_nonneg hZ, hZq] at hb
  change ‖u.toLp P volume‖ ≤ B
  rw [hZp]
  by_cases hz : Z = 0
  · simp [hz, Real.zero_rpow hpq.inv_pos.ne', hB]
  · have hz' : 0 < Z := hZ.lt_of_ne (Ne.symm hz)
    have heq : Z ^ p⁻¹ * Z ^ q⁻¹ = Z := by
      rw [← Real.rpow_add hz', hpq.inv_add_inv_eq_one, Real.rpow_one]
    have hprod : Z ^ p⁻¹ * Z ^ q⁻¹ ≤ B * Z ^ q⁻¹ := by rw [heq]; exact hb
    exact le_of_mul_le_mul_right hprod (Real.rpow_pos_of_pos hz' q⁻¹)

end

end ShowcaseProofs.D
