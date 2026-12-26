module

public import Lean_Code.Update.DensityInputs

@[expose] public section

/-! Continuity of finite exponent norms and normalized-target errors on the
line. Power values are used only with MemLp certificates. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace SCSUpdate.Density
variable {v w h : Raw} {p a b : ℝ}

def AllLp (v : Raw) : Prop := ∀ t : ℝ≥0∞, 1 ≤ t → MemLp v t volume

lemma AllLp.atReal (hv : AllLp v) (hp : 1 ≤ p) : MemLp v (.ofReal p) volume :=
  hv _ (ENNReal.one_le_ofReal.mpr hp)

lemma AllLp.sub (hv : AllLp v) (hw : AllLp w) : AllLp (v - w) :=
  fun t ht => (hv t ht).sub (hw t ht)

lemma AllLp.smul (hv : AllLp v) (r : ℝ) : AllLp (r • v) :=
  fun t ht => (hv t ht).const_smul _

lemma AllLp.add (hv : AllLp v) (hw : AllLp w) : AllLp (v + w) :=
  fun t ht => (hv t ht).add (hw t ht)

lemma power_pos (hp : 1 ≤ p) (hv : MemLp v (.ofReal p) volume) (h0 : ¬ v =ᵐ[volume] 0) :
    0 < power p v :=
  ENNReal.toReal_pos (mt (eLpNorm_eq_zero_iff
    (ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le hp)).ne').mp h0) hv.eLpNorm_ne_top

lemma power_eq {x : L ℝ (.ofReal p)} (hx : x =ᵐ[volume] v) :
    power p v = ‖x‖ := by rw [power, Lp.norm_def, eLpNorm_congr_ae hx]

lemma power_smul (t : ℝ) (v : Raw) (p : ℝ) : power p (t • v) = |t| * power p v := by
  simp only [power, eLpNorm_const_smul, ENNReal.toReal_mul, toReal_enorm, Real.norm_eq_abs]

lemma power_add_le (hp : 1 ≤ p) (hv : MemLp v (.ofReal p)) (hw : MemLp w (.ofReal p)) :
    power p (v+w) ≤ power p v + power p w := by
  unfold power
  rw [← ENNReal.toReal_add hv.eLpNorm_ne_top hw.eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hv.eLpNorm_ne_top, hw.eLpNorm_ne_top⟩)
    (eLpNorm_add_le (ENNReal.one_le_ofReal.mpr hp))

lemma power_formula (hv : MemLp v (.ofReal p)) (hp : 0 < p) :
    power p v = (∫ x, ‖v x‖ ^ p) ^ p⁻¹ := by
  rw [power, hv.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le, ENNReal.toReal_ofReal]
  exact Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) _

lemma integrable_power (hv : MemLp v (.ofReal p)) (hp : 0 < p) :
    Integrable (fun x => ‖v x‖ ^ p) volume := by
  simpa only [ENNReal.toReal_ofReal hp.le] using
    hv.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top

lemma power_dom (ha : 0 < a) (hap : a ≤ p) (hpb : p ≤ b) (x : ℝ) :
    ‖x‖ ^ p ≤ ‖x‖ ^ a + ‖x‖ ^ b := by
  by_cases hx : ‖x‖ = 0
  · have hb := (ha.trans_le hap).trans_le hpb
    simp [hx, Real.zero_rpow ha.ne', Real.zero_rpow (ha.trans_le hap).ne', Real.zero_rpow hb.ne']
  rcases le_total ‖x‖ 1 with h | h
  · exact (Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx)) h hap).trans
      (le_add_of_nonneg_right (by positivity))
  · exact (Real.rpow_le_rpow_of_exponent_le h hpb).trans
      (le_add_of_nonneg_left (by positivity))

lemma continuous_power (ha : 0 < a) (hab : a ≤ b)
    (h : ∀ p ∈ Icc a b, MemLp v (.ofReal p) volume) :
    ContinuousOn (fun p => power p v) (Icc a b) := by
  have bound := (integrable_power (h a ⟨le_rfl,hab⟩) ha).add
    (integrable_power (h b ⟨hab,le_rfl⟩) (ha.trans_le hab))
  have hi : ContinuousOn (fun p => ∫ x, ‖v x‖ ^ p) (Icc a b) := by
    refine continuousOn_of_dominated (bound := fun x => ‖v x‖ ^ a + ‖v x‖ ^ b)
      (fun p hp => (integrable_power (h p hp) (ha.trans_le hp.1)).1) ?_ bound ?_
    · intro p hp
      refine Eventually.of_forall fun x => ?_
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact power_dom ha hp.1 hp.2 _
    · refine Eventually.of_forall fun x p hp => ?_
      exact (continuousAt_const.rpow continuousAt_id (.inr (ha.trans_le hp.1))).continuousWithinAt
  have hc : ContinuousOn (fun p : ℝ => (∫ x, ‖v x‖ ^ p) ^ p⁻¹) (Icc a b) := by
    intro p hp
    have hpos := ha.trans_le hp.1
    exact (hi p hp).rpow (continuousWithinAt_id.inv₀ hpos.ne') (.inr (inv_pos.mpr hpos))
  exact hc.congr fun p hp => power_formula (h p hp) (ha.trans_le hp.1)

theorem AllLp.continuous (hv : AllLp v) (hp : 1 < p) :
    ContinuousAt (fun r => power r v) p := by
  apply ContinuousOn.continuousAt
    (continuous_power (v := v) (a := 1) (b := p+1) zero_lt_one (by linarith)
      (fun _ hx => hv.atReal hx.1))
  exact Icc_mem_nhds hp (by linarith)

theorem error_near (hv : AllLp v) (hh : AllLp h) (h0 : ¬ h =ᵐ[volume] 0) (hp : 1 < p)
    {ε : ℝ} (he : power p (v - (power p h)⁻¹ • h) < ε) :
    ∀ᶠ q in 𝓝 p, power q (v - (power q h)⁻¹ • h) < ε := by
  let c := (power p h)⁻¹
  have hc := (hh.continuous hp).inv₀ (power_pos hp.le (hh.atReal hp.le) h0).ne'
  have hl := ((hv.sub (hh.smul c)).continuous hp).add
    (((continuousAt_const (y := c)).sub hc).abs.mul (hh.continuous hp))
  have hh' : power p (v - c • h) + |c - (power p h)⁻¹| * power p h < ε := by
    simpa [c] using he
  filter_upwards [hl.eventually (gt_mem_nhds hh'), lt_mem_nhds hp] with q hq hq'
  have hm := power_add_le hq'.le ((hv.sub (hh.smul c)).atReal hq'.le)
    ((hh.smul (c - (power q h)⁻¹)).atReal hq'.le)
  rw [power_smul, sub_smul, show (v-c • h) + (c • h - (power q h)⁻¹ • h) =
      v-(power q h)⁻¹ • h by abel] at hm
  exact hm.trans_lt hq

end SCSUpdate.Density
