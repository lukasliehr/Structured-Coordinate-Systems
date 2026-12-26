module

public import Lean_Code.Update.RankProofDeriv

@[expose] public section

/-! Support and modulus cuts in a pair of mutually norming closed subspaces. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology ComplexConjugate
namespace SCSUpdate.RankProof
variable {𝕜 : Type} [RCLike 𝕜] {r : ℝ}

def ph (z : 𝕜) := ‖z‖⁻¹ • z
private def radial (a : ℝ) (z : 𝕜) := (‖z‖ ^ a : ℝ) • ph z

theorem norm_ph {z : 𝕜} (hz : z ≠ 0) : ‖ph z‖ = 1 := by
  rw [ph, norm_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]

private theorem norm_radial {a : ℝ} (ha : 0 < a) (z : 𝕜) : ‖radial a z‖ = ‖z‖ ^ a := by
  by_cases hz : z = 0
  · simp [hz, radial, Real.zero_rpow ha.ne']
  rw [radial, norm_smul_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), norm_ph hz, mul_one]

private theorem ph_radial (a : ℝ) (z : 𝕜) : ph (radial a z) = ph z := by
  by_cases hz : z = 0
  · simp [hz, ph, radial]
  have h := Real.rpow_pos_of_pos (norm_pos_iff.mpr hz) a
  unfold radial
  rw [ph, norm_smul_of_nonneg h.le, norm_ph hz, mul_one, inv_smul_smul₀ h.ne']

private theorem J_conj (r : ℝ) (z : 𝕜) : J r (conj z) = radial (r-1) z := by
  by_cases hz : z = 0
  · simp [hz, radial, ph]
  have h := norm_ne_zero_iff.mpr hz
  rw [J, RCLike.norm_conj, starRingEnd_self_apply, radial, ph,
    show r-1 = r-2+1 by ring, Real.rpow_add_one h, mul_smul, smul_inv_smul₀ h]

private theorem J_radial {a : ℝ} (ha : 0 < a) (r : ℝ) (z : 𝕜) :
    J r (conj (radial a z)) = radial (a*(r-1)) z := by
  rw [J_conj, radial, ph_radial, norm_radial ha, ← Real.rpow_mul (norm_nonneg _)]
  rfl

private theorem ph_div (a b : 𝕜) : a * ph (b/a) = ‖a‖ • ph b := by
  by_cases ha : a = 0
  · simp [ha]
  simp only [ph, norm_div, RCLike.real_smul_eq_coe_mul, inv_div,
    RCLike.ofReal_div, RCLike.ofReal_inv]
  field_simp

private theorem radial_le {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (a b : 𝕜) :
    ‖a * radial s (b/a)‖ ≤ ‖a‖+‖b‖ := by
  rw [norm_mul, norm_radial hs]
  by_cases ha : a = 0
  · simp [ha]
  rcases le_total ‖b/a‖ 1 with h | h
  · exact (mul_le_of_le_one_right (norm_nonneg _)
      (Real.rpow_le_one (norm_nonneg _) h hs.le)).trans (le_add_of_nonneg_right (norm_nonneg _))
  · apply (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h hs1)
      (norm_nonneg a)).trans
    rw [Real.rpow_one, norm_div, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr ha)]
    exact le_add_of_nonneg_left (norm_nonneg _)

variable {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
variable {U : Submodule 𝕜 (L 𝕜 p)} {V : Submodule 𝕜 (L 𝕜 q)}
variable (H : DualPair U V) {u w : ℝ → 𝕜}
namespace DualPair
include H

private theorem phase (hr : 2 < p.toReal) (hu : InSpace U u) (hw : InSpace U w) :
    InSpace U (fun x => ‖u x‖ • ph (w x)) := by
  let s := q.toReal-1
  have hs : 0 < s := sub_pos.mpr H.hr.symm.lt
  have hs1 : s < 1 := by
    have := H.hr.sub_one_mul_conj
    unfold s
    nlinarith
  have step {f} (hf : InSpace U f) :
      InSpace U (fun x => u x * J q.toReal (conj (f x/u x))) := by
    apply (H.bwd (H.derivative hr hu hf)).ext
    intro x
    rw [J_mul, J_inv H.hr]
  let g (n : ℕ) (x : ℝ) := u x * radial (s^(n+1)) (w x/u x)
  have hg (n : ℕ) : InSpace U (g n) := by
    induction n with
    | zero =>
      apply (step hw).ext
      intro x
      simp only [g, zero_add, pow_one, J_conj, s]
    | succ n ih =>
      apply (step ih).ext
      intro x
      by_cases h : u x = 0
      · simp [g, h]
      unfold g
      rw [mul_div_cancel_left₀ _ h, J_radial (pow_pos hs _), pow_succ s (n+1)]
  refine InSpace.lim H.hp H.cl hg (hu.memLp.norm.add hw.memLp.norm)
    (fun n x => radial_le (pow_pos hs _) (pow_le_one₀ hs.le hs1.le) _ _) ?_
  intro x
  by_cases hz : w x/u x = 0
  · rw [← ph_div]
    simp [g, hz, radial, ph]
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hs.le hs1).comp
    (tendsto_add_atTop_nat 1)
  have hl := (tendsto_const_nhds (x := ‖w x/u x‖)).rpow ht
    (Or.inl (norm_ne_zero_iff.mpr hz))
  rw [Real.rpow_zero] at hl
  have ht' := (hl.smul (tendsto_const_nhds (x := ph (w x/u x)))).const_mul (u x)
  rw [one_smul, ph_div] at ht'
  exact ht'


private theorem support_cut (hr : 2 < p.toReal) (hu : InSpace U u) (hw : InSpace U w) :
    InSpace U (fun x => if w x = 0 then 0 else u x) := by
  apply (H.phase hr (H.phase hr hu hw) hu).ext
  intro x
  by_cases hw0 : w x = 0
  · simp [hw0, ph]
  rw [ite_eq_right hw0, norm_smul_of_nonneg (norm_nonneg _), norm_ph hw0, mul_one]
  by_cases hu0 : u x = 0
  · simp [hu0]
  exact smul_inv_smul₀ (norm_ne_zero_iff.mpr hu0) _

private theorem cmp_cut (hr : 2 < p.toReal) {v} (hv : InSpace U v)
    (hu : InSpace U u) (hw : InSpace U w) :
    InSpace U (fun x => if ‖w x‖ < ‖u x‖ then v x else 0) := by
  have hf := hu.sub (H.phase hr hw hu)
  apply (H.support_cut hr hv (hf.add (H.phase hr hf hu))).ext
  intro x
  by_cases hu0 : u x = 0
  · simp [hu0, ph]
  have h : u x - ‖w x‖ • ph (u x) = (‖u x‖-‖w x‖) • ph (u x) := by
    rw [sub_smul, ph, smul_inv_smul₀ (norm_ne_zero_iff.mpr hu0)]
  rw [h, norm_smul, Real.norm_eq_abs, norm_ph hu0, mul_one, ← add_smul]
  by_cases hx : ‖w x‖ < ‖u x‖
  · have hp := sub_pos.mpr hx
    rw [abs_of_pos hp, ite_eq_left hx, ite_eq_right]
    exact smul_ne_zero (add_pos hp hp).ne' (norm_ne_zero_iff.mp (by rw [norm_ph hu0]; norm_num))
  · rw [abs_of_nonpos (sub_nonpos.mpr (not_lt.mp hx)), add_neg_cancel, zero_smul, ite_eq_left rfl,
      ite_eq_right hx]

theorem cut {v} (hne : p.toReal ≠ 2) (hv : InSpace U v)
    (hu : InSpace U u) (hw : InSpace U w) :
    InSpace U (fun x => if ‖w x‖ < ‖u x‖ then v x else 0) := by
  rcases hne.lt_or_gt with h | h
  · have hq : 2 < q.toReal := by nlinarith [H.hr.sub_one_mul_conj, H.hr.symm.lt]
    apply (H.bwd (H.symm.cmp_cut hq (H.fwd hv) (H.fwd hu) (H.fwd hw))).ext
    intro x
    simp only [norm_J H.hr.lt,
      Real.rpow_lt_rpow_iff (norm_nonneg _) (norm_nonneg _) (sub_pos.mpr H.hr.lt)]
    split
    · exact J_inv H.hr _
    · exact J_zero _
  · exact H.cmp_cut h hv hu hw

theorem support (hne : p.toReal ≠ 2) (hu : InSpace U u) (hw : InSpace U w) :
    InSpace U (fun x => if w x = 0 then 0 else u x) := by
  apply (H.cut hne hu hw (hu.sub hu)).ext
  intro x
  simp only [sub_self, norm_zero, norm_pos_iff, ite_not]


theorem phase_mem (hne : p.toReal ≠ 2) (hu : InSpace U u) (hw : InSpace U w) :
    InSpace U (fun x => ‖u x‖ • ph (w x)) := by
  rcases hne.lt_or_gt with h | h
  · have hq : 2 < q.toReal := by nlinarith [H.hr.sub_one_mul_conj, H.hr.symm.lt]
    apply (H.bwd (H.symm.phase hq (H.fwd hu) (H.fwd hw))).ext
    intro x
    have hh (z : 𝕜) : J p.toReal z = radial (p.toReal-1) (conj z) := by
      rw [← J_conj, starRingEnd_self_apply]
    rw [norm_J H.hr.lt, hh, ph_radial]
    conv_rhs => rw [← J_inv H.hr (‖u x‖ • ph (w x)), hh, RCLike.conj_smul]
    by_cases hw0 : w x = 0
    · simp [hw0, radial, ph]
    have hn := norm_ph hw0
    have hc : conj (ph (w x)) = ph (conj (w x)) := by rw [ph, ph, RCLike.conj_smul, RCLike.norm_conj]
    rw [radial, norm_smul_of_nonneg (norm_nonneg _), RCLike.norm_conj, hn, mul_one, hc]
    by_cases hu0 : u x = 0
    · simp [hu0, Real.zero_rpow (sub_pos.mpr H.hr.lt).ne', ph]
    have hh' : ph (‖u x‖ • ph (conj (w x))) = ph (conj (w x)) := by
      rw [ph, norm_smul_of_nonneg (norm_nonneg _), norm_ph (by simp [hw0]), mul_one,
        inv_smul_smul₀ (norm_ne_zero_iff.mpr hu0)]
    rw [hh']
  · exact H.phase h hu hw

end DualPair
end SCSUpdate.RankProof
