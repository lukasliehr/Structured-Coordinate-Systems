module

public import Lean_Code.Update.RankProofStep

@[expose] public section

/-!
A continuous radial cut. In each comparison the new magnitude is the positive
part of the difference of the two magnitudes. Its support contains no ties.
-/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
namespace SCSUpdate.RankProof
variable {𝕜 : Type} [RCLike 𝕜] {p : ℝ≥0∞}
variable {l : Filter ℕ}

def clip (a b : 𝕜) := (max (‖a‖-‖b‖) 0) • ph a

theorem clip_norm (a b : 𝕜) : ‖clip a b‖ = max (‖a‖-‖b‖) 0 := by
  by_cases ha : a = 0
  · simp [ha, clip, ph]
  rw [clip, norm_smul_of_nonneg (le_max_right _ _), norm_ph ha, mul_one]

theorem clip_le (a b : 𝕜) : ‖clip a b‖ ≤ ‖a‖ := by
  rw [clip_norm]
  exact max_le (sub_le_self _ (norm_nonneg _)) (norm_nonneg _)

theorem ph_id (a : 𝕜) : ‖a‖ • ph a = a := by
  by_cases ha : a = 0
  · simp [ha]
  exact smul_inv_smul₀ (norm_ne_zero_iff.mpr ha) a

theorem ph_le (a : 𝕜) : ‖ph a‖ ≤ 1 := by
  by_cases ha : a = 0
  · simp [ph, ha]
  exact (norm_ph ha).le

theorem clip_lip (a b c d : 𝕜) :
    ‖clip a b - clip c d‖ ≤ 3 * ‖a-c‖ + ‖b-d‖ := by
  let A := max (‖a‖-‖b‖) 0
  let C := max (‖c‖-‖d‖) 0
  have ha : A ≤ ‖a‖ := (clip_norm _ _).symm.le.trans (clip_le _ _)
  have he : ‖a‖ • (ph a - ph c) = (a-c) + (‖c‖-‖a‖) • ph c := by
    rw [smul_sub, sub_smul, ph_id, ph_id]
    abel
  have h₁ : ‖A • (ph a - ph c)‖ ≤ 2*‖a-c‖ := by
    rw [norm_smul_of_nonneg (show 0 ≤ A from le_max_right _ _)]
    apply (mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans
    rw [← norm_smul_of_nonneg (norm_nonneg _), he]
    apply (norm_add_le _ _).trans
    rw [norm_smul, Real.norm_eq_abs, abs_sub_comm]
    linarith [mul_le_of_le_one_right (abs_nonneg (‖a‖-‖c‖)) (ph_le c), abs_norm_sub_norm_le a c]
  have h₂ : ‖(A-C) • ph c‖ ≤ ‖a-c‖+‖b-d‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    apply (mul_le_of_le_one_right (abs_nonneg _) (ph_le c)).trans
    apply (abs_max_sub_max_le_abs _ _ _).trans
    rw [sub_sub_sub_comm]
    exact (abs_sub _ _).trans (add_le_add (abs_norm_sub_norm_le _ _) (abs_norm_sub_norm_le _ _))
  have hh := (norm_add_le _ _).trans (add_le_add h₁ h₂)
  rw [smul_sub, sub_smul, sub_add_sub_cancel] at hh
  change ‖A • ph a - C • ph c‖ ≤ _
  linarith

theorem clip_mem (x y : L 𝕜 p) :
    MemLp (fun t => clip (x t) (y t)) p volume := by
  apply (Lp.memLp x).of_le _ (Eventually.of_forall fun _ => clip_le _ _)
  have hx := Lp.stronglyMeasurable x
  have hy := Lp.stronglyMeasurable y
  have ha : StronglyMeasurable (fun t => max (‖x t‖-‖y t‖) 0) :=
    ((hx.norm.measurable.sub hy.norm.measurable).max measurable_const).stronglyMeasurable
  have hb : StronglyMeasurable (fun t => ph (x t)) :=
    hx.norm.measurable.inv.stronglyMeasurable.smul hx
  exact (ha.smul hb).aestronglyMeasurable

def trim (x y : L 𝕜 p) := (clip_mem x y).toLp _

theorem trim_ae (x y : L 𝕜 p) :
    (trim x y : ℝ → 𝕜) =ᵐ[volume] fun t => clip (x t) (y t) := (clip_mem x y).coeFn_toLp

def mag (x : L 𝕜 p) : L ℝ p := (Lp.memLp x).norm.toLp _

theorem mag_norm (x : L 𝕜 p) : ‖mag x‖ = ‖x‖ := by
  rw [mag, Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable x), Lp.norm_def]

theorem mag_ae (x : L 𝕜 p) : (mag x : ℝ → ℝ) =ᵐ[volume] fun t => ‖x t‖ :=
  (Lp.memLp x).norm.coeFn_toLp

variable [Fact (1 ≤ p)]

theorem norm_le_add {x y z : L 𝕜 p} (h : ∀ᵐ t, ‖x t‖ ≤ ‖y t‖ + ‖z t‖) :
    ‖x‖ ≤ ‖y‖ + ‖z‖ := by
  rw [← mag_norm y, ← mag_norm z]
  apply le_trans _ (norm_add_le _ _)
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [h, mag_ae y, mag_ae z, Lp.coeFn_add (mag y) (mag z)] with t ht hy hz he
  rw [he, Pi.add_apply, hy, hz]
  exact ht.trans (le_abs_self _)

theorem trim_lip (x y x' y' : L 𝕜 p) : ‖trim x y-trim x' y'‖ ≤ 3 * ‖x-x'‖ + ‖y-y'‖ := by
  rw [← norm_smul_of_nonneg (by norm_num : (0:ℝ) ≤ 3)]
  apply norm_le_add
  filter_upwards [trim_ae x y, trim_ae x' y', Lp.coeFn_sub (trim x y) (trim x' y'),
    Lp.coeFn_smul (3:ℝ) (x-x'), Lp.coeFn_sub x x', Lp.coeFn_sub y y']
    with t ha hb hc hd he hf
  rw [hc, Pi.sub_apply, ha, hb, hd, Pi.smul_apply, he, Pi.sub_apply, hf, Pi.sub_apply,
    norm_smul_of_nonneg (by norm_num : (0:ℝ) ≤ 3)]
  exact clip_lip _ _ _ _

theorem trim_tendsto {ι : Type} {l : Filter ι} {x y : ι → L 𝕜 p} {a b : L 𝕜 p}
    (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 b)) :
    Tendsto (fun n => trim (x n) (y n)) l (𝓝 (trim a b)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at hx hy ⊢
  exact squeeze_zero (fun _ => norm_nonneg _) (fun _ => trim_lip _ _ _ _)
    (by simpa only [mul_zero,add_zero] using (hx.const_mul 3).add hy)

theorem trim_mem {Q : ℕ → L 𝕜 p →L[𝕜] L 𝕜 p} (h : AsymBound l Q) (hp : Interior p)
    {x y : L 𝕜 p} (hx : x ∈ fixed l Q) (hy : y ∈ fixed l Q) : trim x y ∈ fixed l Q := by
  apply InSpace.to_mem
  have hx' := InSpace.coe hx
  have hy' := InSpace.coe hy
  apply (h.cut hp (hx'.sub (h.phase_mem hp hy' hx')) hx' hy').cong
  filter_upwards [trim_ae x y] with t ht
  rw [ht, clip]
  split
  · next h => rw [max_eq_left (sub_nonneg.mpr h.le), sub_smul, ph_id]
  · next h => rw [max_eq_right (sub_nonpos.mpr (not_lt.mp h)), zero_smul]

theorem shift_trim (t : ℝ) (x y : L 𝕜 p) :
    shift t (trim x y) = trim (shift t x) (shift t y) := by
  apply Lp.ext
  filter_upwards [ShowcaseProofs.translate_ae_congr t _ (trim_ae x y),
    ShowcaseProofs.translate_ae t x, ShowcaseProofs.translate_ae t y,
    trim_ae (shift t x) (shift t y)] with s h hx hy ht
  rw [ht, shift_apply, shift_apply, shift_apply, h, hx, hy]

end SCSUpdate.RankProof
