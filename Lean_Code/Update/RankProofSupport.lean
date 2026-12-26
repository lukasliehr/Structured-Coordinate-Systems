module

public import Lean_Code.Update.RankProofTrim

@[expose] public section

/-!
The uniform support dichotomy. A strict support inclusion gives a nonempty
finite-measure difference. Its indicator cannot be close to a translate by
a displacement bounded away from zero.
-/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
open SchauderTranslates.LpConstruction (integral_norm_rpow integrable_norm_rpow)
namespace SCSUpdate.RankProof
variable {𝕜 : Type} [RCLike 𝕜] {p : ℝ≥0∞}
variable {s : Set ℝ}

def chop (hs : MeasurableSet s) (u : L 𝕜 p) : L 𝕜 p :=
  ((Lp.memLp u).indicator hs.nullMeasurableSet).toLp _

theorem chop_ae (hs : MeasurableSet s) (u : L 𝕜 p) :
    (chop hs u : ℝ → 𝕜) =ᵐ[volume] s.indicator u :=
  ((Lp.memLp u).indicator hs.nullMeasurableSet).coeFn_toLp

theorem chop_le (hs : MeasurableSet s) (u : L 𝕜 p) : ‖chop hs u‖ ≤ ‖u‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [chop_ae hs u] with t ht
  by_cases h : t ∈ s <;> simp [ht,h]

theorem chop_power (hp0 : p ≠ 0) (hf : p ≠ ∞) (hs : MeasurableSet s) (u : L 𝕜 p) :
    ‖chop hs u‖ ^ p.toReal = ∫ x in s, ‖u x‖ ^ p.toReal := by
  rw [← integral_norm_rpow _ hp0 hf, ← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [chop_ae hs u] with t ht
  by_cases h : t ∈ s <;> simp [ht,h,Real.zero_rpow (ENNReal.toReal_ne_zero.mpr ⟨hp0,hf⟩)]

variable [Fact (1 ≤ p)]

theorem chop_small (hf : p ≠ ∞) (u : L 𝕜 p)
    {A : ℕ → Set ℝ} (hm : ∀ i, MeasurableSet (A i)) (ha : Antitone A)
    (he : ∀ t, ∃ i, t ∉ A i) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ‖chop (hm n) u‖ < ε := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hr := ENNReal.toReal_pos hp0 hf
  have h := tendsto_setIntegral_of_antitone hm ha
    ⟨0, (integrable_norm_rpow u hp0 hf).integrableOn⟩
  have hem : (⋂ i, A i) = ∅ := by
    exact eq_empty_of_forall_notMem fun t ht =>
      (he t).elim fun i hi => hi (mem_iInter.mp ht i)
  rw [hem, setIntegral_empty] at h
  obtain ⟨n, hn⟩ := ((tendsto_order.mp h).2 _ (Real.rpow_pos_of_pos hε p.toReal)).exists
  exact ⟨n, (Real.rpow_lt_rpow_iff (norm_nonneg _) hε.le hr).mp
    (by rwa [chop_power hp0 hf])⟩

theorem tail (hf : p ≠ ∞) (u : L 𝕜 p) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ‖chop (s := {t : ℝ | R < |t|})
      (measurableSet_lt measurable_const measurable_id.abs) u‖ < ε := by
  let A (n : ℕ) := {t : ℝ | (n:ℝ)+1 < |t|}
  have hm (n) : MeasurableSet (A n) := measurableSet_lt measurable_const measurable_id.abs
  have ha : Antitone A := by
    intro m n h t ht
    exact lt_of_le_of_lt (by gcongr : (m:ℝ)+1 ≤ (n:ℝ)+1) ht
  have he (t : ℝ) : ∃ i, t ∉ A i := by
    obtain ⟨i, hi⟩ := exists_nat_gt |t|
    exact ⟨i, not_lt.mpr (by linarith : |t| ≤ (i:ℝ)+1)⟩
  obtain ⟨n, hn⟩ := chop_small hf u hm ha he hε
  exact ⟨(n:ℝ)+1, by positivity, hn⟩

omit [Fact (1 ≤ p)] in
theorem trim_gt {x y : L 𝕜 p} : trim x y ≠ 0 ↔ ¬ (∀ᵐ t, ‖x t‖ ≤ ‖y t‖) := by
  apply not_congr
  constructor
  · intro h
    filter_upwards [trim_ae x y, h.symm ▸ Lp.coeFn_zero 𝕜 p volume] with t ht hz
    have hh := clip_norm (x t) (y t)
    rw [← ht, hz, Pi.zero_apply, norm_zero] at hh
    exact sub_nonpos.mp ((le_max_left _ _).trans hh.ge)
  · intro h
    apply Lp.ext
    filter_upwards [trim_ae x y, h, Lp.coeFn_zero 𝕜 p volume] with t ht hl hz
    rw [ht, hz, Pi.zero_apply, clip, max_eq_right (sub_nonpos.mpr hl), zero_smul]


theorem shift_ae (a : ℝ) (u : L 𝕜 p) :
    (shift a u : ℝ → 𝕜) =ᵐ[volume] fun x => u (x-a) := ShowcaseProofs.translate_ae _ _

theorem clip_loss (a b : 𝕜) : ‖a - clip a b‖ ≤ min ‖a‖ ‖b‖ := by
  rw [clip]
  by_cases h : ‖a‖ ≤ ‖b‖
  · rw [max_eq_right (sub_nonpos.mpr h), zero_smul, sub_zero, min_eq_left h]
  · have hb := (not_le.mp h).le
    rw [max_eq_left (sub_nonneg.mpr hb), sub_smul, ph_id, sub_sub_cancel,
      min_eq_right hb, norm_smul_of_nonneg (norm_nonneg _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (ph_le _)

theorem trim_far (hf : p ≠ ∞) {u : L 𝕜 p} (hu : u ≠ 0) :
    ∃ R : ℝ, 0 < R ∧ ∀ t : ℝ, R < |t| → ‖u‖/2 ≤ ‖trim u (shift t u)‖ := by
  have hn := norm_pos_iff.mpr hu
  obtain ⟨R, hR, h⟩ := tail hf u (show 0 < ‖u‖/4 by positivity)
  have hm : MeasurableSet {t : ℝ | R < |t|} := measurableSet_lt measurable_const measurable_id.abs
  let w := chop hm u
  refine ⟨2*R, by positivity, ?_⟩
  intro t ht
  have hh : ‖u - trim u (shift t u)‖ ≤ ‖w‖ + ‖shift t w‖ := by
    apply norm_le_add
    filter_upwards [Lp.coeFn_sub u (trim u (shift t u)), trim_ae u (shift t u),
      shift_ae t u, chop_ae hm u, ShowcaseProofs.translate_ae_congr t _ (chop_ae hm u)]
      with x ha hb hc hd he
    rw [ha, Pi.sub_apply, hb, hc, hd, shift_apply, he]
    apply (clip_loss _ _).trans
    by_cases hx : R < |x|
    · rw [indicator_of_mem (show x ∈ {t : ℝ | R < |t|} from hx)]
      exact (min_le_left _ _).trans (le_add_of_nonneg_right (norm_nonneg _))
    · have hxt : R < |x-t| := by
        have hle := abs_sub_le x 0 t
        have hu' := abs_sub_le t x 0
        rw [abs_sub_comm t x, sub_zero, sub_zero] at hu'
        linarith
      rw [indicator_of_mem (show x-t ∈ {t : ℝ | R < |t|} from hxt)]
      exact (min_le_right _ _).trans (le_add_of_nonneg_left (norm_nonneg _))
  rw [shift_norm] at hh
  change ‖w‖ < _ at h
  linarith [norm_sub_norm_le u (trim u (shift t u))]

theorem trim_shift_ne (hf : p ≠ ∞) {u : L 𝕜 p} (hu : u ≠ 0) {t : ℝ} (ht : t ≠ 0) :
    trim u (shift t u) ≠ 0 := by
  rw [trim_gt]
  intro hh
  have hi (n : ℕ) : ∀ᵐ x, ‖u x‖ ≤ ‖shift (n*t) u x‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hm := (measurePreserving_sub_right volume t).quasiMeasurePreserving.ae ih
      filter_upwards [hh, shift_ae t u, shift_ae t (shift (n*t) u), hm] with x hx h1 h2 h3
      rw [Nat.cast_succ, add_mul, one_mul, add_comm, ← shift_trans, h2]
      rw [h1] at hx
      exact hx.trans h3
  obtain ⟨R, _, hR⟩ := trim_far hf hu
  obtain ⟨n, hn⟩ := exists_nat_gt (R/|t|)
  have ht' : R < |(n:ℝ)*t| := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact (div_lt_iff₀ (abs_pos.mpr ht)).mp hn
  have hpos := (half_pos (norm_pos_iff.mpr hu)).trans_le (hR _ ht')
  exact trim_gt.mp (norm_pos_iff.mp hpos) (hi n)

theorem trim_gap (hf : p ≠ ∞) {u : L 𝕜 p} (hu : u ≠ 0) {d : ℝ} (hd : 0 < d) :
    ∃ m : ℝ, 0 < m ∧ ∀ t : ℝ, d ≤ |t| → m ≤ ‖trim u (shift t u)‖ := by
  obtain ⟨R,hR,hr⟩ := trim_far hf hu
  let S := Icc (-(R+d)) (R+d) ∩ {t : ℝ | d ≤ |t|}
  have hs : IsCompact S := isCompact_Icc.inter_right (isClosed_le continuous_const continuous_id.abs)
  have hn : d ∈ S := ⟨⟨by linarith, by linarith⟩, le_abs_self d⟩
  have hc : Continuous (fun t : ℝ => ‖trim u (shift t u)‖) := by
    rw [continuous_iff_continuousAt]
    intro t
    have hh := ShowcaseProofs.continuous_translate hf u
    exact (trim_tendsto tendsto_const_nhds (hh.tendsto t)).norm
  obtain ⟨t, ht, hm⟩ := hs.exists_isMinOn ⟨d,hn⟩ hc.continuousOn
  have hne : t ≠ 0 := abs_pos.mp (hd.trans_le ht.2)
  refine ⟨min (‖u‖/2) ‖trim u (shift t u)‖, lt_min (half_pos (norm_pos_iff.mpr hu))
    (norm_pos_iff.mpr (trim_shift_ne hf hu hne)), ?_⟩
  intro a ha
  rcases le_or_gt |a| R with h | h
  · exact (min_le_right _ _).trans (hm (show a ∈ S from
      ⟨abs_le.mp (by linarith), ha⟩))
  · exact (min_le_left _ _).trans (hr a h)
