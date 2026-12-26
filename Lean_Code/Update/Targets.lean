module

public import Lean_Code.Update.PowerNorm
public import Lean_Code.PositiveBiorthogonal.BasicLp

@[expose] public section

/-! A single countable collection of targets for every finite exponent. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace SCSUpdate.Density
variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

def window (R : ℕ) := Icc (-(R:ℝ)) R

lemma wm (R : ℕ) : MeasurableSet (window R) := measurableSet_Icc
lemma wf (R : ℕ) : volume (window R) ≠ ∞ := by simp [window]

def clip (R : ℕ) (u : C(ℝ,ℝ)) : Raw := (window R).indicator u

lemma clip_all (R : ℕ) (u : C(ℝ,ℝ)) : AllLp (clip R u) := by
  intro t _
  have compact : IsCompact (window R) := isCompact_Icc
  obtain ⟨M,hM⟩ := (compact.image u.continuous).isBounded.exists_norm_le
  have : IsFiniteMeasure (volume.restrict (window R)) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact lt_top_iff_ne_top.mpr (wf R)⟩
  apply (memLp_indicator_iff_restrict (wm R).nullMeasurableSet).mpr
  exact MemLp.of_bound u.continuous.aestronglyMeasurable M
    ((ae_restrict_mem (wm R)).mono fun x hx => hM _ ⟨x,hx,rfl⟩)

def bank (R i : ℕ) := clip R (TopologicalSpace.denseSeq C(ℝ,ℝ) i)

def Request (R : ℕ) := {i : ℕ // ¬ bank R i =ᵐ[volume] 0}

instance (R : ℕ) : Countable (Request R) := by unfold Request; infer_instance

lemma valid (R : ℕ) (i : Request R) : TestTarget R (bank R i.val) := by
  have h := clip_all R (TopologicalSpace.denseSeq C(ℝ,ℝ) i.val)
  refine ⟨i.property, h ∞ le_top, h, Eventually.of_forall fun x hx => ?_⟩
  exact indicator_of_notMem (s := window R) (fun hin => hx.not_ge (abs_le.mpr hin)) _

def clipLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (R : ℕ) (u : C(ℝ,ℝ)) : L ℝ p :=
  (clip_all R u p Fact.out).toLp _

lemma clip_ae (R : ℕ) (u : C(ℝ,ℝ)) :
    (clipLp p R u : Raw) =ᵐ[volume] clip R u := (clip_all R u p Fact.out).coeFn_toLp

lemma clip_continuous (R : ℕ) : Continuous (clipLp p R) := by
  let z := indicatorConstLp p (wm R) (wf R) (1:ℝ)
  rw [continuous_iff_continuousAt]
  intro f
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let t := ε / (‖z‖+1)
  have ht : 0 < t := by unfold t; positivity
  have hsmall : t * ‖z‖ < ε := by
    have e : t * (‖z‖+1) = ε := div_mul_cancel₀ _ (by positivity)
    linarith
  have hconv := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp
    (show Tendsto id (𝓝 f) (𝓝 f) from tendsto_id) (window R) (by exact isCompact_Icc)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hconv t ht] with g hg
  rw [dist_comm, dist_eq_norm]
  have hcomp : ‖clipLp p R f - clipLp p R g‖ ≤ ‖t • z‖ := by
    apply Lp.norm_le_norm_of_ae_le
    have hz : (z : Raw) =ᵐ[volume] (window R).indicator (fun _ => 1) := indicatorConstLp_coeFn
    filter_upwards [Lp.coeFn_sub (clipLp p R f) (clipLp p R g), Lp.coeFn_smul t z, hz,
      clip_ae (p := p) R f, clip_ae (p := p) R g] with x hx hs hz' hf' hg'
    rw [hx, hs, Pi.sub_apply, Pi.smul_apply, hz', hf', hg']
    unfold clip
    by_cases h : x ∈ window R
    · simpa only [indicator_of_mem h, smul_eq_mul, mul_one, Real.norm_of_nonneg ht.le,
        dist_eq_norm, id_eq] using (hg x h).le
    · simp [h]
  exact hcomp.trans_lt (by rwa [norm_smul, Real.norm_of_nonneg ht.le])

lemma normalize_dist (u v : L ℝ p) (hu : ‖u‖ = 1) (hv : v ≠ 0) :
    ‖‖v‖⁻¹ • v - u‖ ≤ 2*‖u-v‖ := by
  have h := norm_sub_le_norm_sub_add_norm_sub (‖v‖⁻¹ • v) v u
  have e : ‖‖v‖⁻¹ • v - v‖ = |‖u‖ - ‖v‖| := by
    have eq : ‖v‖⁻¹ • v - v = (‖v‖⁻¹ - 1) • v := by rw [sub_smul, one_smul]
    have eq' : (‖v‖⁻¹ - 1) * ‖v‖ = 1 - ‖v‖ := by
      rw [sub_mul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv), one_mul]
    rw [eq, norm_smul, Real.norm_eq_abs, hu, ← eq', abs_mul, abs_of_nonneg (norm_nonneg v)]
  rw [e, norm_sub_rev v u] at h
  linarith [abs_norm_sub_norm_le u v]


lemma approx_continuous (hp : p < ∞) (x : L ℝ p) {ε : ℝ} (he : 0 < ε) :
    ∃ (f : C(ℝ,ℝ)) (u : L ℝ p), HasCompactSupport f ∧ u =ᵐ[volume] f ∧ ‖x-u‖ < ε := by
  obtain ⟨f,hs,hle,hc,hm⟩ :=
    (Lp.memLp x).exists_hasCompactSupport_eLpNorm_sub_le hp.ne
      (ENNReal.ofReal_pos.mpr (half_pos he)).ne'
  refine ⟨⟨f,hc⟩,hm.toLp f,hs,hm.coeFn_toLp,?_⟩
  rw [← dist_eq_norm, Lp.dist_def, eLpNorm_congr_ae (Filter.EventuallyEq.rfl.sub hm.coeFn_toLp)]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_lt
    ((ENNReal.toReal_ofReal (half_pos he).le).trans_lt (half_lt_self he))

lemma dense_targets {R : ℕ} (hf : p < ∞) {x : L ℝ p} (hx : Target R x)
    {ε : ℝ} (he : 0 < ε) : ∃ (i : Request R) (y : L ℝ p),
      y =ᵐ[volume] bank R i.val ∧ ‖‖y‖⁻¹ • y - x‖ < ε := by
  let d := min ε 1 / 4
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨f,u,_,hu,hfu⟩ := approx_continuous hf x (half_pos hd)
  have hc : ‖x - clipLp p R f‖ < d/2 := by
    refine lt_of_le_of_lt (Lp.norm_le_norm_of_ae_le ?_) hfu
    filter_upwards [Lp.coeFn_sub x (clipLp p R f), Lp.coeFn_sub x u, clip_ae (p := p) R f, hu,
      hx.2] with t ht he hclip hft hx'
    rw [ht, he, Pi.sub_apply, Pi.sub_apply, hclip, hft]
    unfold clip
    by_cases h : t ∈ window R
    · simp [h]
    · have htt := hx' (lt_of_not_ge (fun h' => h (abs_le.mp h')))
      simp [h,htt]
  have hball : {g | dist (clipLp p R g) (clipLp p R f) < d/2} ∈ 𝓝 f :=
    (clip_continuous (p := p) R).continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ (half_pos hd))
  obtain ⟨g, hg, ⟨i,rfl⟩⟩ := mem_closure_iff_nhds.mp
    (TopologicalSpace.denseRange_denseSeq C(ℝ,ℝ) f) _ hball
  let y := clipLp p R (TopologicalSpace.denseSeq C(ℝ,ℝ) i)
  have hy : ‖x-y‖ < d := by
    change dist y (clipLp p R f) < d/2 at hg
    rw [dist_comm, dist_eq_norm] at hg
    linarith [norm_sub_le_norm_sub_add_norm_sub x (clipLp p R f) y]
  have hy0 : y ≠ 0 := by
    intro hy0
    rw [hy0,sub_zero,hx.1] at hy
    unfold d at hy
    linarith [min_le_right ε 1]
  have hy' : (y : Raw) =ᵐ[volume] bank R i := clip_ae _ _
  have hn : ¬ bank R i =ᵐ[volume] 0 := fun h =>
    hy0 (Lp.eq_zero_iff_ae_eq_zero.mpr (hy'.trans h))
  refine ⟨⟨i,hn⟩,y,hy', (normalize_dist _ _ hx.1 hy0).trans_lt ?_⟩
  unfold d at hy
  linarith [min_le_left ε 1]

end SCSUpdate.Density
