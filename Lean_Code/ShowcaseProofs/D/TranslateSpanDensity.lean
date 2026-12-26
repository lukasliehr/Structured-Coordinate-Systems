module

public import Lean_Code.ShowcaseProofs.D.TranslateFrequencyHoles
public import Lean_Code.ShowcaseProofs.D.StageData
public import Lean_Code.Basis.RealScalars

@[expose] public section

/-! Completeness of all translates of a nonzero compactly supported function. -/

noncomputable section
open MeasureTheory Filter Finset Set StructuredBases
open scoped ENNReal SchwartzMap FourierTransform Topology

namespace ShowcaseProofs.D

private theorem exists_frequency_separation (S : Finset ℝ) :
    ∃ d > (0 : ℝ), ∀ a ∈ S, ∀ b ∈ S, b ≠ a → d + d ≤ |b-a| := by
  let T := (S ×ˢ S).filter (fun z => z.2 ≠ z.1)
  by_cases hT : T.Nonempty
  · obtain ⟨x, hx, hmin⟩ := exists_min_image T (fun z => |z.2 - z.1|) hT
    have hx' : x.2 ≠ x.1 := (mem_filter.mp hx).2
    refine ⟨|x.2 - x.1| / 2, by positivity, ?_⟩
    intro a ha b hb hba
    have h := hmin (a,b) (mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩, hba⟩)
    linarith
  · refine ⟨1, zero_lt_one, fun a ha b hb hba => ?_⟩
    exact (hT ⟨(a,b), mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩, hba⟩⟩).elim

theorem translateSpan_eq_top_complex {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p.toReal)
    (v : LebesgueLp ℂ p) (hv : Integrable (v : ℝ → ℂ)) (hv₀ : v ≠ 0)
    {R : ℝ} (hR : 0 ≤ R) (hvs : ∀ᵐ x ∂volume, R < |x| → v x = 0) :
    translateSpan v = ⊤ := by
  classical
  have hp' : p ≠ ⊤ := by
    intro h
    rw [h, ENNReal.toReal_top] at hp
    norm_num at hp
  have hclosed : IsClosed (translateSpan v : Set (LebesgueLp ℂ p)) :=
    Submodule.isClosed_topologicalClosure _
  have hband (f : 𝓢(ℝ, ℂ)) (hf : HasCompactSupport ((𝓕 f : 𝓢(ℝ, ℂ)) : ℝ → ℂ)) :
      f.toLp p volume ∈ translateSpan v := by
    let K := tsupport ((𝓕 f : 𝓢(ℝ, ℂ)) : ℝ → ℂ)
    have hZ := finite_translateFourier_zeros_in_compact hv
      (fun h => hv₀ (Lp.eq_zero_iff_ae_eq_zero.mpr h)) hR hvs (K := K) hf
    let S := hZ.toFinset
    obtain ⟨d, hd, hsep⟩ := exists_frequency_separation S
    let δ (n : ℕ) : ℝ := d / ((n : ℝ) + 1)
    have hd₀ (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
    have hd₁ (n : ℕ) : δ n ≤ d := div_le_self hd.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
    let F (n : ℕ) := translateFrequencyRemove f S (δ n) (hd₀ n)
    have hmem (n : ℕ) : (F n).toLp p volume ∈ translateSpan v := by
      have hK := tsupport_translateFrequencyRemove_subset f S (δ n) (hd₀ n)
      refine fourierSupported_mem_translateSpan hp' v hv hR hvs (F n)
        (hf.of_isClosed_subset (isClosed_tsupport _) hK) ?_
      intro x hx hxZ
      have hxS : x ∈ S := hZ.mem_toFinset.mpr ⟨hK hx, hxZ⟩
      exact notMem_tsupport_translateFrequencyRemove (f := f) (hd₀ n) hxS (fun b hb hba => by
        linarith [hsep x hxS b hb hba, hd₁ n]) hx
    have hδ : Tendsto δ atTop (𝓝 0) := by
      simpa only [δ, Function.comp_def, Nat.cast_add, Nat.cast_one] using
        (tendsto_const_div_atTop_nhds_zero_nat d).comp (tendsto_add_atTop_nat 1)
    let e := 1 - p.toReal⁻¹
    have he : 0 < e := sub_pos.mpr (inv_lt_one_of_one_lt₀ hp)
    have hlim := (hδ.rpow_const_nhds_zero he).const_mul (∫ x, ‖f x‖)
    have hlim' := ((hlim.mul_const ‖(𝓕⁻ translateFrequencyCutoff).toLp p volume‖).const_mul (S.card : ℝ))
    have hclose : Tendsto (fun n => (F n).toLp p volume) atTop (𝓝 (f.toLp p volume)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero' (g := fun n => (S.card : ℝ) * ((∫ x, ‖f x‖) * δ n ^ e *
        ‖(𝓕⁻ translateFrequencyCutoff).toLp p volume‖))
        (Eventually.of_forall fun _ => dist_nonneg) (Eventually.of_forall fun n => ?_) ?_
      · rw [dist_comm, dist_eq_norm]
        exact norm_translateFrequencyRemove_sub_le (zero_lt_one.trans hp) hp' f S _ (hd₀ n)
      · simpa only [mul_zero, zero_mul] using hlim'
    exact hclosed.mem_of_tendsto hclose (Eventually.of_forall hmem)
  let E : 𝓢(ℝ, ℂ) →L[ℝ] LebesgueLp ℂ p := SchwartzMap.toLpCLM ℝ ℂ p volume
  have hE : DenseRange E := SchwartzMap.denseRange_toLpCLM hp'
  apply top_unique
  intro f _
  exact hE.induction_on f hclosed fun g =>
    hclosed.mem_of_tendsto (tendsto_translateBandlimitedApprox hp' g) (Eventually.of_forall fun n =>
      hband _ (translateBandlimitedApprox_hasCompactSupport g n))

private theorem integrable_of_ae_boundedSupport {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (v : LebesgueLp ℂ p) {R : ℝ} (hvs : ∀ᵐ x ∂volume, R < |x| → v x = 0) :
    Integrable (v : ℝ → ℂ) := by
  let K : Set ℝ := Icc (-R) R
  have hi : IntegrableOn (v : ℝ → ℂ) K :=
    ((Lp.memLp v).locallyIntegrable (Fact.out : 1 ≤ p)).integrableOn_isCompact isCompact_Icc
  apply (hi.integrable_indicator measurableSet_Icc).congr
  filter_upwards [hvs] with x hx
  by_cases h : x ∈ K
  · exact indicator_of_mem h _
  · rw [indicator_of_notMem h]
    exact (hx (lt_of_not_ge fun h' => h (abs_le.mp h'))).symm

private theorem realPart_smul_translate_complexify {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (a : ℝ) (z : ℂ) (v : LebesgueLp ℝ p) :
    realPartLp p volume (z • translate a (complexifyLp p volume v)) = z.re • translate a v := by
  apply Lp.ext
  have hc := translate_ae_congr a (complexifyLp p volume v) (complexifyLp_ae v)
  filter_upwards [realPartLp_ae (z • translate a (complexifyLp p volume v)),
    Lp.coeFn_smul z (translate a (complexifyLp p volume v)), hc,
    Lp.coeFn_smul z.re (translate a v), translate_ae a v] with x h₁ h₂ h₃ h₄ h₅
  rw [h₁, h₂, h₄]
  simp only [Pi.smul_apply, smul_eq_mul, h₃, h₅, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]

theorem translateSpan_eq_top_real {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p.toReal)
    (v : RealLp p) (hv : v ≠ 0) (hs : HasBoundedSupport v) : translateSpan v = ⊤ := by
  obtain ⟨a, b, hs⟩ := hs
  let R := max |a| |b|
  have hR : 0 ≤ R := (abs_nonneg a).trans (le_max_left _ _)
  let w := complexifyLp p volume v
  have hw : w ≠ 0 := by
    intro h
    apply hv
    have := congrArg (realPartLp p volume) h
    simpa only [w, realPartLp_complexifyLp, map_zero] using this
  have hws : ∀ᵐ x ∂volume, R < |x| → w x = 0 := by
    filter_upwards [hs, complexifyLp_ae v] with x hx hwx
    intro hxR
    have hout : x ∉ Icc a b := by
      intro hin
      have ha := (abs_nonneg a).trans (le_max_left |a| |b|)
      have ha' : |a| ≤ R := le_max_left _ _
      have hb' : |b| ≤ R := le_max_right _ _
      have hx' : |x| ≤ R := abs_le.mpr ⟨by linarith [hin.1, neg_abs_le a], by linarith [hin.2, le_abs_self b]⟩
      exact hxR.not_ge hx'
    exact hwx.trans (by rw [hx hout, Complex.ofReal_zero])
  have hspan := translateSpan_eq_top_complex hp w (integrable_of_ae_boundedSupport w hws) hw hR hws
  let E := translateSpan v
  let Q : Submodule ℂ (LebesgueLp ℂ p) :=
    { carrier := { f | ∀ z : ℂ, realPartLp p volume (z • f) ∈ E }
      zero_mem' := fun z => by simp
      add_mem' := fun hf hg z => by rw [smul_add, map_add]; exact E.add_mem (hf z) (hg z)
      smul_mem' := fun z f hf b => by rw [smul_smul]; exact hf (b*z) }
  have hQ : IsClosed (Q : Set (LebesgueLp ℂ p)) := by
    change IsClosed {f | ∀ z : ℂ, realPartLp p volume (z • f) ∈ E}
    rw [show {f | ∀ z : ℂ, realPartLp p volume (z • f) ∈ E} =
      ⋂ z : ℂ, (fun f => realPartLp p volume (z • f)) ⁻¹' E from by ext f; simp]
    exact isClosed_iInter fun z => (Submodule.isClosed_topologicalClosure _).preimage
      ((realPartLp p volume).continuous.comp (continuous_const_smul z))
  have hle : translateSpan w ≤ Q := by
    apply Submodule.topologicalClosure_minimal _ _ hQ
    apply Submodule.span_le.mpr
    rintro _ ⟨a, rfl⟩ z
    rw [show w = complexifyLp p volume v from rfl, realPart_smul_translate_complexify]
    exact E.smul_mem _ (translate_mem_translateSpan v a)
  apply top_unique
  intro f _
  have hg : complexifyLp p volume f ∈ Q := hle (by rw [hspan]; exact Submodule.mem_top)
  have h1 := hg (1 : ℂ)
  rwa [one_smul, realPartLp_complexifyLp] at h1

end ShowcaseProofs.D
