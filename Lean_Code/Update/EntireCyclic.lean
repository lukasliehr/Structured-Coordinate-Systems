module

public import Lean_Code.Update.EntireSeed
public import Lean_Code.ShowcaseProofs.D.TranslateSpanDensity

@[expose] public section

/-! Cyclicity of the entire centers.

The frequency separation, spectral inversion and scalar descent arguments
below are adapted from the archive's D.TranslateFourierAnalytic,
D.TranslateSpanSpectralInverse and D.TranslateSpanDensity. Compact support
there supplies differentiability of the Fourier extension. Here all real
exponential moments supply it via the complex moment generating function. -/

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace SCSUpdate.Density.Entire
open Finset StructuredBases ShowcaseProofs ShowcaseProofs.D
open scoped FourierTransform SchwartzMap Convolution

theorem diff_transform {v : ℝ → ℂ} {even : Bool} (T : Seed even)
    (hv : v =ᵐ[volume] fun x => (T.v x : ℂ)) :
    Differentiable ℂ (translateFourierEntire v) := by
  let ν : Measure ℝ := volume.withDensity fun x => ENNReal.ofReal (T.v x)
  have hm := T.good.continuous.measurable.ennreal_ofReal
  have ht : ∀ᵐ x, ENNReal.ofReal (T.v x) < ∞ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hi : ProbabilityTheory.integrableExpSet id ν = Set.univ := by
    refine eq_univ_of_forall fun t => ?_
    change Integrable (fun x => Real.exp (t*x)) ν
    rw [show ν = _ from rfl, integrable_withDensity_iff_integrable_smul' hm ht]
    simpa only [ENNReal.toReal_ofReal (T.good.nonneg _), smul_eq_mul] using T.good.moments t
  have hd : Differentiable ℂ (ProbabilityTheory.complexMGF id ν) := by
    intro z
    have hz : z ∈ {z : ℂ | z.re ∈ interior (ProbabilityTheory.integrableExpSet id ν)} := by
      simp [hi]
    exact (ProbabilityTheory.differentiableOn_complexMGF z hz).differentiableAt
      ((isOpen_interior.preimage Complex.continuous_re).mem_nhds hz)
  let c : ℂ := -(2 * Real.pi * Complex.I)
  have he : translateFourierEntire v = fun z => ProbabilityTheory.complexMGF id ν (c*z) := by
    funext z
    unfold ProbabilityTheory.complexMGF ν
    rw [integral_withDensity_eq_integral_toReal_smul hm ht]
    change (∫ x, Complex.exp (((-(2 * Real.pi * x) : ℝ) : ℂ) * Complex.I * z) * v x) = _
    apply integral_congr_ae
    filter_upwards [hv] with x hx
    simp only [hx, id_eq, ENNReal.toReal_ofReal (T.good.nonneg x),
      Complex.real_smul, c, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat]
    rw [mul_comm]
    congr 2
    ring
  rw [he]
  exact hd.comp (differentiable_id.const_mul _)


private theorem transform_zeros {v : ℝ → ℂ} (hv : Integrable v)
    (hv₀ : ¬∀ᵐ x ∂volume, v x = 0) (hd : Differentiable ℂ (translateFourierEntire v))
    {K : Set ℝ} (hK : IsCompact K) : (K ∩ {x | 𝓕 v x = 0}).Finite := by
  have ha : AnalyticOnNhd ℂ (translateFourierEntire v) univ := fun z _ => hd.analyticAt z
  have hn : ¬EqOn (translateFourierEntire v) 0 univ := by
    intro he
    apply hv₀
    apply ae_eq_zero_of_translateFourier_eq_zero hv
    funext x
    rw [← translateFourierEntire_ofReal]
    exact he (mem_univ (x : ℂ))
  have hcz := (ha.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ).resolve_left hn
  let S := ((↑) : ℝ → ℂ) '' K
  have hS : IsCompact S := hK.image Complex.continuous_ofReal
  have hs := hS.finite_sdiff_of_mem_codiscreteWithin
    ((Filter.codiscreteWithin_mono (subset_univ S)) hcz)
  refine (hs.preimage Complex.ofReal_injective.injOn).subset ?_
  rintro x ⟨hx, hF⟩
  exact ⟨⟨x, hx, rfl⟩, fun hn => hn ((translateFourierEntire_ofReal v x).trans hF)⟩


private theorem transform_smooth {v : ℝ → ℂ} (hd : Differentiable ℂ (translateFourierEntire v)) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (𝓕 v) := by
  have ha : AnalyticOnNhd ℂ (translateFourierEntire v) univ := fun z _ => hd.analyticAt z
  have hs : ContDiff ℂ ((⊤ : ℕ∞) : WithTop ℕ∞) (translateFourierEntire v) := ha.contDiff
  rw [show 𝓕 v = translateFourierEntire v ∘ Complex.ofRealCLM from
    funext fun x => (translateFourierEntire_ofReal v x).symm]
  exact (hs.restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff

private theorem smooth_fourierQuotient (F : 𝓢(ℝ, ℂ)) {v : ℝ → ℂ}
    (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (𝓕 v))
    (hF : ∀ x ∈ tsupport (F : ℝ → ℂ), 𝓕 v x ≠ 0) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => F x / 𝓕 v x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport (F : ℝ → ℂ)
  · have hn := hF x hx
    change ContDiffAt ℝ _ (fun y => F y * (𝓕 v y)⁻¹) x
    have hinv : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => (𝓕 v y)⁻¹) x :=
      ((contDiffAt_inv ℂ hn).restrict_scalars ℝ).comp x hs.contDiffAt
    exact F.smooth'.contDiffAt.mul hinv
  · apply contDiffAt_const (c := (0 : ℂ)) |>.congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport (f := (F : ℝ → ℂ))).isOpen_compl.mem_nhds hx] with y hy
    simp [image_eq_zero_of_notMem_tsupport hy]

private theorem fourierQuotient_mul (F : 𝓢(ℝ, ℂ)) {v : ℝ → ℂ}
    (hF : ∀ x ∈ tsupport (F : ℝ → ℂ), 𝓕 v x ≠ 0) (x : ℝ) :
    F x / 𝓕 v x * 𝓕 v x = F x := by
  by_cases hx : x ∈ tsupport (F : ℝ → ℂ)
  · exact div_mul_cancel₀ _ (hF x hx)
  · simp [image_eq_zero_of_notMem_tsupport hx]

private theorem spectral_span {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (v : LebesgueLp ℂ p) (hv : Integrable (v : ℝ → ℂ))
    (hd : Differentiable ℂ (translateFourierEntire (v : ℝ → ℂ)))
    (G : 𝓢(ℝ, ℂ)) (hc : HasCompactSupport ((𝓕 G : 𝓢(ℝ, ℂ)) : ℝ → ℂ))
    (hne : ∀ x ∈ tsupport ((𝓕 G : 𝓢(ℝ, ℂ)) : ℝ → ℂ), 𝓕 (v : ℝ → ℂ) x ≠ 0) :
    G.toLp p volume ∈ translateSpan v := by
  let F := 𝓕 G
  let W (x : ℝ) := F x / 𝓕 (v : ℝ → ℂ) x
  have hW : HasCompactSupport W := HasCompactSupport.of_support_subset_isCompact hc
    (fun x hx => subset_closure (show F x ≠ 0 from fun he => hx (show W x = 0 by simp [W, he])))
  let S := hW.toSchwartzMap (smooth_fourierQuotient F (transform_smooth hd) hne)
  let H := 𝓕⁻ S
  let f := (H : ℝ → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ] (v : ℝ → ℂ)
  have hHi : Integrable (H : ℝ → ℂ) := H.integrable
  have hf : Integrable f := hHi.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hv
  have hFourier (x : ℝ) : 𝓕 f x = (𝓕 G) x := by
    rw [show 𝓕 f x = _ from Real.fourier_mul_convolution_eq hHi hv x, ← SchwartzMap.fourier_coe,
      FourierTransform.fourier_fourierInv_eq]
    exact fourierQuotient_mul F hne x
  have hz : 𝓕 (f - (G : ℝ → ℂ)) = 0 := by
    funext x
    simp_rw [Real.fourier_real_eq_integral_exp_smul]
    simp only [Pi.sub_apply, smul_sub, Pi.zero_apply]
    rw [integral_sub]
    · rw [← Real.fourier_real_eq_integral_exp_smul, ← Real.fourier_real_eq_integral_exp_smul,
        ← SchwartzMap.fourier_coe, hFourier, sub_self]
    · exact hf.bdd_mul (c := 1) (by fun_prop)
        (Eventually.of_forall fun _ => (Complex.norm_exp_ofReal_mul_I _).le)
    · have hGi : Integrable (G : ℝ → ℂ) := G.integrable
      exact hGi.bdd_mul (c := 1) (by fun_prop)
        (Eventually.of_forall fun _ => (Complex.norm_exp_ofReal_mul_I _).le)
  have hconv : f =ᵐ[volume] G := (ae_eq_zero_of_translateFourier_eq_zero (hf.sub G.integrable) hz).mono
    fun x hx => sub_eq_zero.mp hx
  rw [← integral_smul_translate_eq_of_convolution hp v hv H G hconv]
  exact integral_smul_translate_mem hp v H H.continuous H.integrable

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

private theorem complex_span {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p.toReal)
    (v : LebesgueLp ℂ p) (hv : Integrable (v : ℝ → ℂ)) (hv₀ : v ≠ 0)
    (hdiff : Differentiable ℂ (translateFourierEntire (v : ℝ → ℂ))) :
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
    have hZ := transform_zeros hv
      (fun h => hv₀ (Lp.eq_zero_iff_ae_eq_zero.mpr h)) hdiff (K := K) hf
    let S := hZ.toFinset
    obtain ⟨d, hd, hsep⟩ := exists_frequency_separation S
    let δ (n : ℕ) : ℝ := d / ((n : ℝ) + 1)
    have hd₀ (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
    have hd₁ (n : ℕ) : δ n ≤ d := div_le_self hd.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
    let F (n : ℕ) := translateFrequencyRemove f S (δ n) (hd₀ n)
    have hmem (n : ℕ) : (F n).toLp p volume ∈ translateSpan v := by
      have hK := tsupport_translateFrequencyRemove_subset f S (δ n) (hd₀ n)
      refine spectral_span hp' v hv hdiff (F n)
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

private theorem realPart_smul_translate_complexify {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (a : ℝ) (z : ℂ) (v : LebesgueLp ℝ p) :
    realPartLp p volume (z • ShowcaseProofs.translate a (complexifyLp p volume v)) = z.re • ShowcaseProofs.translate a v := by
  apply Lp.ext
  have hc := translate_ae_congr a (complexifyLp p volume v) (complexifyLp_ae v)
  filter_upwards [realPartLp_ae (z • ShowcaseProofs.translate a (complexifyLp p volume v)),
    Lp.coeFn_smul z (ShowcaseProofs.translate a (complexifyLp p volume v)), hc,
    Lp.coeFn_smul z.re (ShowcaseProofs.translate a v), translate_ae a v] with x h₁ h₂ h₃ h₄ h₅
  rw [h₁, h₂, h₄]
  simp only [Pi.smul_apply, smul_eq_mul, h₃, h₅, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]


theorem Seed.cyclic {even : Bool} (T : Seed even) : Cyclic T.v := by
  intro p _ hp v he
  let w := complexifyLp p volume v
  have hws : (w : ℝ → ℂ) =ᵐ[volume] fun x => (T.v x : ℂ) :=
    (complexifyLp_ae v).trans (he.mono fun _ hx => congrArg Complex.ofReal hx)
  have hw : w ≠ 0 := by
    intro hz
    obtain ⟨x, hx, hy⟩ := (hws.and (Lp.eq_zero_iff_ae_eq_zero.mp hz)).exists
    exact (T.pos x).ne' (Complex.ofReal_eq_zero.mp (hx.symm.trans hy))
  have hi : Integrable (w : ℝ → ℂ) := T.good.integrable.ofReal.congr hws.symm
  have hspan := complex_span hp w hi hw (diff_transform T hws)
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

end SCSUpdate.Density.Entire
