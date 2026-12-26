module

public import Lean_Code.Update.Dual

@[expose] public section

/-! Local divergence for represented Schauder bases. Testing an expansion against
indicators on shrinking intervals forces divergence with the L¹ weights. For a
positive basis the signed differences have convergent integrals on each sublevel. -/

noncomputable section
open MeasureTheory Filter StructuredBases ShowcaseProofs Set
open PositiveBiorthogonal (pairing representedFunctional representedFunctional_apply pairing_comm)
open scoped ENNReal Topology ComplexOrder
namespace SCSUpdate
namespace LocalSeries

variable {𝕜 : Type} [RCLike 𝕜] {p q : ℝ≥0∞}
variable {I A : Set ℝ}

def weight (I : Set ℝ) (f : L 𝕜 p) : ℝ := ∫ x in I, ‖f x‖

theorem weight_nonneg (I : Set ℝ) (f : L 𝕜 p) : 0 ≤ weight I f :=
  integral_nonneg fun _ => norm_nonneg _

variable [Fact (1 ≤ p)]

theorem integrable (hI : volume I ≠ ∞) (f : L 𝕜 p) : Integrable f (volume.restrict I) := by
  let : IsFiniteMeasure (volume.restrict I) := isFiniteMeasure_restrict.mpr hI
  exact ((Lp.memLp f).restrict I).integrable (Fact.out : 1 ≤ p)

theorem weight_mono (hI : volume I ≠ ∞) (hAI : A ⊆ I) (f : L 𝕜 p) :
    weight A f ≤ weight I f :=
  setIntegral_mono_set (integrable hI f).norm (Eventually.of_forall fun _ => norm_nonneg _)
    (Eventually.of_forall fun _ hx => hAI hx)

theorem weight_le (hI : volume I ≠ ∞) (hr : 0 ≤ 1 - 1 / p.toReal) (f : L 𝕜 p) :
    weight I f ≤ ‖restrictLp I f‖ * volume.real I ^ (1 - 1 / p.toReal) := by
  have hm := (Lp.memLp f).restrict I
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (Fact.out : 1 ≤ p) hm.aestronglyMeasurable
  rw [Measure.restrict_apply_univ, ENNReal.toReal_one, div_one] at h
  rw [weight, integral_norm_eq_lintegral_enorm hm.aestronglyMeasurable, ← eLpNorm_one_eq_lintegral_enorm hm.aestronglyMeasurable,
    Lp.norm_def, eLpNorm_congr_ae (restrictLp_ae _ _), measureReal_def,
    ENNReal.toReal_rpow, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hm.eLpNorm_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hr hI)) h

omit [Fact (1 ≤ p)] in
theorem indicator_pairing (hA : MeasurableSet A) (hf : volume A ≠ ∞) (f : L 𝕜 q) :
    pairing (indicatorConstLp p hA hf (1 : 𝕜)) f = ∫ x in A, f x := by
  rw [pairing, ← integral_indicator hA]
  apply integral_congr_ae
  filter_upwards [indicatorConstLp_coeFn (p := p) (hs := hA) (hμs := hf) (c := (1 : 𝕜))]
    with x hx
  by_cases h : x ∈ A <;> simp [hx, h]

variable [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q]
variable {b : B 𝕜 p} {γ : ℕ → L 𝕜 q}

/-- Pair the expansion of the indicator of A with the indicator of a larger set. -/
theorem tendsto_test (hγ : Represents b γ) (hI : MeasurableSet I) (hf : volume I ≠ ∞)
    (hA : MeasurableSet A) (hAI : A ⊆ I) :
    Tendsto (fun n => ∑ i ∈ Finset.range n, (∫ x in A, γ i x) * (∫ y in I, b i y))
      atTop (𝓝 (volume.real A : 𝕜)) := by
  let f := indicatorConstLp p hA (ne_top_of_le_ne_top hf (measure_mono hAI)) (1 : 𝕜)
  let φ := representedFunctional (p := p) (indicatorConstLp q hI hf (1 : 𝕜))
  have hφ (x : L 𝕜 p) : φ x = ∫ y in I, x y := by
    rw [show φ x = _ from representedFunctional_apply _ x, pairing_comm, indicator_pairing]
  have hc (i : ℕ) : b.coord i f = ∫ x in A, γ i x :=
    (hγ i f).trans (indicator_pairing hA _ _)
  have he : φ f = (volume.real A : 𝕜) := by
    rw [hφ]
    unfold f
    rw [integral_congr_ae (ae_restrict_of_ae indicatorConstLp_coeFn),
      setIntegral_indicator hA, inter_eq_self_of_subset_right hAI, setIntegral_const,
      RCLike.real_smul_eq_coe_mul, mul_one]
  have ht := (φ.continuous.tendsto f).comp (tendsto_expansion b f)
  rw [he] at ht
  simp only [Function.comp_def, map_sum, map_smul, smul_eq_mul] at ht
  simpa only [hc, hφ] using ht

section Levels

variable {F : ℕ → ℝ → ℝ} {M : ℝ}

/-- The common sublevel of all finite partial sums. -/
def level (F : ℕ → ℝ → ℝ) (M : ℝ) : Set ℝ :=
  {x | ∀ n : ℕ, ∑ i ∈ Finset.range n, F i x ≤ M}

theorem measurable_level (hF : ∀ i, Measurable (F i)) (M : ℝ) : MeasurableSet (level F M) := by
  rw [level, ofPred_forall]
  exact MeasurableSet.iInter fun n => measurableSet_le
    (Finset.measurable_fun_sum _ fun i _ => hF i) measurable_const

theorem integral_le_of_level (hA : MeasurableSet A) (hf : volume A ≠ ∞)
    (hF : ∀ i, Integrable (F i) (volume.restrict A)) (h : A ⊆ level F M) (n : ℕ) :
    ∑ i ∈ Finset.range n, ∫ x in A, F i x ≤ volume.real A * M := by
  rw [← integral_finsetSum _ (fun i _ => hF i)]
  have he : volume.real A * M = ∫ _ in A, M := by rw [setIntegral_const, smul_eq_mul]
  rw [he]
  exact setIntegral_mono_on (integrable_finsetSum _ fun i _ => hF i) (integrableOn_const hf)
    hA fun _ hx => h hx n

theorem ae_outside_level (hI : MeasurableSet I) (hF : ∀ i, Measurable (F i)) (M : ℝ)
    (h : ∀ A ⊆ I, MeasurableSet A → A ⊆ level F M → volume A = 0) :
    ∀ᵐ x ∂volume.restrict I, x ∉ level F M := by
  rw [ae_iff]
  simp only [not_not]
  change (volume.restrict I) (level F M) = 0
  rw [Measure.restrict_apply (measurable_level hF M)]
  exact h _ inter_subset_right ((measurable_level hF M).inter hI) inter_subset_left

end Levels

/-- Each upper bound on the local weights over all subsets of I still forces a
partial sum greater than one half at almost every point of I. -/
theorem ae_large_partial (hγ : Represents b γ) (hI : MeasurableSet I) (hf : volume I ≠ ∞)
    (d : ℕ → ℝ) (hd : ∀ A ⊆ I, ∀ i, weight A (b i) ≤ d i) :
    ∀ᵐ x ∂volume.restrict I, x ∉ level (fun i y => d i * ‖γ i y‖) (1/2) := by
  refine ae_outside_level hI (fun i => measurable_const.mul
    (Lp.stronglyMeasurable (γ i)).norm.measurable) _ ?_
  intro A hAI hA h
  have ha := ne_top_of_le_ne_top hf (measure_mono hAI)
  have ht := (tendsto_test hγ hA ha hA (Subset.refl A)).norm
  rw [RCLike.norm_of_nonneg measureReal_nonneg] at ht
  have hle : volume.real A ≤ volume.real A * (1/2) := by
    refine le_of_tendsto ht (Eventually.of_forall fun n => ?_)
    refine (norm_sum_le _ _).trans (le_trans ?_ (integral_le_of_level hA ha
      (fun i => (integrable ha (γ i)).norm.const_mul (d i)) h n))
    refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_mul, integral_const_mul, mul_comm]
    exact mul_le_mul ((norm_integral_le_integral_norm _).trans (hd A hAI i))
      (norm_integral_le_integral_norm _) (norm_nonneg _)
      ((weight_nonneg _ _).trans (hd A hAI i))
  by_contra hn
  have hpos : 0 < volume.real A := ENNReal.toReal_pos hn ha
  linarith

/-- On cells of length δ/2, cap the weights by the bound furnished by Hölder. -/
theorem ae_large_capped (hγ : Represents b γ) (hI : MeasurableSet I) (hf : volume I ≠ ∞)
    (hr : 0 ≤ 1 - 1 / p.toReal) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ x ∂volume.restrict I, x ∉ level (fun i y =>
      min (weight I (b i)) (‖b i‖ * (δ / 2) ^ (1 - 1 / p.toReal)) * ‖γ i y‖) (1/2) := by
  apply (ae_restrict_iff' hI).mpr
  apply ae_from_cells hδ
  intro t
  let J := Ico t (t + δ/2)
  have hJ : MeasurableSet J := measurableSet_Ico
  have hj : volume J ≠ ∞ := by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top
  let d (i : ℕ) := min (weight I (b i)) (‖b i‖ * (δ / 2) ^ (1 - 1 / p.toReal))
  have hd (A : Set ℝ) (hA : A ⊆ I ∩ J) (i : ℕ) : weight A (b i) ≤ d i := by
    refine le_min (weight_mono hf (hA.trans inter_subset_left) _) ?_
    have hAJ := hA.trans inter_subset_right
    refine (weight_mono hj hAJ _).trans ((weight_le hj hr _).trans ?_)
    have hvol : volume.real J = δ / 2 := by
      rw [Real.volume_real_Ico, add_sub_cancel_left, max_eq_left (by positivity)]
    rw [hvol]
    exact mul_le_mul_of_nonneg_right (norm_restrictLp_le _ _) (by positivity)
  have h := ae_large_partial hγ (hI.inter hJ) (ne_top_of_le_ne_top hf
    (measure_mono inter_subset_left)) d hd
  apply (ae_restrict_iff' hJ).mpr
  filter_upwards [(ae_restrict_iff' (hI.inter hJ)).mp h] with x hx h1 h2
  exact hx ⟨h2, h1⟩

/-- Dominated convergence for series would send all the capped partial sums
uniformly to zero at a point of absolute summability. -/
theorem ae_absolute (hγ : Represents b γ) (hI : MeasurableSet I) (hf : volume I ≠ ∞)
    (hr : 0 < 1 - 1 / p.toReal) :
    ∀ᵐ x ∂volume.restrict I, ¬ Summable fun i => weight I (b i) * ‖γ i x‖ := by
  let δ (n : ℕ) := 1 / ((n : ℝ) + 1)
  have hδ (n : ℕ) : 0 < δ n := by unfold δ; positivity
  let t (n : ℕ) := (δ n / 2) ^ (1 - 1 / p.toReal)
  have ht : Tendsto t atTop (𝓝 0) := by
    have h0 : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [zero_div, Real.zero_rpow hr.ne'] using
      ((h0.div_const 2).rpow_const (Or.inr hr.le))
  filter_upwards [ae_all_iff.mpr fun n => ae_large_capped hγ hI hf hr.le (hδ n)] with x hx
  intro hs
  let F (n i : ℕ) := min (weight I (b i)) (‖b i‖ * t n) * ‖γ i x‖
  have hpos (n i : ℕ) : 0 ≤ F n i := by
    exact mul_nonneg (le_min (weight_nonneg _ _) (mul_nonneg (norm_nonneg _)
      (Real.rpow_nonneg (by have := hδ n; positivity) _))) (norm_nonneg _)
  have hbound (n i : ℕ) : F n i ≤ weight I (b i) * ‖γ i x‖ :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)
  have hlim (i : ℕ) : Tendsto (fun n => F n i) atTop (𝓝 0) := by
    have h := ((tendsto_const_nhds (x := weight I (b i))).min (ht.const_mul ‖b i‖)).mul_const
      ‖γ i x‖
    simpa only [mul_zero, min_eq_right (weight_nonneg _ _), zero_mul] using h
  have hsum : Tendsto (fun n => ∑' i, F n i) atTop (𝓝 0) := by
    have h := tendsto_tsum_of_dominated_convergence (f := F) (g := fun _ => 0) hs hlim
      (Eventually.of_forall fun n i => by rw [Real.norm_of_nonneg (hpos n i)]; exact hbound n i)
    simpa using h
  obtain ⟨n, hn⟩ := (hsum.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))).exists
  have hsn := hs.of_nonneg_of_le (hpos n) (hbound n)
  exact hx n fun k => (hsn.sum_le_tsum (Finset.range k) (fun i _ => hpos n i)).trans hn.le

section SignedSums

variable {F G : ℕ → ℝ → ℝ}

/-- Tonelli turns a bound for the integrals of the nonnegative partial sums
into almost everywhere summability. -/
theorem ae_summable_of_integrals {μ : Measure ℝ} (hF : ∀ i, Measurable (F i))
    (hpos : ∀ i x, 0 ≤ F i x) (hInt : ∀ i, Integrable (F i) μ)
    (hs : Summable fun i => ∫ x, F i x ∂μ) :
    ∀ᵐ x ∂μ, Summable fun i => F i x := by
  let f (i : ℕ) (x : ℝ) := ENNReal.ofReal (F i x)
  have hm (i : ℕ) : Measurable (f i) := (hF i).ennreal_ofReal
  have he (i : ℕ) : ∫⁻ x, f i x ∂μ = ENNReal.ofReal (∫ x, F i x ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal (hInt i) (Eventually.of_forall (hpos i))).symm
  have hfin : ∀ᵐ x ∂μ, (∑' i, f i x) < ∞ := by
    apply ae_lt_top (Measurable.tsum hm)
    rw [lintegral_tsum (fun i => (hm i).aemeasurable)]
    simp_rw [he]
    exact hs.tsum_ofReal_ne_top
  filter_upwards [hfin] with x hx
  simpa only [f, ENNReal.toReal_ofReal (hpos _ _)] using
    (ENNReal.summable_toReal (f := fun i => f i x) hx.ne)

/-- A perturbation whose integrated prefixes converge on every measurable
subset cannot turn an a.e. divergent nonnegative series into a summable one
on any set of positive measure. -/
theorem ae_not_summable_add (hI : MeasurableSet I) (hf : volume I ≠ ∞)
    (hF : ∀ i, Measurable (F i)) (hG : ∀ i, Measurable (G i)) (hpos : ∀ i x, 0 ≤ F i x)
    (hFi : ∀ i, IntegrableOn (F i) I) (hGi : ∀ i, IntegrableOn (G i) I)
    (hdiv : ∀ᵐ x ∂volume.restrict I, ¬ Summable fun i => F i x)
    (hlim : ∀ A ⊆ I, MeasurableSet A → ∃ z : ℝ,
      Tendsto (fun n => ∑ i ∈ Finset.range n, ∫ x in A, G i x) atTop (𝓝 z)) :
    ∀ᵐ x ∂volume.restrict I, ¬ Summable fun i => F i x + G i x := by
  have hM (M : ℕ) : ∀ᵐ x ∂volume.restrict I, x ∉ level (fun i y => F i y + G i y) M := by
    refine ae_outside_level hI (fun i => (hF i).add (hG i)) _ ?_
    intro A hAI hA h
    have ha := ne_top_of_le_ne_top hf (measure_mono hAI)
    have h1 (i) := ((hFi i).mono_set hAI).integrable
    have h2 (i) := ((hGi i).mono_set hAI).integrable
    obtain ⟨z, hz⟩ := hlim A hAI hA
    obtain ⟨C, hC⟩ := hz.neg.bddAbove_range
    have hs : Summable fun i => ∫ x in A, F i x := by
      refine summable_of_sum_range_le (c := volume.real A * M + C)
        (fun i => integral_nonneg (hpos i)) ?_
      intro n
      have hsum := integral_le_of_level hA ha (fun i => (h1 i).add (h2 i)) h n
      have hadd (i : ℕ) := integral_add (h1 i) (h2 i)
      change ∑ i ∈ Finset.range n, ∫ x in A, F i x + G i x ≤ volume.real A * M at hsum
      simp only [hadd, Finset.sum_add_distrib] at hsum
      have hb : -(∑ i ∈ Finset.range n, ∫ x in A, G i x) ≤ C := hC (mem_range_self n)
      linarith
    have has := ae_summable_of_integrals hF hpos h1 hs
    by_contra hn
    let : (ae (volume.restrict A)).NeBot := ae_restrict_neBot.mpr hn
    obtain ⟨x, hsx, hnsx⟩ := (has.and (ae_restrict_of_ae_restrict_of_subset hAI hdiv)).exists
    exact hnsx hsx
  filter_upwards [ae_all_iff.mpr hM] with x hx
  intro hs
  obtain ⟨C, hC⟩ := hs.hasSum.tendsto_sum_nat.bddAbove_range
  obtain ⟨M, hMC⟩ := exists_nat_gt C
  exact hx M fun n => (hC (mem_range_self n)).trans hMC.le

end SignedSums

theorem integral_of_positive (hpos : Positive b) (I : Set ℝ) (i : ℕ) :
    ∫ x in I, b i x = (weight I (b i) : 𝕜) := by
  rw [weight, ← integral_ofReal]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae ((positive_iff b).mp hpos i)] with x hx
  have he : b i x = (RCLike.re (b i x) : 𝕜) :=
    RCLike.ext (RCLike.ofReal_re _).symm (hx.2.trans (RCLike.ofReal_im _).symm)
  rw [he, RCLike.norm_of_nonneg hx.1]

/-- Positivity identifies the integrated weights with the scalar factors
in the real part of the expansion test. -/
theorem tendsto_test_real (hγ : Represents b γ) (hpos : Positive b) (hI : MeasurableSet I)
    (hf : volume I ≠ ∞) (hA : MeasurableSet A) (hAI : A ⊆ I) (σ : ℝ) :
    Tendsto (fun n => ∑ i ∈ Finset.range n,
      ∫ x in A, σ * (weight I (b i) * RCLike.re (γ i x))) atTop (𝓝 (σ * volume.real A)) := by
  have ha := ne_top_of_le_ne_top hf (measure_mono hAI)
  have ht := ((RCLike.continuous_re.tendsto _).comp
    (tendsto_test hγ hI hf hA hAI)).const_mul σ
  rw [RCLike.ofReal_re] at ht
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_of_positive hpos, RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im,
    mul_zero, sub_zero, integral_const_mul, integral_const_mul, integral_re (integrable ha _),
    mul_comm (weight I (b i))]

theorem signed_identity {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (w : ℝ) {z : 𝕜}
    (hz : RCLike.im z = 0) :
    w * ‖z‖ + σ * (w * RCLike.re z) = 2 * (w * max (σ * RCLike.re z) 0) := by
  have he : z = (RCLike.re z : 𝕜) :=
    RCLike.ext (RCLike.ofReal_re _).symm (hz.trans (RCLike.ofReal_im _).symm)
  have hnorm : ‖z‖ = |RCLike.re z| := (congrArg norm he).trans (RCLike.norm_ofReal _)
  rw [hnorm]
  rcases hσ with rfl | rfl <;> rcases le_total 0 (RCLike.re z) with h | h <;>
    simp [abs_of_nonneg, abs_of_nonpos, h] <;> ring

/-- Both signs are treated at once by adding ± the real series to the
absolute series. -/
theorem ae_signed (hγ : Represents b γ) (hpos : Positive b)
    (hreal : ∀ᵐ x, ∀ i, RCLike.im (γ i x) = 0)
    (hI : MeasurableSet I) (hf : volume I ≠ ∞)
    (habs : ∀ᵐ x ∂volume.restrict I, ¬ Summable fun i => weight I (b i) * ‖γ i x‖)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ∀ᵐ x ∂volume.restrict I,
      ¬ Summable fun i => weight I (b i) * max (σ * RCLike.re (γ i x)) 0 := by
  let F (i : ℕ) (x : ℝ) := weight I (b i) * ‖γ i x‖
  let G (i : ℕ) (x : ℝ) := σ * (weight I (b i) * RCLike.re (γ i x))
  have hF (i : ℕ) : Measurable (F i) :=
    measurable_const.mul (Lp.stronglyMeasurable (γ i)).norm.measurable
  have hG (i : ℕ) : Measurable (G i) := measurable_const.mul (measurable_const.mul
    (RCLike.continuous_re.comp_stronglyMeasurable (Lp.stronglyMeasurable (γ i))).measurable)
  have hFi (i : ℕ) : IntegrableOn (F i) I :=
    (integrable hf (γ i)).norm.const_mul _
  have hGi (i : ℕ) : IntegrableOn (G i) I :=
    ((integrable hf (γ i)).re.const_mul _).const_mul _
  have hdiv := ae_not_summable_add hI hf hF hG
    (fun _ _ => mul_nonneg (weight_nonneg _ _) (norm_nonneg _)) hFi hGi habs
    (fun A hAI hA => ⟨_, tendsto_test_real hγ hpos hI hf hA hAI σ⟩)
  filter_upwards [hdiv, ae_restrict_of_ae hreal] with x hx hx'
  intro hs
  apply hx
  exact (hs.mul_left 2).congr fun i => (signed_identity hσ _ (hx' i)).symm

/-- Transfer the divergence to the Lᵖ restriction weights. -/
theorem not_summable_restrict (hf : volume I ≠ ∞) (hr : 0 ≤ 1 - 1 / p.toReal)
    {z : ℕ → ℝ} (hz : ∀ i, 0 ≤ z i)
    (hs : ¬ Summable fun i => weight I (b i) * z i) :
    ¬ Summable fun i => ‖restrictLp I (b i)‖ * z i := by
  intro h
  apply hs
  refine (h.mul_right (volume.real I ^ (1 - 1 / p.toReal))).of_nonneg_of_le
    (fun i => mul_nonneg (weight_nonneg _ _) (hz i)) fun i => ?_
  exact (mul_le_mul_of_nonneg_right (weight_le hf hr (b i)) (hz i)).trans_eq (mul_right_comm _ _ _)

end LocalSeries

open LocalSeries in
theorem localDivergence : LocalDivergence := by
  intro 𝕜 _ p q _ hp hf hpq b γ hγ a u _
  let := PositiveBiorthogonal.Basic.conjugate_instance hpq
  let : Fact (1 ≤ q) := ⟨(PositiveBiorthogonal.Basic.conjugate_range hpq).2.1⟩
  have hr : 0 < 1 - 1 / p.toReal := by
    have h : 1 < p.toReal := by
      simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hf.ne).mpr hp
    exact sub_pos.mpr (by simpa using one_div_lt_one_div_of_lt zero_lt_one h)
  have hI : MeasurableSet (Ico a u) := measurableSet_Ico
  have hfin : volume (Ico a u) ≠ ∞ := by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top
  have habs := ae_absolute hγ hI hfin hr
  constructor
  · filter_upwards [habs] with x hx
    exact not_summable_restrict hfin hr.le (fun _ => norm_nonneg _) hx
  · intro hpos hreal
    have hplus := ae_signed hγ hpos hreal hI hfin habs (Or.inl rfl)
    have hminus := ae_signed hγ hpos hreal hI hfin habs (Or.inr rfl)
    simp only [one_mul] at hplus
    simp only [neg_one_mul] at hminus
    filter_upwards [hplus, hminus] with x hx hy
    exact ⟨not_summable_restrict hfin hr.le (fun _ => le_max_right _ _) hx,
      not_summable_restrict hfin hr.le (fun _ => le_max_right _ _) hy⟩

end SCSUpdate
