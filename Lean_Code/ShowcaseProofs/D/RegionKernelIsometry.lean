module

public import Lean_Code.ShowcaseProofs.D.RegionKernelBasis
public import Lean_Code.ShowcaseProofs.D.RegionKernelCumulative
public import Lean_Code.SchauderTranslates.Lp.HaarAffineMeasure

@[expose] public section

/-! Linear isometries between Lebesgue Lp spaces on bounded positive-measure regions. -/

noncomputable section
open MeasureTheory Set SchauderTranslates.LpConstruction
open scoped ENNReal

namespace ShowcaseProofs.D

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

def lpMeasureIso {μ ν : Measure ℝ} {F G : ℝ → ℝ}
    (hF : MeasurePreserving F μ ν) (hG : MeasurePreserving G ν μ)
    (hFG : F ∘ G =ᵐ[ν] id) : Lp ℝ p μ ≃ₗᵢ[ℝ] Lp ℝ p ν :=
  LinearIsometryEquiv.ofSurjective (Lp.compMeasurePreservingₗᵢ ℝ G hG) fun f => by
    let g := Lp.compMeasurePreserving F hF f
    refine ⟨g, Lp.ext ?_⟩
    have h := hG.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving f hF)
    filter_upwards [Lp.coeFn_compMeasurePreserving g hG, h, hFG] with x hx hx' hFGx
    exact hx.trans (hx'.trans (congrArg f hFGx))

def lpChangeMeasureLinear {μ ν : Measure ℝ} (hm : ∀ f : Lp ℝ p μ, MemLp f p ν)
    (hae : ae ν ≤ ae μ) : Lp ℝ p μ →ₗ[ℝ] Lp ℝ p ν := by
  let t (f : Lp ℝ p μ) : Lp ℝ p ν := (hm f).toLp f
  have ht (f : Lp ℝ p μ) : (t f : ℝ → ℝ) =ᵐ[ν] f := MemLp.coeFn_toLp (hm f)
  exact {
    toFun := t
    map_add' := fun f g => Lp.ext <| by
      filter_upwards [ht (f+g), ht f, ht g, Lp.coeFn_add (t f) (t g), hae (Lp.coeFn_add f g)]
        with x hfg hf hg htfg hadd
      simp only [hfg, htfg, Pi.add_apply, hf, hg]
      exact hadd
    map_smul' := fun c f => Lp.ext <| by
      filter_upwards [ht (c • f), ht f, Lp.coeFn_smul c (t f), hae (Lp.coeFn_smul c f)]
        with x hcf hf htcf hsmul
      change t (c • f) x = (c • t f) x
      rw [hcf, htcf, Pi.smul_apply, hf]
      exact hsmul }

omit [Fact (1 ≤ p)] in
theorem lpChangeMeasureLinear_ae {μ ν : Measure ℝ} (hm : ∀ f : Lp ℝ p μ, MemLp f p ν)
    (hae : ae ν ≤ ae μ) (f : Lp ℝ p μ) :
    (lpChangeMeasureLinear hm hae f : ℝ → ℝ) =ᵐ[ν] f :=
  MemLp.coeFn_toLp (hm f)

def lpScaleMeasureIso (μ : Measure ℝ) (c : ℝ) (hc : 0 < c) :
    Lp ℝ p μ ≃ₗᵢ[ℝ] Lp ℝ p ((ENNReal.ofReal c) • μ) := by
  let k := ENNReal.ofReal c
  let ν := k • μ
  have hk : k ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hc
  have hkTop : k ≠ ∞ := ENNReal.ofReal_ne_top
  have hae : ae ν = ae μ := Measure.ae_ennreal_smul_measure_eq hk μ
  have hm (f : Lp ℝ p μ) : MemLp f p ν := (Lp.memLp f).smul_measure hkTop
  have hn (g : Lp ℝ p ν) : MemLp g p μ := by
    let g' : ℝ → ℝ := g
    have h : k⁻¹ • ν = μ := by
      rw [show ν = k • μ from rfl, smul_smul, ENNReal.inv_mul_cancel hk hkTop, one_smul]
    have hg : MemLp g' p (k⁻¹ • ν) := (Lp.memLp g).smul_measure (ENNReal.inv_ne_top.mpr hk)
    rw [h] at hg
    exact hg
  let R := lpChangeMeasureLinear hm hae.le
  let S := lpChangeMeasureLinear hn hae.symm.le
  let e : Lp ℝ p μ ≃ₗ[ℝ] Lp ℝ p ν :=
    { __ := R
      invFun := S
      left_inv := fun f => Lp.ext ((lpChangeMeasureLinear_ae hn hae.symm.le (R f)).trans
        (by simpa only [hae] using lpChangeMeasureLinear_ae hm hae.le f))
      right_inv := fun f => Lp.ext ((lpChangeMeasureLinear_ae hm hae.le (S f)).trans
        (by simpa only [hae] using lpChangeMeasureLinear_ae hn hae.symm.le f)) }
  let s : ℝ := c ^ (1 / p.toReal)
  have hs : 0 < s := Real.rpow_pos_of_pos hc _
  let e' := e.trans (LinearEquiv.smulOfNeZero ℝ (Lp ℝ p ν) s⁻¹ (inv_ne_zero hs.ne'))
  refine ⟨e', fun f => ?_⟩
  have hnorm : ‖R f‖ = s * ‖f‖ := by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (lpChangeMeasureLinear_ae hm hae.le f)]
    change (eLpNorm (↑↑f) p (k • μ)).toReal = _
    rw [eLpNorm_smul_measure_of_ne_zero hk]
    change (k ^ (1/p).toReal * eLpNorm (↑↑f) p μ).toReal = _
    rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hc.le]
    simp [s]
  change ‖s⁻¹ • R f‖ = ‖f‖
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le), hnorm, ← mul_assoc,
    inv_mul_cancel₀ hs.ne', one_mul]

theorem measurePreserving_haarAffine_interval (m : ℝ) (hm : 0 < m) :
    MeasurePreserving (haarAffine 0 m hm) (volume.restrict (Ico 0 1))
      ((ENNReal.ofReal m⁻¹) • volume.restrict (Ico 0 m)) := by
  let e := haarAffine 0 m hm
  have hpre : e ⁻¹' Ico 0 m = Ico 0 1 := by
    simpa only [zero_add] using haarAffine_preimage_interval 0 m hm
  refine ⟨e.measurable, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply e.measurable hs, Measure.restrict_apply (e.measurable hs), ← hpre,
    ← preimage_inter, ← Measure.map_apply e.measurable (hs.inter measurableSet_Ico)]
  change Measure.map (haarAffine 0 m hm) volume (s ∩ Ico 0 m) = _
  rw [haarAffine_map_volume, Measure.smul_apply, Measure.smul_apply, Measure.restrict_apply hs]

def unitToIntervalLp (m : ℝ) (hm : 0 < m) :
    RealRegionLp p UnitHaarRegion ≃ₗᵢ[ℝ] RealRegionLp p (Ioc 0 m) := by
  let e := haarAffine 0 m hm
  have hF := measurePreserving_haarAffine_interval m hm
  let A := lpMeasureIso (p := p) hF (hF.symm e) (Filter.Eventually.of_forall e.apply_symm_apply)
  let B := (lpScaleMeasureIso (p := p) (volume.restrict (Ico 0 m)) m⁻¹ (inv_pos.mpr hm)).symm
  have hunit : UnitHaarRegion = Ioc 0 1 := by
    simp [UnitHaarRegion, PositiveBiorthogonal.gridUnit, PositiveBiorthogonal.IntervalCell.carrier]
  change Lp ℝ p (volume.restrict UnitHaarRegion) ≃ₗᵢ[ℝ] Lp ℝ p (volume.restrict (Ioc 0 m))
  rw [hunit, ← restrict_Ico_eq_restrict_Ioc, ← restrict_Ico_eq_restrict_Ioc]
  exact A.trans B

/-- The unit Haar region is linearly isometric to a bounded region of positive measure. -/
def unitToRegionLp (W : Set ℝ) {a b : ℝ} (hab : a ≤ b) (hW : W ⊆ Icc a b) (hpos : volume W ≠ 0) :
    RealRegionLp p UnitHaarRegion ≃ₗᵢ[ℝ] RealRegionLp p W := by
  have hfin : volume W ≠ ∞ := ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
    (measure_mono hW)
  have hm := ENNReal.toReal_pos hpos hfin
  obtain ⟨hF, _, hGF⟩ := regionCumulative_ae_inverses hab hW hfin
  exact (unitToIntervalLp (volume W).toReal hm).trans
    (lpMeasureIso (measurePreserving_regionQuantile hab hW hfin) hF hGF)

end ShowcaseProofs.D
