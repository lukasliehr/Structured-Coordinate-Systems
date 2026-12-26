module

public import Lean_Code.ShowcaseProofs.D.RegionKernel
public import Lean_Code.ShowcaseProofs.D.StageData
public import Lean_Code.PositiveBiorthogonal.BasicLp

@[expose] public section

/-! Compatibility of restricted-measure kernels with the ambient supported submodules. -/

noncomputable section
open MeasureTheory Set StructuredBases PositiveBiorthogonal
open scoped ENNReal

namespace ShowcaseProofs.D

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [Fact (1 ≤ p)] in
theorem regionExtension_memLp {W : Set ℝ} (hW : MeasurableSet W) (f : RealRegionLp p W) :
    MemLp (W.indicator (f : ℝ → ℝ)) p volume :=
  (memLp_indicator_iff_restrict hW.nullMeasurableSet).mpr (Lp.memLp f)

def regionExtension (W : Set ℝ) (hW : MeasurableSet W) :
    RealRegionLp p W →ₗ[ℝ] RealLp p where
  toFun f := (regionExtension_memLp hW f).toLp _
  map_add' f g := by
    apply Lp.ext
    have hfg := (ae_restrict_iff' hW).mp (Lp.coeFn_add f g)
    filter_upwards [MemLp.coeFn_toLp (regionExtension_memLp hW (f+g)),
      MemLp.coeFn_toLp (regionExtension_memLp hW f), MemLp.coeFn_toLp (regionExtension_memLp hW g),
      Lp.coeFn_add ((regionExtension_memLp hW f).toLp _) ((regionExtension_memLp hW g).toLp _), hfg]
      with x hsum hf hg hadd hfg
    rw [hsum, hadd, Pi.add_apply, hf, hg]
    by_cases hx : x ∈ W
    · simpa only [Set.indicator_of_mem hx] using (show (f + g) x = f x + g x from hfg hx)
    · simp [Set.indicator_of_notMem hx]
  map_smul' c f := by
    apply Lp.ext
    have hcf := (ae_restrict_iff' hW).mp (Lp.coeFn_smul c f)
    filter_upwards [MemLp.coeFn_toLp (regionExtension_memLp hW (c • f)),
      MemLp.coeFn_toLp (regionExtension_memLp hW f),
      Lp.coeFn_smul c ((regionExtension_memLp hW f).toLp _), hcf]
      with x hsmul hf hmul hcf
    simp only [RingHom.id_apply, hsmul, hmul, Pi.smul_apply, hf]
    by_cases hx : x ∈ W
    · simpa only [Set.indicator_of_mem hx] using (show (c • f) x = c • f x from hcf hx)
    · simp [Set.indicator_of_notMem hx]

omit [Fact (1 ≤ p)] in
theorem regionExtension_ae {W : Set ℝ} (hW : MeasurableSet W) (f : RealRegionLp p W) :
    (regionExtension W hW f : ℝ → ℝ) =ᵐ[volume] W.indicator f :=
  MemLp.coeFn_toLp (regionExtension_memLp hW f)

def regionSupportIsometry (W : Set ℝ) (hW : MeasurableSet W) :
    RealRegionLp p W →ₗᵢ[ℝ] supportedSubmodule (p := p) W where
  toLinearMap := LinearMap.codRestrict _ (regionExtension W hW) fun f => by
    filter_upwards [regionExtension_ae hW f] with x hx
    intro hxo
    rw [hx, Set.indicator_of_notMem hxo]
  norm_map' f := by
    change ‖regionExtension W hW f‖ = ‖f‖
    rw [Lp.norm_def, eLpNorm_congr_ae (regionExtension_ae hW f),
      eLpNorm_indicator_eq_eLpNorm_restrict hW.nullMeasurableSet, Lp.norm_def]

/-- Extension by zero identifies the restricted Lp space and the supported ambient submodule. -/
def regionSupportEquiv (W : Set ℝ) (hW : MeasurableSet W) :
    RealRegionLp p W ≃ₗᵢ[ℝ] supportedSubmodule (p := p) W :=
  LinearIsometryEquiv.ofSurjective (regionSupportIsometry W hW) fun f => by
    let hm := (Lp.memLp f.val).restrict W
    let g := hm.toLp f.val
    refine ⟨g, Subtype.ext (Lp.ext ?_)⟩
    have hg := (ae_eq_restrict_iff_indicator_ae_eq hW).mp (MemLp.coeFn_toLp hm)
    filter_upwards [regionExtension_ae hW g, hg, f.property] with x hx hg hf
    change regionExtension W hW g x = f.val x
    rw [hx, hg]
    by_cases hxs : x ∈ W
    · exact Set.indicator_of_mem hxs _
    · rw [Set.indicator_of_notMem hxs, hf hxs]

/-- The ambient cutoff, regarded as a map between the supported submodules. -/
def regionSupportCut {W W' : Set ℝ} (hW : MeasurableSet W) :
    supportedSubmodule (p := p) W' →L[ℝ] supportedSubmodule (p := p) W :=
  ((restriction (𝕜 := ℝ) (p := p) W hW).comp (supportedSubmodule W').subtypeL).codRestrict
    (supportedSubmodule W) fun f => by
      change ∀ᵐ x ∂volume, x ∉ W → cut W hW f.val x = 0
      filter_upwards [coeFn_cut W hW f.val] with x hx
      intro hxo
      rw [hx, Set.indicator_of_notMem hxo]

theorem regionSupportEquiv_restriction {W W' : Set ℝ} (hW : MeasurableSet W)
    (hW' : MeasurableSet W') (h : W ⊆ W') (f : RealRegionLp p W') :
    regionSupportEquiv W hW (regionLpRestriction h f) =
      regionSupportCut hW (regionSupportEquiv W' hW' f) := by
  apply Subtype.ext
  apply Lp.ext
  let f' := regionExtension W' hW' f
  have hres := (ae_restrict_iff' hW).mp (regionLpRestriction_ae h f)
  filter_upwards [regionExtension_ae hW (regionLpRestriction h f), regionExtension_ae hW' f,
    coeFn_cut W hW f', hres] with x he hf hc hr
  change regionExtension W hW (regionLpRestriction h f) x = cut W hW f' x
  rw [he, hc]
  by_cases hx : x ∈ W
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, hr hx]
    change f x = regionExtension W' hW' f x
    rw [hf, Set.indicator_of_mem (h hx)]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]

def supportedKernelOnUnion (W Wplus : Set ℝ) (hW : MeasurableSet W)
    (Q : supportedSubmodule (p := p) W →L[ℝ] supportedSubmodule (p := p) W) :
    Submodule ℝ (supportedSubmodule (p := p) (W ∪ Wplus)) :=
  (Q.comp (regionSupportCut hW)).toLinearMap.ker

/-- The enlarged kernel as a submodule of the whole-line Lp space. -/
def supportedEnlargedRegionKernel (W Wplus : Set ℝ) (hW : MeasurableSet W)
    (Q : supportedSubmodule (p := p) W →L[ℝ] supportedSubmodule (p := p) W) :
    Submodule ℝ (RealLp p) :=
  (supportedKernelOnUnion W Wplus hW Q).map (supportedSubmodule (p := p) (W ∪ Wplus)).subtype

theorem supportedEnlargedRegionKernel_mem_iff (W Wplus : Set ℝ) (hW : MeasurableSet W)
    (Q : supportedSubmodule (p := p) W →L[ℝ] supportedSubmodule (p := p) W) (f : RealLp p) :
    f ∈ supportedEnlargedRegionKernel W Wplus hW Q ↔
      ∃ hs : f ∈ supportedSubmodule (W ∪ Wplus), Q (regionSupportCut hW ⟨f,hs⟩) = 0 := by
  constructor
  · rintro ⟨⟨y,hy⟩,hy',rfl⟩
    exact ⟨hy,hy'⟩
  · rintro ⟨hs,hzero⟩
    exact ⟨⟨f,hs⟩,hzero,rfl⟩

/-- The normalized basis bound in the supported-submodule formulation used by stage recursion. -/
theorem exists_supportedEnlargedRegionKernel_basis (hp : p ≠ ∞) {W Wplus : Set ℝ}
    (hW : MeasurableSet W) (hWplus : MeasurableSet Wplus) (hdis : Disjoint W Wplus)
    (hb : Bornology.IsBounded W) (hbplus : Bornology.IsBounded Wplus)
    (hpos : volume W ≠ 0) (hposplus : volume Wplus ≠ 0)
    (Q : supportedSubmodule (p := p) W →L[ℝ] supportedSubmodule (p := p) W)
    (hQ : ∀ f, Q (Q f) = Q f) :
    ∃ b : SchauderBasis ℝ (supportedEnlargedRegionKernel W Wplus hW Q),
      (∀ n, ‖b n‖ = 1) ∧ (∀ N, ‖b.proj N‖ ≤ 6 * (1+‖Q‖)^2) := by
  let U := regionSupportEquiv (p := p) W hW
  let V := regionSupportEquiv (p := p) (W ∪ Wplus) (hW.union hWplus)
  let R := U.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (Q.comp U.toContinuousLinearEquiv.toContinuousLinearMap)
  have hR (f : RealRegionLp p W) : R (R f) = R f := by
    change U.symm (Q (U (U.symm (Q (U f))))) = U.symm (Q (U f))
    rw [LinearIsometryEquiv.apply_symm_apply, hQ]
  have hRnorm : ‖R‖ ≤ ‖Q‖ := ContinuousLinearMap.opNorm_le_bound R (norm_nonneg Q) fun f => by
    change ‖U.symm (Q (U f))‖ ≤ ‖Q‖ * ‖f‖
    rw [U.symm.norm_map, ← U.norm_map f]
    exact Q.le_opNorm _
  have hker (f : RealRegionLp p (W ∪ Wplus)) :
      V f ∈ supportedKernelOnUnion W Wplus hW Q ↔ f ∈ enlargedRegionKernel W Wplus R := by
    change Q (regionSupportCut hW (V f)) = 0 ↔
      U.symm (Q (U (regionLpRestriction subset_union_left f))) = 0
    rw [regionSupportEquiv_restriction hW (hW.union hWplus) subset_union_left]
    exact ⟨fun h => by rw [h, map_zero], fun h => U.symm.injective (h.trans (map_zero U.symm).symm)⟩
  let e0 : enlargedRegionKernel W Wplus R ≃ₗᵢ[ℝ] supportedKernelOnUnion W Wplus hW Q :=
    { toFun := fun f => ⟨V f.val, (hker f.val).mpr f.property⟩
      invFun := fun f => ⟨V.symm f.val, (hker (V.symm f.val)).mp (by simpa only [V.apply_symm_apply] using f.property)⟩
      left_inv := fun f => Subtype.ext (V.symm_apply_apply f.val)
      right_inv := fun f => Subtype.ext (V.apply_symm_apply f.val)
      map_add' := fun f g => Subtype.ext (map_add V f.val g.val)
      map_smul' := fun c f => Subtype.ext (map_smul V c f.val)
      norm_map' := fun f => V.norm_map f.val }
  let e1 : supportedKernelOnUnion W Wplus hW Q ≃ₗᵢ[ℝ] supportedEnlargedRegionKernel W Wplus hW Q :=
    { __ := Submodule.equivMapOfInjective (supportedSubmodule (p := p) (W ∪ Wplus)).subtype
        Subtype.val_injective (supportedKernelOnUnion W Wplus hW Q)
      norm_map' := fun _ => rfl }
  let e := e0.trans e1
  obtain ⟨b, hnorm, hproj⟩ := exists_enlargedRegionKernel_basis hp hW hWplus hdis hb hbplus hpos hposplus R hR
  refine ⟨transport b e.toContinuousLinearEquiv, fun n => (e.norm_map (b n)).trans (hnorm n), fun N => ?_⟩
  have hbound : ‖(transport b e.toContinuousLinearEquiv).proj N‖ ≤ ‖b.proj N‖ :=
    norm_transport_isometry_proj_le b e N
  apply hbound.trans ((hproj N).trans ?_)
  gcongr

end ShowcaseProofs.D
