module

public import Lean_Code.ShowcaseProofs.D.RegionBases
public import Lean_Code.ShowcaseProofs.D.RegionKernelShift

@[expose] public section

/-! Transport and normalize the Haar basis after absorbing the extra kernel coordinate. -/

noncomputable section
open MeasureTheory StructuredBases
open scoped ENNReal

namespace ShowcaseProofs.D

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

abbrev RealRegionLp (p : ℝ≥0∞) (W : Set ℝ) := Lp ℝ p (volume.restrict W)

abbrev UnitHaarRegion := (PositiveBiorthogonal.gridUnit 0).carrier

/-- Restriction is given by the same representative, now for the smaller measure. -/
def regionLpRestriction {W W' : Set ℝ} (h : W ⊆ W') : RealRegionLp p W' →L[ℝ] RealRegionLp p W := by
  let hμ : volume.restrict W ≤ volume.restrict W' := Measure.restrict_mono h le_rfl
  let r (f : RealRegionLp p W') : RealRegionLp p W := (MemLp.mono_measure hμ (Lp.memLp f)).toLp f
  have hr (f : RealRegionLp p W') : (r f : ℝ → ℝ) =ᵐ[volume.restrict W] f :=
    MemLp.coeFn_toLp _
  let R : RealRegionLp p W' →ₗ[ℝ] RealRegionLp p W :=
    { toFun := r
      map_add' := fun f g => Lp.ext <| by
        filter_upwards [hr (f+g), hr f, hr g, Lp.coeFn_add (r f) (r g), ae_mono hμ (Lp.coeFn_add f g)]
          with x hfg hf hg hrfg hadd
        simp only [hfg, hrfg, Pi.add_apply, hf, hg] at ⊢
        exact hadd
      map_smul' := fun c f => Lp.ext <| by
        filter_upwards [hr (c • f), hr f, Lp.coeFn_smul c (r f), ae_mono hμ (Lp.coeFn_smul c f)]
          with x hcf hf hrcf hsmul
        change r (c • f) x = (c • r f) x
        rw [hcf, hrcf, Pi.smul_apply, hf]
        exact hsmul }
  refine R.mkContinuous 1 fun f => ?_
  change ‖r f‖ ≤ 1 * ‖f‖
  rw [one_mul, Lp.norm_def, Lp.norm_def]
  apply ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
  rw [eLpNorm_congr_ae (hr f)]
  exact eLpNorm_mono_measure _ hμ

theorem regionLpRestriction_ae {W W' : Set ℝ} (h : W ⊆ W') (f : RealRegionLp p W') :
    (regionLpRestriction h f : ℝ → ℝ) =ᵐ[volume.restrict W] f :=
  MemLp.coeFn_toLp (MemLp.mono_measure (Measure.restrict_mono h le_rfl) (Lp.memLp f))

/-- The enlarged kernel considered as a submodule of the restricted union space. -/
def enlargedRegionKernel (W Wplus : Set ℝ) (Q : RealRegionLp p W →L[ℝ] RealRegionLp p W) :
    Submodule ℝ (RealRegionLp p (W ∪ Wplus)) :=
  (Q.comp (regionLpRestriction Set.subset_union_left)).toLinearMap.ker

/-- Transfer an isometric enumeration of the regions to the corresponding kernels. -/
def enlargedRegionKernelEquiv (W Wplus : Set ℝ) (Q : RealRegionLp p W →L[ℝ] RealRegionLp p W)
    (U : RealRegionLp p (W ∪ Wplus) ≃ₗᵢ[ℝ] RegionSequence (RealRegionLp p W) p)
    (hU : ∀ f, U f 0 = regionLpRestriction Set.subset_union_left f) :
    enlargedRegionKernel W Wplus Q ≃ₗᵢ[ℝ] RegionKernelSequence p Q where
  toFun f := ⟨U f.val, by
    change Q (U f.val 0) = 0
    rw [hU]
    exact f.property⟩
  invFun f := ⟨U.symm f.val, by
    change Q (regionLpRestriction Set.subset_union_left (U.symm f.val)) = 0
    rw [← hU, LinearIsometryEquiv.apply_symm_apply]
    exact f.property⟩
  left_inv f := Subtype.ext (U.symm_apply_apply f.val)
  right_inv f := Subtype.ext (U.apply_symm_apply f.val)
  map_add' f g := Subtype.ext (map_add U f.val g.val)
  map_smul' c f := Subtype.ext (map_smul U c f.val)
  norm_map' f := U.norm_map f.val

/-- Normalized Haar transport for an ℓp model of the enlarged kernel. -/
theorem exists_regionKernelSequence_basis {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : ℝ≥0∞} [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q] (hp : p ≠ ∞)
    (Q : E →L[ℝ] E) (hQ : ∀ x, Q (Q x) = Q x)
    (V : RealRegionLp p UnitHaarRegion ≃ₗᵢ[ℝ] RegionSequence E p) :
    ∃ b : SchauderBasis ℝ (RegionKernelSequence p Q),
      (∀ n, ‖b n‖ = 1) ∧ (∀ N, ‖b.proj N‖ ≤ 6 * (1+‖Q‖)^2) := by
  have hpos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  obtain ⟨b, hb, hproj, _⟩ := exists_realUnitHaar (q := q) hp
  let v := transport b V.toContinuousLinearEquiv
  have hv (N : ℕ) : ‖v.proj N‖ ≤ 1 := norm_transport_proj_le_of_isometry b V hproj N
  let S := regionKernelShift hpos Q hQ
  let g := transport v S.symm
  have hg (n : ℕ) : 0 < ‖g n‖ := by
    apply norm_pos_iff.mpr
    intro hz
    change S.symm (V (b n)) = 0 at hz
    have hz' : b n = 0 := V.injective (S.symm.injective (hz.trans (map_zero S.symm).symm) |>.trans (map_zero V).symm)
    exact one_ne_zero ((hb n).symm.trans (hz' ▸ norm_zero))
  let g' := rescale g (fun n => ‖g n‖⁻¹) (fun n => inv_ne_zero (hg n).ne')
  refine ⟨g', ?_, ?_⟩
  · intro n
    change ‖‖g n‖⁻¹ • g n‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hg n).le), inv_mul_cancel₀ (hg n).ne']
  · intro N
    rw [norm_rescale_proj]
    refine (norm_transport_proj_le_of_le v S.symm hv N).trans ?_
    change ‖S.symm.toContinuousLinearMap‖ * (1 * ‖S.toContinuousLinearMap‖) ≤ _
    rw [one_mul]
    refine (mul_le_mul (norm_regionKernelShift_symm_le hpos Q hQ)
      (norm_regionKernelShift_le hpos Q hQ) (norm_nonneg S.toContinuousLinearMap) (by positivity)).trans_eq ?_
    ring

/-- The normalized Haar basis transported to the actual pair of regions, given the
isometries that enumerate the pieces and identify the positive region with the unit interval. -/
theorem exists_enlargedRegionKernel_basis_of_isometries {q : ℝ≥0∞} [Fact (1 ≤ q)]
    [ENNReal.HolderConjugate p q] (hp : p ≠ ∞) (W Wplus : Set ℝ)
    (Q : RealRegionLp p W →L[ℝ] RealRegionLp p W) (hQ : ∀ f, Q (Q f) = Q f)
    (U : RealRegionLp p (W ∪ Wplus) ≃ₗᵢ[ℝ] RegionSequence (RealRegionLp p W) p)
    (hU : ∀ f, U f 0 = regionLpRestriction Set.subset_union_left f)
    (Uplus : RealRegionLp p Wplus ≃ₗᵢ[ℝ] RegionSequence (RealRegionLp p W) p)
    (V : RealRegionLp p UnitHaarRegion ≃ₗᵢ[ℝ] RealRegionLp p Wplus) :
    ∃ b : SchauderBasis ℝ (enlargedRegionKernel W Wplus Q),
      (∀ n, ‖b n‖ = 1) ∧ (∀ N, ‖b.proj N‖ ≤ 6 * (1+‖Q‖)^2) := by
  obtain ⟨b, hnorm, hproj⟩ := exists_regionKernelSequence_basis (q := q) hp Q hQ (V.trans Uplus)
  let e := (enlargedRegionKernelEquiv W Wplus Q U hU).symm
  refine ⟨transport b e.toContinuousLinearEquiv, ?_, norm_transport_proj_le_of_isometry b e hproj⟩
  intro n
  exact (e.norm_map (b n)).trans (hnorm n)

end ShowcaseProofs.D
