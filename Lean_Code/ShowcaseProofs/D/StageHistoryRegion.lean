module

public import Lean_Code.ShowcaseProofs.D.RegionKernelSupport
public import Lean_Code.ShowcaseProofs.D.StageReferenceProjection

@[expose] public section

/-! The bases assigned to the new regions of one stage. -/

noncomputable section
open Set MeasureTheory StructuredBases
open scoped ENNReal

namespace ShowcaseProofs.D

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A region and the normalized basis of its designated ambient subspace. -/
structure HistoryRegion (p : ℝ≥0∞) [Fact (1 ≤ p)] (C : ℝ) where
  set : Set ℝ
  measurable : MeasurableSet set
  space : Submodule ℝ (RealLp p)
  supported : space ≤ supportedSubmodule set
  basis : SchauderBasis ℝ space
  norm_basis : ∀ n, ‖basis n‖ = 1
  norm_prefix : ∀ n, ‖basis.proj n‖ ≤ stageRegionBasisBound C

theorem regionBasisBound_one_le {C : ℝ} (hC : 1 ≤ C) : 1 ≤ stageRegionBasisBound C := by
  unfold stageRegionBasisBound
  nlinarith [sq_nonneg C]

theorem exists_fullRegionBasis (hp : p ≠ ∞) (W : Set ℝ) (hW : MeasurableSet W)
    {a b : ℝ} (hab : a ≤ b) (hsub : W ⊆ Icc a b) (hpos : volume W ≠ 0) :
    ∃ b : SchauderBasis ℝ (supportedSubmodule (p := p) W),
      (∀ n, ‖b n‖ = 1) ∧ (∀ n, ‖b.proj n‖ ≤ 1) := by
  let : Fact (1 ≤ ENNReal.conjExponent p) := ⟨by simp [ENNReal.conjExponent]⟩
  let e := (unitToRegionLp (p := p) W hab hsub hpos).trans (regionSupportEquiv W hW)
  obtain ⟨b, hn, hb, _⟩ := exists_realUnitHaar (p := p) (q := ENNReal.conjExponent p) hp
  exact ⟨transport b e.toContinuousLinearEquiv, fun n => (e.norm_map (b n)).trans (hn n),
    norm_transport_proj_le_of_isometry b e hb⟩

def HistoryRegion.full (hp : p ≠ ∞) {C : ℝ} (hC : 1 ≤ C) (W : Set ℝ) (hW : MeasurableSet W)
    {a b : ℝ} (hab : a ≤ b) (hsub : W ⊆ Icc a b) (hpos : volume W ≠ 0) : HistoryRegion p C :=
  let h := exists_fullRegionBasis hp W hW hab hsub hpos
  { set := W
    measurable := hW
    space := supportedSubmodule W
    supported := le_rfl
    basis := Classical.choose h
    norm_basis := (Classical.choose_spec h).1
    norm_prefix := fun n => ((Classical.choose_spec h).2 n).trans (regionBasisBound_one_le hC) }

omit [Fact (1 ≤ p)] in
private theorem supportedSubmodule_eq_bot_of_null {W : Set ℝ} (hW : volume W = 0) :
    supportedSubmodule (p := p) W = ⊥ := by
  apply le_antisymm _ bot_le
  intro f hf
  rw [Submodule.mem_bot]
  apply Lp.ext
  have hW' : ∀ᵐ x ∂volume, x ∉ W := ae_iff.mpr (by simpa using hW)
  filter_upwards [hf, hW', Lp.coeFn_zero (E := ℝ) (p := p) (μ := volume)] with x hf hx hz
  exact (hf hx).trans hz.symm

namespace StageResult

variable {C ε cutoff : ℝ} {I : Set ℝ} {v h : RealLp p}
variable (R : StageResult C I v h ε cutoff)

abbrev shellRegion := Ioo R.left R.right \ I

theorem shellRegion_volume_ne_zero : volume R.shellRegion ≠ 0 := by
  intro hzero
  have hbot : R.shellSpace = ⊥ := by
    have hsub := R.shell_supported
    change R.shellSpace ≤ supportedSubmodule R.shellRegion at hsub
    rw [supportedSubmodule_eq_bot_of_null hzero] at hsub
    exact le_antisymm hsub bot_le
  have hdim : Module.finrank ℝ R.shellSpace = 0 := by rw [hbot, finrank_bot]
  rw [R.shell_dim] at hdim
  have hs := R.size_ge
  omega

def shellEnd : supportedSubmodule (p := p) R.shellRegion →L[ℝ] supportedSubmodule (p := p) R.shellRegion :=
  ((R.shellSpace.subtypeL).codRestrict _ (fun y => R.shell_supported y.property)).comp R.project

theorem shellEnd_id (f : supportedSubmodule (p := p) R.shellRegion) :
    R.shellEnd (R.shellEnd f) = R.shellEnd f := by
  have he := R.project_id (R.project f).val (R.project f).property
  apply Subtype.ext
  change (R.project ⟨(R.project f).val, R.shell_supported (R.project f).property⟩).val = (R.project f).val
  exact congrArg (fun y : R.shellSpace => y.val) he

theorem shellEnd_norm : ‖R.shellEnd‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg R.project).trans R.project_bound) fun f => ?_
  change ‖R.project f‖ ≤ C * ‖f‖
  exact (R.project.le_opNorm f).trans (mul_le_mul_of_nonneg_right R.project_bound (norm_nonneg _))

end StageResult

def HistoryRegion.kernel (hp : p ≠ ∞) {C : ℝ}
    (W Wplus : Set ℝ) (hW : MeasurableSet W) (hWplus : MeasurableSet Wplus) (hdis : Disjoint W Wplus)
    (hb : Bornology.IsBounded W) (hbplus : Bornology.IsBounded Wplus)
    (hpos : volume W ≠ 0) (hposplus : volume Wplus ≠ 0)
    (Q : supportedSubmodule (p := p) W →L[ℝ] supportedSubmodule (p := p) W)
    (hQ : ∀ f, Q (Q f) = Q f) (hC : ‖Q‖ ≤ C) : HistoryRegion p C := by
  let h := exists_supportedEnlargedRegionKernel_basis hp hW hWplus hdis hb hbplus hpos hposplus Q hQ
  let b := Classical.choose h
  have hb := Classical.choose_spec h
  refine {
    set := W ∪ Wplus
    measurable := hW.union hWplus
    space := supportedEnlargedRegionKernel W Wplus hW Q
    supported := fun f hf => ((supportedEnlargedRegionKernel_mem_iff W Wplus hW Q f).mp hf).choose
    basis := b
    norm_basis := hb.1
    norm_prefix := fun n => ?_ }
  apply (hb.2 n).trans
  unfold stageRegionBasisBound
  gcongr

end ShowcaseProofs.D
