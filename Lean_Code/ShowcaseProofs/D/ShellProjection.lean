module

public import Lean_Code.ShowcaseProofs.D.StageData
public import Lean_Code.PositiveBiorthogonal.DisjointSums

@[expose] public section

/-! Summing the localized shell projections (Showcase-D, d:sum). -/

noncomputable section

open MeasureTheory Filter Finset PositiveBiorthogonal
open scoped ENNReal Topology

namespace ShowcaseProofs.D

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Prefix sums of uniformly bounded operators on disjoint shells converge
strongly to a uniformly bounded operator. -/
theorem exists_shellSum (hpfin : p ≠ ∞) (A : ℕ → Set ℝ)
    (hA : ∀ i, MeasurableSet (A i)) (hdis : Pairwise (fun i j => Disjoint (A i) (A j)))
    (T : ℕ → RealLp p →L[ℝ] RealLp p) (hT : ∀ i, LocalizedOperator (A i) (hA i) (T i))
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ i, ‖T i‖ ≤ C) :
    ∃ P : RealLp p →L[ℝ] RealLp p, ‖P‖ ≤ C ∧
      ∀ f, Tendsto (fun n => ∑ i ∈ range n, T i f) atTop (𝓝 (P f)) := by
  have hp : 0 < p.toReal := p.toReal_pos_iff_ne_top.mpr hpfin
  let S (n : ℕ) : RealLp p →L[ℝ] RealLp p := ∑ i ∈ range n, T i
  have hS (n : ℕ) : ‖S n‖ ≤ C :=
    (disjoint_operator_sum (range n) A hA hdis T hT C hC hbound).2
  have hlim (f : RealLp p) : ∃ y, Tendsto (fun n => S n f) atTop (𝓝 y) := by
    let a (i : ℕ) := ‖T i f‖ ^ p.toReal
    have he (s : Finset ℕ) : ‖∑ i ∈ s, T i f‖ ^ p.toReal = ∑ i ∈ s, a i :=
      norm_rpow_sum_of_disjoint hpfin s A hdis (fun i => T i f) (fun i => (hT i).output f)
    have hs : Summable a := by
      apply summable_of_sum_range_le (c := (C * ‖f‖) ^ p.toReal)
        (fun i => Real.rpow_nonneg (norm_nonneg _) _) fun n => ?_
      rw [← he]
      have hn : ‖∑ i ∈ range n, T i f‖ ≤ C * ‖f‖ := by
        rw [← _root_.sum_apply]
        exact ((S n).le_opNorm f).trans (mul_le_mul_of_nonneg_right (hS n) (norm_nonneg _))
      exact Real.rpow_le_rpow (norm_nonneg _) hn hp.le
    apply cauchySeq_tendsto_of_complete
    apply Metric.cauchySeq_iff'.mpr
    intro ε hε
    have hεp : 0 < ε ^ p.toReal := Real.rpow_pos_of_pos hε _
    obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp hs.hasSum.tendsto_sum_nat
      (ε ^ p.toReal / 2) (by positivity)
    refine ⟨m, fun n hn => ?_⟩
    have hsum :
        (∑ i ∈ Ico m n, a i) < ε ^ p.toReal := by
      rw [sum_Ico_eq_sub _ hn]
      have h₁ := hm n hn
      have h₂ := hm m le_rfl
      rw [Real.dist_eq] at h₁ h₂
      linarith [(abs_lt.mp h₁).2, (abs_lt.mp h₂).1]
    have hdiff : S n f - S m f = ∑ i ∈ Ico m n, T i f := by
      simp only [S, _root_.sum_apply]
      rw [sum_Ico_eq_sub _ hn]
    rw [dist_eq_norm, ← Real.rpow_lt_rpow_iff (norm_nonneg _) hε.le hp, hdiff, he]
    exact hsum
  choose P hP using hlim
  have hnorm (f : RealLp p) : ‖P f‖ ≤ C * ‖f‖ :=
    le_of_tendsto (hP f).norm (Eventually.of_forall fun n =>
      ((S n).le_opNorm f).trans (mul_le_mul_of_nonneg_right (hS n) (norm_nonneg _)))
  let P₀ : RealLp p →ₗ[ℝ] RealLp p :=
    { toFun := P
      map_add' := fun f g => tendsto_nhds_unique (hP (f + g))
        (by simpa only [map_add] using (hP f).add (hP g))
      map_smul' := fun a f => tendsto_nhds_unique (hP (a • f))
        (by simpa only [map_smul, RingHom.id_apply] using (hP f).const_smul a) }
  let Q := P₀.mkContinuous C hnorm
  refine ⟨Q, ContinuousLinearMap.opNorm_le_bound _ hC hnorm, fun f => ?_⟩
  change Tendsto (fun n => ∑ i ∈ range n, T i f) atTop (𝓝 (P f))
  simpa only [S, _root_.sum_apply] using hP f

/-- The shell sum is a projection when every local operator is idempotent. -/
theorem exists_shellProjection (hpfin : p ≠ ∞) (A : ℕ → Set ℝ)
    (hA : ∀ i, MeasurableSet (A i)) (hdis : Pairwise (fun i j => Disjoint (A i) (A j)))
    (T : ℕ → RealLp p →L[ℝ] RealLp p) (hT : ∀ i, LocalizedOperator (A i) (hA i) (T i))
    (hid : ∀ i f, T i (T i f) = T i f) {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ i, ‖T i‖ ≤ C) :
    ∃ P : RealLp p →L[ℝ] RealLp p, ‖P‖ ≤ C ∧ (∀ f, P (P f) = P f) ∧
      (∀ i f, T i (P f) = T i f) ∧ (∀ i f, P (T i f) = T i f) ∧
      (∀ f, Tendsto (fun n => ∑ i ∈ range n, T i f) atTop (𝓝 (P f))) := by
  obtain ⟨P, hP, hlim⟩ := exists_shellSum hpfin A hA hdis T hT hC hbound
  have hcross (i j : ℕ) (hij : i ≠ j) (f : RealLp p) : T i (T j f) = 0 := by
    rw [(hT i).input, cut_eq_zero, map_zero]
    filter_upwards [(hT j).output f] with x hx
    intro hxi
    exact hx (fun hxj => Set.disjoint_left.mp (hdis hij) hxi hxj)
  have hsplit (i n : ℕ) (hn : i < n) (f : RealLp p) :
      ∑ j ∈ range n, T j (T i f) = T i f := by
    rw [sum_eq_single_of_mem i (mem_range.mpr hn) (fun j _ hji => hcross j i hji _), hid]
  have hfix_left (i : ℕ) (f : RealLp p) : T i (P f) = T i f := by
    apply tendsto_nhds_unique (((T i).continuous.tendsto (P f)).comp (hlim f))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop i] with n hn
    simp only [Function.comp_apply, map_sum]
    have hsingle := sum_eq_single_of_mem i (mem_range.mpr hn) (f := fun j => T i (T j f))
      (fun j _ hji => hcross i j hji.symm _)
    rw [hsingle, hid]
  have hfix_right (i : ℕ) (f : RealLp p) : P (T i f) = T i f := by
    apply tendsto_nhds_unique (hlim (T i f))
    exact tendsto_const_nhds.congr' ((eventually_gt_atTop i).mono fun n hn => (hsplit i n hn f).symm)
  refine ⟨P, hP, fun f => ?_, hfix_left, hfix_right, hlim⟩
  apply tendsto_nhds_unique (hlim (P f))
  simpa only [hfix_left] using hlim f

omit [Fact (1 ≤ p)] in
theorem cut_mem_supported (A : Set ℝ) (hA : MeasurableSet A) (f : RealLp p) :
    cut A hA f ∈ supportedSubmodule A := by
  change ∀ᵐ x ∂volume, x ∉ A → cut A hA f x = 0
  filter_upwards [coeFn_cut A hA f] with x hx hxA
  rw [hx, Set.indicator_of_notMem hxA]

/-- Restrict to a shell, apply the local projection, and include its range
in the ambient space. -/
def extendShellProjection (A : Set ℝ) (hA : MeasurableSet A)
    (Y : Submodule ℝ (RealLp p)) (Q : supportedSubmodule (p := p) A →L[ℝ] Y) :
    RealLp p →L[ℝ] RealLp p :=
  Y.subtypeL.comp (Q.comp ((restriction (𝕜 := ℝ) (p := p) A hA).codRestrict
    (supportedSubmodule (p := p) A) (cut_mem_supported A hA)))

private theorem extendShellProjection_apply (A : Set ℝ) (hA : MeasurableSet A)
    (Y : Submodule ℝ (RealLp p)) (Q : supportedSubmodule (p := p) A →L[ℝ] Y) (f : RealLp p) :
    extendShellProjection A hA Y Q f = (Q ⟨cut A hA f, cut_mem_supported A hA f⟩ : RealLp p) :=
  rfl

theorem extendShellProjection_mem (A : Set ℝ) (hA : MeasurableSet A)
    (Y : Submodule ℝ (RealLp p)) (Q : supportedSubmodule (p := p) A →L[ℝ] Y) (f : RealLp p) :
    extendShellProjection A hA Y Q f ∈ Y :=
  (Q _).property

theorem extendShellProjection_localized (A : Set ℝ) (hA : MeasurableSet A)
    (Y : Submodule ℝ (RealLp p)) (hY : Y ≤ supportedSubmodule A)
    (Q : supportedSubmodule (p := p) A →L[ℝ] Y) :
    LocalizedOperator A hA (extendShellProjection A hA Y Q) := by
  constructor
  · intro f
    have hs : cut A hA (cut A hA f) = cut A hA f := by
      apply cut_eq_self
      filter_upwards [coeFn_cut A hA f] with x hx hxA
      rw [hx, Set.indicator_of_notMem hxA]
    rw [extendShellProjection_apply, extendShellProjection_apply]
    have he : (⟨cut A hA f, cut_mem_supported A hA f⟩ : supportedSubmodule (p := p) A) =
        ⟨cut A hA (cut A hA f), cut_mem_supported A hA _⟩ := Subtype.ext hs.symm
    rw [he]
  · intro f
    exact hY (extendShellProjection_mem A hA Y Q f)

theorem extendShellProjection_fix (A : Set ℝ) (hA : MeasurableSet A)
    (Y : Submodule ℝ (RealLp p)) (hY : Y ≤ supportedSubmodule A)
    (Q : supportedSubmodule (p := p) A →L[ℝ] Y)
    (hQ : ∀ y (hy : y ∈ Y), Q ⟨y, hY hy⟩ = ⟨y, hy⟩) (y : RealLp p) (hy : y ∈ Y) :
    extendShellProjection A hA Y Q y = y := by
  rw [extendShellProjection_apply]
  have he : (⟨cut A hA y, cut_mem_supported A hA y⟩ : supportedSubmodule (p := p) A) =
      ⟨y, hY hy⟩ := Subtype.ext (cut_eq_self A hA y (hY hy))
  rw [he, hQ y hy]


theorem norm_extendShellProjection_le (A : Set ℝ) (hA : MeasurableSet A)
    (Y : Submodule ℝ (RealLp p)) (Q : supportedSubmodule (p := p) A →L[ℝ] Y) :
    ‖extendShellProjection A hA Y Q‖ ≤ ‖Q‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Q) fun f => ?_
  rw [extendShellProjection_apply]
  change ‖Q ⟨cut A hA f, cut_mem_supported A hA f⟩‖ ≤ ‖Q‖ * ‖f‖
  apply (Q.le_opNorm _).trans
  exact mul_le_mul_of_nonneg_left (cut_norm_le A hA f) (norm_nonneg Q)

/-- The range of the sum of local projections is the closed span of their
ranges. -/
theorem shellProjection_range
    (T : ℕ → RealLp p →L[ℝ] RealLp p) (P : RealLp p →L[ℝ] RealLp p)
    (Y : ℕ → Submodule ℝ (RealLp p))
    (hT : ∀ i, LinearMap.range (T i).toLinearMap = Y i)
    (hfix : ∀ i f, P (T i f) = T i f)
    (hlim : ∀ f, Tendsto (fun n => ∑ i ∈ range n, T i f) atTop (𝓝 (P f))) :
    LinearMap.range P.toLinearMap = (⨆ i, Y i).topologicalClosure := by
  apply le_antisymm
  · rintro _ ⟨f, rfl⟩
    apply (Submodule.isClosed_topologicalClosure _).mem_of_tendsto (hlim f)
    apply Eventually.of_forall fun n => Submodule.sum_mem _ fun i _ => ?_
    exact Submodule.le_topologicalClosure _
      (le_iSup Y i ((hT i).le (LinearMap.mem_range_self (T i).toLinearMap f)))
  · let F := (P - ContinuousLinearMap.id ℝ (RealLp p)).toLinearMap.ker
    have hclosed : IsClosed (F : Set (RealLp p)) := ContinuousLinearMap.isClosed_ker _
    have hle : (⨆ i, Y i) ≤ F := by
      refine iSup_le fun i y hy => ?_
      obtain ⟨f, rfl⟩ := (hT i).ge hy
      change P (T i f) - T i f = 0
      rw [hfix, sub_self]
    intro y hy
    have hF := (Submodule.topologicalClosure_minimal _ hle hclosed) hy
    refine ⟨y, sub_eq_zero.mp ?_⟩
    exact hF

end ShowcaseProofs.D
