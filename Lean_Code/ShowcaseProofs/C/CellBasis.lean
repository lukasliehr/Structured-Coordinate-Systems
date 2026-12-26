module

public import Lean_Code.ShowcaseProofs.C.LocalHaar
public import Lean_Code.ShowcaseProofs.C.SignedAffine
public import Lean_Code.PositiveTranslates.Local.StepBridge
public import Lean_Code.PositiveTranslates.Machine.Intervals
public import Lean_Code.Basis.Transport

@[expose] public section

/-! Transport of the unit Haar basis to signed coordinate cells and their kernels. -/

noncomputable section

open Filter Finset MeasureTheory
open scoped ENNReal Topology
open PositiveBiorthogonal
open SchauderTranslates.LpConstruction
open StructuredBases

namespace ShowcaseProofs

section Tail

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Removing the first vector gives a basis of the kernel of its coordinate. -/
def basisTail (b : SchauderBasis 𝕜 X) : SchauderBasis 𝕜 (b.coord 0).ker :=
  ofCoord
    (fun i => ⟨b (i + 1), LinearMap.mem_ker.mpr (by simp [coord_apply_basis])⟩)
    (fun i => (b.coord (i + 1)).comp (b.coord 0).ker.subtypeL)
    (by
      intro i j
      change b.coord (i + 1) (b (j + 1)) = _
      simp [coord_apply_basis])
    (by
      intro x
      apply tendsto_subtype_rng.mpr
      have ht := (tendsto_expansion b x.val).comp (tendsto_add_atTop_nat 1)
      convert ht using 1
      funext N
      rw [Submodule.coe_sum]
      change (∑ i ∈ range N, b.coord (i + 1) x.val • b (i + 1)) =
        ∑ i ∈ range (N + 1), b.coord i x.val • b i
      rw [sum_range_succ']
      have hx : b.coord 0 x.val = 0 := x.property
      simp [hx])

@[simp] theorem basisTail_val (b : SchauderBasis 𝕜 X) (n : ℕ) :
    ((basisTail b n).val : X) = b (n + 1) := rfl

theorem basisTail_proj_val (b : SchauderBasis 𝕜 X) (n : ℕ) (x : (b.coord 0).ker) :
    ((basisTail b).proj n x).val = b.proj (n + 1) x.val := by
  rw [SchauderBasis.proj_apply, SchauderBasis.proj_apply, sum_range_succ', Submodule.coe_sum]
  have hx : b.coord 0 x.val = 0 := x.property
  simp [hx, basisTail]

theorem norm_basisTail_proj_le (b : SchauderBasis 𝕜 X) (n : ℕ) :
    ‖(basisTail b).proj n‖ ≤ ‖b.proj (n + 1)‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  change ‖((basisTail b).proj n x).val‖ ≤ _
  rw [basisTail_proj_val]
  exact (b.proj (n + 1)).le_opNorm x.val

end Tail

section Cells

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [Fact (1 ≤ p)] in
private theorem unitSubmodule_eq :
    supportedLpSubmodule p volume (gridUnit 0).carrier =
      supportedLpSubmodule p volume (Set.Ico (0 : ℝ) 1) := by
  have he : (gridUnit 0).carrier = Set.Ioc (0 : ℝ) 1 := by
    simp [gridUnit, IntervalCell.carrier]
  have h := StructuredBases.PositiveTranslates.Local.ae_mem_Ioc_iff_mem_Ico 0 1
  rw [he]
  ext f
  change SupportedOn f (Set.Ioc (0 : ℝ) 1) ↔ SupportedOn f (Set.Ico (0 : ℝ) 1)
  constructor
  · intro hf
    filter_upwards [hf, h] with x hf hx hnot
    exact hf (mt hx.mp hnot)
  · intro hf
    filter_upwards [hf, h] with x hf hx hnot
    exact hf (mt hx.mpr hnot)

private def unitSubmoduleEquiv :
    supportedLpSubmodule p volume (gridUnit 0).carrier ≃ₗᵢ[ℂ]
      supportedLpSubmodule p volume (Set.Ico (0 : ℝ) 1) where
  toLinearEquiv := LinearEquiv.ofEq _ _ (unitSubmodule_eq (p := p))
  norm_map' := fun _ => rfl

/-- Local basis data recorded on the actual supported submodule. -/
structure CellHaarData (p : ℝ≥0∞) [Fact (1 ≤ p)] (A : Set ℝ) where
  basis : SchauderBasis ℂ (supportedLpSubmodule p volume A)
  step : ∀ i, IsCompactStep p (basis i).val
  norm : ∀ i, ‖basis i‖ = 1
  prefix_le : ∀ n, ‖basis.proj n‖ ≤ 1
  coeff_lower : ∀ (s : Finset ℕ) (a : ℕ → ℂ),
    ∑ i ∈ s, ‖a i‖ ^ p.toReal ≤ ‖∑ i ∈ s, a i • basis i‖ ^ p.toReal

/-- An isometry from the unit-supported submodule transports all Haar estimates on one basis. -/
theorem exists_cellHaarData {A : Set ℝ} (hp2 : 2 ≤ p.toReal) (hpf : p ≠ ∞)
    (T : supportedLpSubmodule p volume (Set.Ico (0 : ℝ) 1) ≃ₗᵢ[ℂ] supportedLpSubmodule p volume A)
    (hstep : ∀ f, IsCompactStep p f.val → IsCompactStep p (T f).val)
    (e : LebesgueLp ℂ p)
    (hfirst : ∀ f, f.val = intervalAtom p (0, 1) → (T f).val = e) :
    ∃ D : CellHaarData p A, (D.basis 0).val = e := by
  let q := ENNReal.conjExponent p
  have hq1 : Fact (1 ≤ q) := ⟨by
    change 1 ≤ 1 + (p - 1)⁻¹
    exact self_le_add_right _ _⟩
  let H := dyadicHaarBasis (p := p) (q := q) hpf
  let U := (unitSubmoduleEquiv (p := p)).trans T
  let b := transport H U.toContinuousLinearEquiv
  have hU (f : supportedLpSubmodule p volume (gridUnit 0).carrier) :
      IsCompactStep p f.val → IsCompactStep p (U f).val := fun hf => hstep _ hf
  have hnorm (i : ℕ) : ‖b i‖ = 1 := by
    change ‖U (H i)‖ = 1
    rw [U.norm_map]
    exact norm_dyadicHaarVector hpf i
  have hpre (n : ℕ) : ‖b.proj n‖ ≤ 1 := by
    rw [show ‖b.proj n‖ = ‖H.proj n‖ from norm_transport_proj H U n]
    exact norm_dyadicHaarBasis_proj_le (q := q) hpf n
  have hlower (s : Finset ℕ) (a : ℕ → ℂ) :
      ∑ i ∈ s, ‖a i‖ ^ p.toReal ≤ ‖∑ i ∈ s, a i • b i‖ ^ p.toReal := by
    classical
    obtain ⟨M, hM⟩ := s.bddAbove
    let N := M + 1
    have hs : s ⊆ range N := fun j hj => mem_range.mpr ((hM hj).trans_lt (Nat.lt_succ_self M))
    let z (i : ℕ) := if i ∈ s then a i else 0
    have hz (i : ℕ) : ‖z i‖ ^ p.toReal = if i ∈ s then ‖a i‖ ^ p.toReal else 0 := by
      by_cases hi : i ∈ s <;> simp [z, hi, Real.zero_rpow (by linarith : p.toReal ≠ 0)]
    have hz' (i : ℕ) : z i • dyadicHaarVector p i = if i ∈ s then a i • dyadicHaarVector p i else 0 := by
      by_cases hi : i ∈ s <;> simp [z, hi]
    have hl := dyadicHaar_lower hp2 hpf z N
    simp only [hz, hz', sum_ite_mem, inter_eq_right.mpr hs] at hl
    have he : (∑ i ∈ s, a i • b i) = U (∑ i ∈ s, a i • H i) := by
      simp [b, map_sum]
    rw [he, U.norm_map]
    change ∑ i ∈ s, ‖a i‖ ^ p.toReal ≤
      ‖(↑(∑ i ∈ s, a i • H i) : LebesgueLp ℂ p)‖ ^ p.toReal
    rw [Submodule.coe_sum]
    exact hl
  refine ⟨⟨b, fun i => hU (H i) (dyadicHaarVector_isCompactStep i), hnorm, hpre, hlower⟩, ?_⟩
  exact hfirst _ (StructuredBases.PositiveTranslates.gridUnit_indicator_eq_intervalAtom p)

/-- A normalized real step has a local Haar basis on its nonzero cells, starting with the step. -/
theorem exists_cellHaarData_of_step (hp2 : 2 ≤ p.toReal) (hpf : p ≠ ∞)
    {e : LebesgueLp ℂ p} (D : DisjointStepData p e) (he : ‖e‖ = 1) :
    ∃ B : CellHaarData p D.supportSet, (B.basis 0).val = e := by
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le (Fact.out : 1 ≤ p))
  obtain ⟨T, hstep, hfirst⟩ := exists_signed_affine_of_step hp0 hpf D he
  exact exists_cellHaarData hp2 hpf T hstep e hfirst

end Cells


section Gaps

open Set
open StructuredBases.PositiveTranslates.Machine

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [Fact (1 ≤ p)] in
private theorem gap_indicator {A : Set ℝ} (hA : GapList A) :
    MeasurableSet A ∧ (volume : Measure ℝ) A ≠ ∞ ∧
      ∃ v : LebesgueLp ℂ p, IsCompactStep p v ∧
        (v : ℝ → ℂ) =ᵐ[volume] A.indicator (fun _ => 1) := by
  induction hA with
  | empty =>
      exact ⟨MeasurableSet.empty, by simp, 0, (stepSpace p).zero_mem,
        (Lp.coeFn_zero ℂ p volume).trans (Filter.Eventually.of_forall fun _ => by simp)⟩
  | cons a b A hab hd hA ih =>
      obtain ⟨hAm, hAfin, v, hv, hvae⟩ := ih
      refine ⟨measurableSet_Ico.union hAm, ?_, intervalAtom p (a, b) + v,
        (intervalAtom_isCompactStep p (a, b)).add hv, ?_⟩
      · rw [measure_union hd hAm]
        exact ENNReal.add_ne_top.mpr ⟨by simp [Real.volume_Ico], hAfin⟩
      · filter_upwards [Lp.coeFn_add (intervalAtom p (a, b)) v,
          intervalAtom_ae p (a, b), hvae] with x hsum h₁ h₂
        rw [hsum, Pi.add_apply, h₁, h₂]
        by_cases h₁ : x ∈ Set.Ico a b
        · have h₂ : x ∉ A := fun h => Set.disjoint_left.mp hd h₁ h
          simp [h₁, h₂]
        · by_cases h₂ : x ∈ A <;> simp [h₁, h₂]

private theorem gap_measure_pos {A : Set ℝ} (hA : GapList A) (hne : A.Nonempty) :
    0 < (volume : Measure ℝ) A := by
  cases hA with
  | empty => simp at hne
  | cons a b A hab _ _ =>
      apply lt_of_lt_of_le _ (measure_mono subset_union_left)
      rw [Real.volume_Ico]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)

omit [Fact (1 ≤ p)] in
private theorem supportedLpSubmodule_congr_ae {A B : Set ℝ}
    (h : ∀ᵐ x ∂volume, x ∈ A ↔ x ∈ B) :
    supportedLpSubmodule p volume A = supportedLpSubmodule p volume B := by
  ext f
  change SupportedOn f A ↔ SupportedOn f B
  constructor
  · intro hf
    filter_upwards [hf, h] with x hf hx hnot
    exact hf (mt hx.mp hnot)
  · intro hf
    filter_upwards [hf, h] with x hf hx hnot
    exact hf (mt hx.mpr hnot)

/-- A nonempty gap has a local Haar basis with contractive prefixes and the lower power estimate. -/
theorem exists_cellHaarData_of_gap (hp2 : 2 ≤ p.toReal) (hpf : p ≠ ∞)
    {A : Set ℝ} (hA : GapList A) (hne : A.Nonempty) : Nonempty (CellHaarData p A) := by
  obtain ⟨hAm, hAfin, v, hv, hvae⟩ := gap_indicator (p := p) hA
  have hm := gap_measure_pos hA hne
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le (Fact.out : 1 ≤ p))
  have hvi : v = indicatorConstLp p hAm hAfin (1 : ℂ) :=
    Lp.ext (hvae.trans indicatorConstLp_coeFn.symm)
  have hvnorm : 0 < ‖v‖ := by
    rw [hvi, norm_indicatorConstLp hp0 hpf, norm_one, one_mul]
    exact Real.rpow_pos_of_pos (ENNReal.toReal_pos hm.ne' hAfin) _
  let e : LebesgueLp ℂ p := ‖v‖⁻¹ • v
  have he : IsCompactStep p e := hv.smul _
  have henorm : ‖e‖ = 1 := by
    change ‖‖v‖⁻¹ • v‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvnorm), inv_mul_cancel₀ hvnorm.ne']
  obtain ⟨D⟩ := he.disjoint_data
  obtain ⟨B, _⟩ := exists_cellHaarData_of_step hp2 hpf D henorm
  have hset : ∀ᵐ x ∂volume, x ∈ D.supportSet ↔ x ∈ A := by
    filter_upwards [D.valueFunction_ae, Lp.coeFn_smul (‖v‖⁻¹ : ℝ) v, hvae] with x hx he hxv
    rw [← D.valueFunction_ne_zero_iff]
    change e x = _ at he
    have he' : (D.valueFunction x : ℂ) = ‖v‖⁻¹ • A.indicator (fun _ => (1 : ℂ)) x := by
      rw [← hx, he, Pi.smul_apply, hxv]
    have hn : (‖v‖⁻¹ : ℝ) ≠ 0 := inv_ne_zero hvnorm.ne'
    rw [← Complex.ofReal_ne_zero, he']
    by_cases hi : x ∈ A
    · rw [Set.indicator_of_mem hi]
      exact iff_of_true (smul_ne_zero hn one_ne_zero) hi
    · simp [hi]
  let S := LinearEquiv.ofEq (supportedLpSubmodule p volume D.supportSet)
    (supportedLpSubmodule p volume A) (supportedLpSubmodule_congr_ae hset)
  let U : supportedLpSubmodule p volume D.supportSet ≃ₗᵢ[ℂ] supportedLpSubmodule p volume A :=
    { S with norm_map' := fun _ => rfl }
  let b := transport B.basis U.toContinuousLinearEquiv
  refine ⟨⟨b, fun i => B.step i, fun i => B.norm i, fun n => ?_, fun s a => ?_⟩⟩
  · exact (norm_transport_proj B.basis U n).trans_le (B.prefix_le n)
  · have heq : (∑ i ∈ s, a i • b i) = U (∑ i ∈ s, a i • B.basis i) := by simp [b, map_sum]
    rw [heq, U.norm_map]
    exact B.coeff_lower s a

end Gaps

end ShowcaseProofs
