module

public import Lean_Code.ShowcaseProofs.D.DyadicIntervals
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

/-! Maximal bad dyadic intervals in the weak estimate of ft:bands. -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal

namespace ShowcaseProofs.D

def dyadicBad (f : ℝ → ℂ) (t : ℝ) (j k : ℤ) : Prop :=
  t * (2 : ℝ) ^ j < ∫ x in dyadicInterval j k, ‖f x‖

def dyadicMaximalBad (f : ℝ → ℂ) (t : ℝ) (i : ℤ × ℤ) : Prop :=
  dyadicBad f t i.1 i.2 ∧ ∀ J > i.1, ¬ dyadicBad f t J (dyadicAncestorIndex i.1 J i.2)

abbrev DyadicBadIndex (f : ℝ → ℂ) (t : ℝ) := {i : ℤ × ℤ // dyadicMaximalBad f t i}

theorem measurableSet_dyadicInterval (j k : ℤ) : MeasurableSet (dyadicInterval j k) :=
  measurableSet_Ioc

theorem volume_dyadicInterval (j k : ℤ) :
    volume (dyadicInterval j k) = ENNReal.ofReal ((2 : ℝ) ^ j) := by
  rw [dyadicInterval, Real.volume_Ioc]
  congr 1
  ring

theorem exists_dyadicInterval_mem (x : ℝ) (j : ℤ) : ∃ k, x ∈ dyadicInterval j k := by
  have h : 0 < (2 : ℝ) ^ j := by positivity
  let k : ℤ := ⌈x / (2 : ℝ) ^ j⌉ - 1
  refine ⟨k, ?_, ?_⟩
  · apply (lt_div_iff₀ h).mp
    dsimp only [k]
    push_cast
    linarith [Int.ceil_lt_add_one (x / (2 : ℝ) ^ j)]
  · apply (div_le_iff₀ h).mp
    dsimp only [k]
    push_cast
    linarith [Int.le_ceil (x / (2 : ℝ) ^ j)]

theorem exists_maximal_dyadicBad_of_mem {f : ℝ → ℂ} (hf : Integrable f) {t : ℝ} (ht : 0 < t)
    {x : ℝ} {j k : ℤ} (hbad : dyadicBad f t j k) (hx : x ∈ dyadicInterval j k) :
    ∃ i : DyadicBadIndex f t, x ∈ dyadicInterval i.val.1 i.val.2 := by
  let I : Set ℤ := {j | ∃ k, dyadicBad f t j k ∧ x ∈ dyadicInterval j k}
  have hI : I.Nonempty := ⟨j, k, hbad, hx⟩
  obtain ⟨B, hB⟩ := pow_unbounded_of_one_lt ((∫ x, ‖f x‖) / t) (by norm_num : (1 : ℝ) < 2)
  have hIbd : BddAbove I := by
    refine ⟨B, fun J hJ => ?_⟩
    obtain ⟨l, hl, _⟩ := hJ
    have hi : (∫ x in dyadicInterval J l, ‖f x‖) ≤ ∫ x, ‖f x‖ :=
      setIntegral_le_integral hf.norm (Eventually.of_forall fun _ => norm_nonneg _)
    have hlen : (2 : ℝ) ^ J < (∫ x, ‖f x‖) / t := by
      apply (lt_div_iff₀ ht).mpr
      rw [mul_comm]
      exact hl.trans_le hi
    by_contra! h
    have he := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h.le
    rw [zpow_natCast] at he
    linarith
  let J := sSup I
  obtain ⟨l, hl, hlx⟩ := Int.csSup_mem hI hIbd
  refine ⟨⟨(J, l), hl, fun J' hJJ hbad' => ?_⟩, hlx⟩
  have hmem : J' ∈ I := ⟨_, hbad', dyadicInterval_subset_ancestor hJJ.le l hlx⟩
  exact hJJ.not_ge (le_csSup hIbd hmem)

theorem pairwise_disjoint_maximalDyadicBad (f : ℝ → ℂ) (t : ℝ) :
    Pairwise (fun (i j : DyadicBadIndex f t) =>
      Disjoint (dyadicInterval i.val.1 i.val.2) (dyadicInterval j.val.1 j.val.2)) := by
  have hcase (i j : DyadicBadIndex f t) (hij : i.val.1 < j.val.1) :
      Disjoint (dyadicInterval i.val.1 i.val.2) (dyadicInterval j.val.1 j.val.2) := by
    apply dyadicInterval_disjoint_coarser hij.le
    intro he
    apply i.property.2 j.val.1 hij
    rw [he]
    exact j.property.1
  intro i j hne
  rcases lt_trichotomy i.val.1 j.val.1 with h | h | h
  · exact hcase i j h
  · rw [h]
    exact dyadicInterval_disjoint_same_level _ (fun hn => hne (Subtype.ext (Prod.ext h hn)))
  · exact (hcase j i h).symm

theorem integral_maximalDyadicBad_upper {f : ℝ → ℂ} (hf : Integrable f) {t : ℝ}
    (i : DyadicBadIndex f t) :
    (∫ x in dyadicInterval i.val.1 i.val.2, ‖f x‖) ≤ 2 * t * (2 : ℝ) ^ i.val.1 := by
  obtain ⟨⟨j, k⟩, hi⟩ := i
  change (∫ x in dyadicInterval j k, ‖f x‖) ≤ _
  have hp : (∫ x in dyadicInterval (j + 1) (dyadicAncestorIndex j (j + 1) k), ‖f x‖) ≤
      t * (2 : ℝ) ^ (j + 1) := le_of_not_gt (hi.2 _ (by omega))
  have hm := setIntegral_mono_set hf.norm.integrableOn (ae_of_all _ fun x => norm_nonneg (f x))
    ((dyadicInterval_subset_ancestor (show j ≤ j + 1 by omega) k).eventuallyLE)
  exact hm.trans (hp.trans_eq (by rw [zpow_add₀ (by norm_num), zpow_one]; ring))

/-- The triple interval about the center of a bad dyadic cell. -/
def dyadicTriple (j k : ℤ) : Set ℝ :=
  Ioc (((k : ℝ) - 1) * (2 : ℝ) ^ j) (((k : ℝ) + 2) * (2 : ℝ) ^ j)

theorem volume_dyadicTriple (j k : ℤ) :
    volume (dyadicTriple j k) = 3 * ENNReal.ofReal ((2 : ℝ) ^ j) := by
  rw [dyadicTriple, Real.volume_Ioc, ← ENNReal.ofReal_ofNat 3,
    ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

/-- The weak-estimate measure budget, valid for both the selected cells
and their triple enlargements. -/
theorem dyadic_badUnion_measure_budget {f : ℝ → ℂ} (hf : Integrable f) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal t * volume (⋃ i : DyadicBadIndex f t, dyadicInterval i.val.1 i.val.2) ≤
      ENNReal.ofReal (∫ x, ‖f x‖) ∧
    ENNReal.ofReal t * volume (⋃ i : DyadicBadIndex f t, dyadicTriple i.val.1 i.val.2) ≤
      3 * ENNReal.ofReal (∫ x, ‖f x‖) := by
  let W (i : DyadicBadIndex f t) := dyadicInterval i.val.1 i.val.2
  have hsum := hasSum_integral_iUnion (f := fun x => ‖f x‖) (μ := volume)
    (fun i : DyadicBadIndex f t => measurableSet_dyadicInterval i.val.1 i.val.2)
    (pairwise_disjoint_maximalDyadicBad f t) hf.norm.integrableOn
  have hbound : (∑' i : DyadicBadIndex f t, ENNReal.ofReal t * volume (W i)) ≤
      ENNReal.ofReal (∫ x, ‖f x‖) := by
    refine (ENNReal.tsum_le_tsum (g := fun i => ENNReal.ofReal (∫ x in W i, ‖f x‖))
      fun i => ?_).trans ?_
    · rw [show volume (W i) = _ from volume_dyadicInterval i.val.1 i.val.2,
        ← ENNReal.ofReal_mul ht.le]
      exact ENNReal.ofReal_le_ofReal i.property.1.le
    · rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => integral_nonneg fun _ => norm_nonneg _)
        hsum.summable, hsum.tsum_eq]
      exact ENNReal.ofReal_le_ofReal (setIntegral_le_integral hf.norm
        (Eventually.of_forall fun _ => norm_nonneg _))
  constructor
  · rw [measure_iUnion (pairwise_disjoint_maximalDyadicBad f t)
      (fun i => measurableSet_dyadicInterval i.val.1 i.val.2), ← ENNReal.tsum_mul_left]
    exact hbound
  · refine (mul_le_mul' le_rfl (measure_iUnion_le _)).trans ?_
    have he (i : DyadicBadIndex f t) :
        volume (dyadicTriple i.val.1 i.val.2) = 3 * volume (W i) := by
      simp only [W, volume_dyadicTriple, volume_dyadicInterval]
    simp_rw [he]
    rw [ENNReal.tsum_mul_left, mul_left_comm, ← ENNReal.tsum_mul_left]
    exact mul_le_mul' le_rfl hbound

end ShowcaseProofs.D
