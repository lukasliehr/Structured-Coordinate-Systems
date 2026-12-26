module

public import Lean_Code.ShowcaseProofs.D.FiniteGridSymbol
public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section

/-! Integrate against the cutoff by partitioning Euclidean space into unit lattice cells. -/

noncomputable section
open Set Filter MeasureTheory Finset
open scoped ENNReal Pointwise

namespace ShowcaseProofs.D

def finiteGridUnitCell (k : ℕ) : Set (BandEuclidean k) :=
  {x | ∀ i : Fin k, x i ∈ Ioc (0 : ℝ) 1}

theorem measurableSet_finiteGridUnitCell (k : ℕ) : MeasurableSet (finiteGridUnitCell k) := by
  have he : finiteGridUnitCell k =
      ⋂ i : Fin k, (EuclideanSpace.proj (𝕜 := ℝ) i) ⁻¹' Ioc (0 : ℝ) 1 := by
    ext x
    simp [finiteGridUnitCell]
  rw [he]
  exact MeasurableSet.iInter fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable
    measurableSet_Ioc

@[instance_reducible] def finiteGridAddAction (k : ℕ) : AddAction (Fin k → ℤ) (BandEuclidean k) where
  vadd j x := x + integerGridPoint j
  zero_vadd x := by ext i; change x i + ((0 : ℤ) : ℝ) = x i; simp
  add_vadd j l x := by
    ext i
    change x i + (((j i + l i : ℤ) : ℝ)) = x i + (l i : ℝ) + (j i : ℝ)
    push_cast
    ring

local instance (k : ℕ) : AddAction (Fin k → ℤ) (BandEuclidean k) := finiteGridAddAction k

private theorem finiteGrid_vadd_eq {k : ℕ} (j : Fin k → ℤ) (x : BandEuclidean k) :
    j +ᵥ x = x + integerGridPoint j := rfl

local instance (k : ℕ) : MeasurableConstVAdd (Fin k → ℤ) (BandEuclidean k) where
  measurable_const_vadd j := (continuous_id.add (continuous_const (y := integerGridPoint j))).measurable

local instance (k : ℕ) : VAddInvariantMeasure (Fin k → ℤ) (BandEuclidean k) volume where
  measure_preimage_vadd j s hs :=
    (measurePreserving_add_right (volume : Measure (BandEuclidean k)) (integerGridPoint j)).measure_preimage hs.nullMeasurableSet

private theorem isAddFundamentalDomain_finiteGridUnitCell (k : ℕ) :
    IsAddFundamentalDomain (Fin k → ℤ) (finiteGridUnitCell k) volume := by
  apply IsAddFundamentalDomain.mk' (measurableSet_finiteGridUnitCell k).nullMeasurableSet
  intro x
  refine ⟨fun i => 1 - ⌈x i⌉, ?_, ?_⟩
  · intro i
    change x i + ((1 - ⌈x i⌉ : ℤ) : ℝ) ∈ Ioc (0 : ℝ) 1
    push_cast
    exact ⟨by linarith [Int.ceil_lt_add_one (x i)], by linarith [Int.le_ceil (x i)]⟩
  · intro j hj
    funext i
    have hi : x i + (j i : ℝ) ∈ Ioc (0 : ℝ) 1 := hj i
    have he : ⌈x i + (j i : ℝ)⌉ = (1 : ℤ) :=
      Int.ceil_eq_iff.mpr (by simpa using hi)
    rw [Int.ceil_add_intCast] at he
    omega

private def finiteGridLocalShifts (k : ℕ) : Finset (Fin k → ℤ) :=
  Fintype.piFinset (fun _ => {-1, 0})

private theorem finiteGridPartitionProduct_shift_zero {k : ℕ} {x : BandEuclidean k}
    (hx : x ∈ finiteGridUnitCell k) {j : Fin k → ℤ} (hj : j ∉ finiteGridLocalShifts k) :
    finiteGridPartitionProduct (x + integerGridPoint j) = 0 := by
  classical
  simp only [finiteGridLocalShifts, Fintype.mem_piFinset, not_forall, Finset.mem_insert,
    Finset.mem_singleton, not_or] at hj
  obtain ⟨i, hneg, hzero⟩ := hj
  apply finiteGridPartitionProduct_zero i
  change (2 : ℝ) / 3 ≤ |x i + (j i : ℝ)|
  have hxi := hx i
  by_cases h : 1 ≤ j i
  · have hc : (1 : ℝ) ≤ (j i : ℝ) := by exact_mod_cast h
    linarith [hxi.1, le_abs_self (x i + (j i : ℝ))]
  · have hc : (j i : ℝ) ≤ -2 := by exact_mod_cast (show j i ≤ -2 by omega)
    linarith [hxi.2, neg_le_abs (x i + (j i : ℝ))]

/-- A periodic integrand times the partition cutoff integrates to one period. -/
theorem integral_finiteGridPartitionProduct {k : ℕ} (H : BandEuclidean k → ℂ)
    (hH : Continuous H) (hper : ∀ j x, H (x + integerGridPoint j) = H x) :
    (∫ x, H x * (finiteGridPartitionProduct x : ℂ)) = ∫ x in finiteGridUnitCell k, H x := by
  let ψ := finiteGridPartitionProduct (k := k)
  let f (x : BandEuclidean k) := H x * (ψ x : ℂ)
  have hf : Continuous f := hH.mul (Complex.continuous_ofReal.comp
    (finiteGridPartitionProduct_smooth k).continuous)
  have hc : HasCompactSupport f := by
    apply HasCompactSupport.of_support_subset_isCompact (finiteGridPartitionProduct_hasCompactSupport k)
    intro x hx
    apply subset_closure
    intro h
    exact hx (by simp [f, ψ, h])
  change (∫ x, f x) = _
  rw [(isAddFundamentalDomain_finiteGridUnitCell k).integral_eq_tsum'' f (hf.integrable_of_hasCompactSupport hc),
    tsum_eq_sum (s := finiteGridLocalShifts k)]
  · have hint (j : Fin k → ℤ) :
        IntegrableOn (fun x => f (j +ᵥ x)) (finiteGridUnitCell k) := by
      apply Integrable.integrableOn
      exact ((measurePreserving_add_right volume (integerGridPoint j)).integrable_comp
        hf.aestronglyMeasurable).mpr (hf.integrable_of_hasCompactSupport hc)
    rw [← integral_finsetSum (finiteGridLocalShifts k) (fun j _ => hint j)]
    apply setIntegral_congr_fun (measurableSet_finiteGridUnitCell k)
    intro x hx
    simp only [finiteGrid_vadd_eq, f, hper, ← Finset.mul_sum, ← Complex.ofReal_sum]
    have hs := (hasSum_finiteGridPartitionProduct x).tsum_eq
    change (∑' j : Fin k → ℤ, finiteGridPartitionProduct (x + integerGridPoint j)) = 1 at hs
    rw [tsum_eq_sum (s := finiteGridLocalShifts k)
      (fun j hj => finiteGridPartitionProduct_shift_zero hx hj)] at hs
    rw [show (∑ j ∈ finiteGridLocalShifts k, ψ (x + integerGridPoint j)) = 1 from hs]
    simp
  · intro j hj
    rw [← integral_zero (μ := volume.restrict (finiteGridUnitCell k)) (G := ℂ)]
    apply setIntegral_congr_fun (measurableSet_finiteGridUnitCell k)
    intro x hx
    simp [finiteGrid_vadd_eq, f, ψ, finiteGridPartitionProduct_shift_zero hx hj]

end ShowcaseProofs.D
