module

public import Lean_Code.ShowcaseProofs.D.BandAxisConvolution
public import Mathlib.Analysis.Fourier.AddCircleMulti

@[expose] public section

/-! Descend a function vanishing near the boundary of the frequency cube
to the unit torus used for its Fourier series. -/

noncomputable section
open Set Function Topology
open scoped Topology

namespace ShowcaseProofs.D

def unitFourierBox (k : ℕ) : Set (BandCoordinates k) :=
  Set.pi Set.univ (fun _ => Set.Icc (-(1 / 2) : ℝ) (1 / 2))

def unitTorusBoxMap (k : ℕ) : C(unitFourierBox k, UnitAddTorus (Fin k)) where
  toFun x i := (x.val i : UnitAddCircle)
  continuous_toFun := by
    apply continuous_pi
    intro i
    exact (AddCircle.continuous_mk' (1 : ℝ)).comp ((continuous_apply i).comp continuous_subtype_val)

theorem unitTorusBoxMap_surjective (k : ℕ) : Surjective (unitTorusBoxMap k) := by
  intro z
  let F (i : Fin k) : ℝ := (AddCircle.equivIoc 1 (-(1 / 2) : ℝ) (z i)).val
  have hF (i : Fin k) : F i ∈ Ioc (-(1 / 2) : ℝ) (1 / 2) := by
    simpa only [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] using
      (AddCircle.equivIoc 1 (-(1 / 2) : ℝ) (z i)).property
  refine ⟨⟨F, fun i _ => ⟨(hF i).1.le, (hF i).2⟩⟩, ?_⟩
  funext i
  exact AddCircle.coe_equivIoc (p := (1 : ℝ)) (a := -(1 / 2 : ℝ))

private theorem unitTorusBoxMap_inj_interior {k : ℕ} {x y : unitFourierBox k}
    (hx : ∀ i, x.val i ∈ Ioo (-(1 / 2) : ℝ) (1 / 2))
    (hxy : unitTorusBoxMap k x = unitTorusBoxMap k y) : x = y := by
  apply Subtype.ext
  funext i
  have h := congrFun hxy i
  have hy := y.property i (mem_univ i)
  by_cases he : y.val i < 1 / 2
  · exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := 1) (a := -(1 / 2 : ℝ))
      ⟨(hx i).1.le, by linarith [(hx i).2]⟩ ⟨hy.1, by linarith⟩).mp h
  · exact (AddCircle.coe_eq_coe_iff_of_mem_Ioc (p := 1) (a := -(1 / 2 : ℝ))
      ⟨(hx i).1, by linarith [(hx i).2]⟩ ⟨by linarith [le_of_not_gt he], by linarith [hy.2]⟩).mp h

theorem unitTorusBoxMap_quotient (k : ℕ) : IsQuotientMap (unitTorusBoxMap k) := by
  letI : CompactSpace (unitFourierBox k) := isCompact_iff_compactSpace.mp
    (isCompact_univ_pi fun _ => isCompact_Icc)
  exact IsQuotientMap.of_surjective_continuous
    (unitTorusBoxMap_surjective k) (unitTorusBoxMap k).continuous

theorem unitTorusBoxLift_factors {k : ℕ} (f : C(BandCoordinates k, ℂ))
    (hf : ∀ x : unitFourierBox k, (¬∀ i, x.val i ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) → f x.val = 0) :
    FactorsThrough (f.comp (⟨Subtype.val, continuous_subtype_val⟩ : C(unitFourierBox k, BandCoordinates k)))
      (unitTorusBoxMap k) := by
  intro x y hxy
  by_cases hx : ∀ i, x.val i ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)
  · exact congrArg _ (unitTorusBoxMap_inj_interior hx hxy)
  by_cases hy : ∀ i, y.val i ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)
  · exact congrArg _ (unitTorusBoxMap_inj_interior hy hxy.symm).symm
  exact (hf x hx).trans (hf y hy).symm

def unitTorusBoxLift {k : ℕ} (f : C(BandCoordinates k, ℂ))
    (hf : ∀ x : unitFourierBox k, (¬∀ i, x.val i ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) → f x.val = 0) :
    C(UnitAddTorus (Fin k), ℂ) :=
  (unitTorusBoxMap_quotient k).lift (f.comp ⟨Subtype.val, continuous_subtype_val⟩)
    (unitTorusBoxLift_factors f hf)

theorem unitTorusBoxLift_apply {k : ℕ} (f : C(BandCoordinates k, ℂ))
    (hf : ∀ x : unitFourierBox k, (¬∀ i, x.val i ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) → f x.val = 0)
    (x : unitFourierBox k) :
    unitTorusBoxLift f hf (unitTorusBoxMap k x) = f x.val :=
  congrArg (fun F : C(unitFourierBox k, ℂ) => F x)
    ((unitTorusBoxMap_quotient k).lift_comp _ (unitTorusBoxLift_factors f hf))

end ShowcaseProofs.D
