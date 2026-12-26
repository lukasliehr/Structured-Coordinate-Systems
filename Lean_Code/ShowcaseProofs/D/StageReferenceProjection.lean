module

public import Lean_Code.ShowcaseProofs.D.FiniteBlockSynthesis
public import Lean_Code.ShowcaseProofs.D.ShellProjection
public import Lean_Code.Basis.Perturbation

@[expose] public section

/-! Whole-stage prefix projections and extraction in the reference system. -/

noncomputable section
open Finset MeasureTheory StructuredBases
open scoped ENNReal

namespace ShowcaseProofs.D

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

def stageRegionBasisBound (C : ℝ) : ℝ := 6 * (1+C)^2
def stageWholePrefixBound (C : ℝ) : ℝ := stageRegionBasisBound C * (1+C) + C
def stageReferencePrefixBound (C : ℝ) : ℝ := (1+2*C) * stageWholePrefixBound C

/-- Data from the decomposition over the regions. -/
structure StageReferenceCoordinates (C : ℝ) (h : ℕ → RealLp p)
    (Y : ℕ → Submodule ℝ (RealLp p)) where
  shell : ℕ → RealLp p →L[ℝ] RealLp p
  project : RealLp p →L[ℝ] RealLp p
  project_id : ∀ f, project (project f) = project f
  project_norm : ‖project‖ ≤ C
  project_range : LinearMap.range project.toLinearMap = (⨆ j, Y j).topologicalClosure
  shell_prefix_norm : ∀ n, ‖∑ i ∈ range n, shell i‖ ≤ C
  shell_h : ∀ i j, shell i (h j) = 0
  shell_Y : ∀ i j y, y ∈ Y j → shell i y = if i = j then y else 0
  kernelBasis : SchauderBasis ℝ project.toLinearMap.ker
  kernelBasis_apply : ∀ j, (kernelBasis j).val = h j
  kernelBasis_bound : ∀ n, ‖kernelBasis.proj n‖ ≤ stageRegionBasisBound C

namespace StageReferenceCoordinates

variable {C : ℝ} {h : ℕ → RealLp p} {Y : ℕ → Submodule ℝ (RealLp p)}
variable (D : StageReferenceCoordinates C h Y)

def complement : RealLp p →L[ℝ] D.project.toLinearMap.ker :=
  (ContinuousLinearMap.id ℝ (RealLp p) - D.project).codRestrict _ fun f => by
    change D.project (f - D.project f) = 0
    rw [map_sub, D.project_id, sub_self]

theorem norm_complement_le : ‖D.complement‖ ≤ 1 + C := by
  have hc : 0 ≤ C := (norm_nonneg D.project).trans D.project_norm
  refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun f => ?_
  change ‖f - D.project f‖ ≤ _
  have hp : ‖D.project f‖ ≤ C * ‖f‖ :=
    (D.project.le_opNorm f).trans (mul_le_mul_of_nonneg_right D.project_norm (norm_nonneg _))
  rw [add_mul, one_mul]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl hp)

def wholePrefix (n : ℕ) : RealLp p →L[ℝ] RealLp p :=
  (D.project.toLinearMap.ker.subtypeL.comp ((D.kernelBasis.proj n).comp D.complement)) +
    ∑ i ∈ range n, D.shell i

theorem norm_wholePrefix_le (n : ℕ) : ‖D.wholePrefix n‖ ≤ stageWholePrefixBound C := by
  let B := D.project.toLinearMap.ker.subtypeL.comp ((D.kernelBasis.proj n).comp D.complement)
  have hs : ‖B‖ ≤ stageRegionBasisBound C * (1 + C) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by
      have hc : 0 ≤ C := (norm_nonneg D.project).trans D.project_norm
      unfold stageRegionBasisBound
      positivity) fun f => ?_
    change ‖D.kernelBasis.proj n (D.complement f)‖ ≤ _
    have hp := (D.kernelBasis.proj n).le_opNorm (D.complement f)
    have hC := D.norm_complement_le
    calc
      _ ≤ ‖D.kernelBasis.proj n‖ * ‖D.complement f‖ := hp
      _ ≤ stageRegionBasisBound C * ((1 + C) * ‖f‖) :=
        mul_le_mul (D.kernelBasis_bound n)
          ((D.complement.le_opNorm f).trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _)))
          (norm_nonneg _) ((norm_nonneg (D.kernelBasis.proj n)).trans (D.kernelBasis_bound n))
      _ = _ := by ring
  exact (norm_add_le _ _).trans (add_le_add hs (D.shell_prefix_norm n))

private theorem basis_proj_apply_basis {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (b : SchauderBasis ℝ X) (n j : ℕ) :
    b.proj n (b j) = if j < n then b j else 0 := by
  classical
  rw [SchauderBasis.proj_apply]
  simp only [coord_apply_basis]
  by_cases h : j < n
  · rw [ite_eq_left h, Finset.sum_eq_single_of_mem j (mem_range.mpr h)]
    · simp
    · intro i _ hi
      simp [hi]
  · rw [ite_eq_right h, sum_eq_zero]
    intro i hi
    have hne : i ≠ j := fun he => h (he ▸ mem_range.mp hi)
    simp [hne]

theorem wholePrefix_apply_h (n j : ℕ) : D.wholePrefix n (h j) = if j < n then h j else 0 := by
  have hk : D.project (h j) = 0 := by
    rw [← D.kernelBasis_apply j]
    exact (D.kernelBasis j).property
  have he : D.complement (h j) = D.kernelBasis j := by
    apply Subtype.ext
    change h j - D.project (h j) = _
    rw [hk, sub_zero, D.kernelBasis_apply]
  unfold wholePrefix
  change (D.kernelBasis.proj n (D.complement (h j))).val + (∑ i ∈ range n, D.shell i) (h j) = _
  rw [he, basis_proj_apply_basis, _root_.sum_apply]
  simp only [D.shell_h, sum_const_zero, add_zero]
  split_ifs
  · exact D.kernelBasis_apply _
  · rfl

theorem wholePrefix_apply_Y (n j : ℕ) (y : RealLp p) (hy : y ∈ Y j) :
    D.wholePrefix n y = if j < n then y else 0 := by
  classical
  have hm : y ∈ LinearMap.range D.project.toLinearMap := by
    rw [D.project_range]
    exact Submodule.le_topologicalClosure _ (le_iSup Y j hy)
  obtain ⟨z, hz⟩ := hm
  have hp : D.project y = y := by
    change D.project z = y at hz
    rw [← hz, D.project_id]
  have he : D.complement y = 0 := by
    apply Subtype.ext
    change y - D.project y = 0
    rw [hp, sub_self]
  unfold wholePrefix
  change (D.kernelBasis.proj n (D.complement y)).val + (∑ i ∈ range n, D.shell i) y = _
  rw [he, map_zero, _root_.sum_apply]
  change 0 + (∑ i ∈ range n, D.shell i y) = _
  rw [zero_add]
  simp_rw [D.shell_Y _ j y hy]
  by_cases h : j < n
  · rw [ite_eq_left h, sum_eq_single_of_mem j (mem_range.mpr h)]
    · simp
    · intro i _ hi
      simp [hi]
  · rw [ite_eq_right h, sum_eq_zero]
    intro i hi
    have hne : i ≠ j := fun he => h (he ▸ mem_range.mp hi)
    simp [hne]

theorem wholePrefix_apply_block {N : ℕ → ℕ}
    (Φ : ∀ j, (Fin (N j) → ℝ) →ₗ[ℝ] RealLp p)
    (hspan : ∀ j, LinearMap.range (Φ j) ≤ ℝ ∙ h j ⊔ Y j)
    (n j : ℕ) (b : Fin (N j) → ℝ) :
    D.wholePrefix n (Φ j b) = if j < n then Φ j b else 0 := by
  have hm := hspan j (LinearMap.mem_range_self (Φ j) b)
  obtain ⟨a,ha,y,hy,he⟩ := Submodule.mem_sup.mp hm
  obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp ha
  rw [← he, map_add, map_smul, D.wholePrefix_apply_h, D.wholePrefix_apply_Y n j y hy]
  by_cases hh : j < n <;> simp [hh]

end StageReferenceCoordinates

end ShowcaseProofs.D
