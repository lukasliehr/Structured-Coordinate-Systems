module

public import Lean_Code.Basis.UniqueExpansion
public import Lean_Code.Main.NonnegBasis
public import Lean_Code.Main.Translates
public import Lean_Code.Update.ArchiveBridge

@[expose] public section

/-! Nonattainment, prescribed shifts above two and stability of growing gaps. -/
noncomputable section
open MeasureTheory
open scoped ENNReal ComplexOrder
namespace SCSUpdate
variable {𝕜 : Type} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The nonattainment half of 1.1 in the new vocabulary. -/
theorem positive_ne_one (hp : p < ∞) (b : B 𝕜 p) (h : Positive b) : K b ≠ 1 := by
  intro he
  apply (StructuredBases.nonneg_basis_main 𝕜 p hp.ne).2 b h
  exact Subtype.ext he

/-- The nonattainment half of 1.2, including p = 1. -/
theorem positiveCoords_ne_one (hp : p < ∞) (b : B 𝕜 p) (h : PositiveCoords b) :
    K b ≠ 1 := by
  obtain ⟨q, hpq, γ, hγ, hpos⟩ := h
  have h1 : 1 < ‖b.proj 1‖ :=
    PositiveBiorthogonal.first_projection_not_contractive_of_positive_biorthogonal
      𝕜 p q hp hpq (StructuredBases.toPositiveBiorthogonal b) ⟨γ, hγ, hpos⟩
  exact (h1.trans_le (b.norm_proj_le_nnnormProjBound 1)).ne'

/-- The prescribed-set existence half of 1.4 with common witnesses. -/
theorem prescribed_of_two_lt (hp : 2 < p) (hf : p < ∞) (S : Set ℝ)
    (hS : ¬ Bornology.IsBounded S) :
    ∃ (g : ℝ → ℝ) (a : ℕ → ℝ), MemLp g p ∧ (∀ n, a n ∈ S) ∧ Both p g a := by
  obtain ⟨g, a, hg, -, -, -, -, ha, hc, hr⟩ :=
    StructuredBases.translate_basis_nonneg_main p hp hf.ne S hS
  exact ⟨g, a, hg, ha, hr, hc⟩

/-- A uniformly bounded edit of all shifts preserves the tail gap condition. -/
theorem Gaps.of_bounded_edit {a a' : ℕ → ℝ} (h : Gaps a) (D : ℝ)
    (hedit : ∀ i, |a' i - a i| ≤ D) : Gaps a' := by
  intro R
  obtain ⟨N, hN⟩ := h (R + D + D)
  refine ⟨N, fun i hi j hj hij => ?_⟩
  have h1 := hN i hi j hj hij
  rcases lt_abs.mp h1 with h1 | h1
  · exact lt_abs.mpr (.inl (by linarith [(abs_le.mp (hedit i)).1, (abs_le.mp (hedit j)).2]))
  · exact lt_abs.mpr (.inr (by linarith [(abs_le.mp (hedit i)).2, (abs_le.mp (hedit j)).1]))

end SCSUpdate
