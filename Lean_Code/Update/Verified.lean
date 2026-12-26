module

public import Lean_Code.Update.Integer
public import Lean_Code.Update.ArchiveBridge
public import Lean_Code.Main.Translates

@[expose] public section

/-! Fully proved solutions. Both signatures are the exact propositions extracted from the challenge. -/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace SCSUpdate.Solutions

theorem prescribed_shifts : Goal.prescribed_shifts := by
  intro p inst hp hf
  by_cases h : 2 < p
  · have exists_both (S : Set ℝ) (hS : ¬ Bornology.IsBounded S) :
        ∃ (g : ℝ → ℝ) (a : ℕ → ℝ), MemLp g p ∧ (∀ n, a n ∈ S) ∧ Both p g a := by
      obtain ⟨g, a, hg, -, -, -, -, ha, hc, hr⟩ :=
        StructuredBases.translate_basis_nonneg_main p h hf.ne S hS
      exact ⟨g, a, hg, ha, hr, hc⟩
    constructor
    · refine ⟨fun _ => h, fun _ S hS => ?_⟩
      obtain ⟨g, a, hg, ha, ⟨b, hb⟩, -⟩ := exists_both S hS
      exact ⟨g, a, b, hg, ha, hb⟩
    · refine ⟨fun _ => h, fun _ S hS => ?_⟩
      obtain ⟨g, a, -, ha, -, ⟨b, hb⟩⟩ := exists_both S hS
      exact ⟨_, a, b, hb.memLp, ha, hb⟩
  · exact ⟨iff_of_false (Integer.failure ℝ (le_of_not_gt h)) h,
      iff_of_false (Integer.failure ℂ (le_of_not_gt h)) h⟩

theorem quasi_greedy_iff : Goal.quasi_greedy_iff := greedy_iff

end SCSUpdate.Solutions
