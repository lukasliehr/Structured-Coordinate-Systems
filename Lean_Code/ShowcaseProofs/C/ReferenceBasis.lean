module

public import Lean_Code.ShowcaseProofs.C.GreedyBlocks
public import Lean_Code.ShowcaseProofs.C.Schedule
public import Lean_Code.ShowcaseProofs.C.Existence

@[expose] public section

/-! Chronological packet indexing and the interface for the signed reference basis. -/

noncomputable section

open Finset MeasureTheory
open scoped ENNReal

namespace ShowcaseProofs

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Both estimates and the birth identities of the manuscript refer to this same basis. -/
structure SignedReference (p : ℝ≥0∞) [Fact (1 ≤ p)] where
  basis : SchauderBasis ℂ (LebesgueLp ℂ p)
  blocks : GreedyBlockData basis p.toReal (Real.conjExponent p.toReal)
  generator : ℕ → LebesgueLp ℝ p
  shifts : ℕ → ℝ
  edit : ℕ → ℝ
  prefix_bound : ∀ n, ‖basis.proj n‖ ≤ 16
  lower_norm : ∀ i, 1 / 2 ≤ ‖basis i‖
  coeff_lower : ∀ (s : Finset ℕ) (a : ℕ → ℂ),
    (∑ i ∈ s, ‖a i‖ ^ p.toReal) ^ (1 / p.toReal) ≤ 24 * ‖∑ i ∈ s, a i • basis i‖
  norm_privateScale : ∀ t, ‖blocks.privateScale t‖ ≤ 4
  norm_residualScale : ∀ t, ‖blocks.residualScale t‖ ≤
    4 * (1 / (blocks.size t : ℝ)) ^ (1 / Real.conjExponent p.toReal)
  initial_birth : blocks.block 0 = 0
  birth_translate : ∀ n, basis n =
    StructuredBases.complexifyLp p volume (translate (shifts n) (generator (blocks.block n)))
  edit_le : ∀ t, ‖generator (t + 1) - generator t‖ ≤ edit t
  edit_budget : ∀ t, (blocks.ending t : ℝ) * edit t ≤ (1 / 512) * (1 / 2 : ℝ) ^ (t + 1)

/-- The block and perturbation arguments assemble C from the signed reference basis and run. -/
theorem SignedReference.exists_translate_basis (S : SignedReference p) (hp : 1 < p.toReal) :
    ∃ (g : ℝ → ℝ) (lam : ℕ → ℝ), MemLp g p ∧
      (∃ r : SchauderBasis ℝ (LebesgueLp ℝ p), IsTranslateBasis r g lam ∧ IsQuasiGreedy r) ∧
      (∃ c : SchauderBasis ℂ (LebesgueLp ℂ p),
        IsTranslateBasis c (fun x => (g x : ℂ)) lam ∧ IsQuasiGreedy c) := by
  have hr : 0 < p.toReal := zero_lt_one.trans hp
  have hq := Real.HolderConjugate.conjExponent hp
  have hG := S.blocks.isQuasiGreedy hq (by norm_num : (0 : ℝ) ≤ 24)
    (by norm_num : (0 : ℝ) ≤ 4) (by norm_num : (0 : ℝ) ≤ 4) S.prefix_bound
    S.norm_privateScale S.norm_residualScale (coeff_finset_bound S.basis hr S.coeff_lower)
  exact quasiGreedy_translate_basis_of_summable_edits S.generator S.edit S.edit_le
    S.blocks.block (fun t => range (S.blocks.ending t)) S.initial_birth
    (fun t i => mem_range.trans (S.blocks.early_iff t i))
    S.shifts S.basis hG S.birth_translate S.prefix_bound S.lower_norm
    (fun t => by simpa using S.edit_budget t) (by norm_num)


end ShowcaseProofs
