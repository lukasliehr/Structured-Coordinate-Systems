module

public import Lean_Code.ShowcaseProofs.C.RunAssembly
public import Lean_Code.ShowcaseProofs.C.RunGlobal

@[expose] public section

/-! The signed run yields the real and complex quasi-greedy translate bases of Theorem C. -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace ShowcaseProofs

theorem quasiGreedy_translate_basis {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 2 < p) (hp' : p < ∞) :
    ∃ (g : ℝ → ℝ) (lam : ℕ → ℝ), MemLp g p ∧
      (∃ b : SchauderBasis ℝ (LebesgueLp ℝ p), IsTranslateBasis b g lam ∧ IsQuasiGreedy b) ∧
      (∃ b : SchauderBasis ℂ (LebesgueLp ℂ p),
        IsTranslateBasis b (fun x => (g x : ℂ)) lam ∧ IsQuasiGreedy b) := by
  have hpf : p ≠ ∞ := ne_of_lt hp'
  have hp0 : p ≠ 0 := ne_of_gt ((show (0 : ℝ≥0∞) < 2 by norm_num).trans hp)
  have hr := StructuredBases.PositiveTranslates.two_lt_toReal hp hpf
  obtain ⟨R⟩ := exists_signedRun hp hpf (κ := 1 / 512) (by norm_num) (by norm_num)
  obtain ⟨S⟩ := R.exists_signedReference hp0 hpf hr.le
    (R.norm_unscaled_prefix_le hp0 hpf hr.le) (R.unscaledCoord_power_le hp0 hpf hr.le)
  exact S.exists_translate_basis (by linarith)

end ShowcaseProofs
