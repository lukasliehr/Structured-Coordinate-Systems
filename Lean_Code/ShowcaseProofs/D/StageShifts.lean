module

public import Lean_Code.ShowcaseProofs.D.StageData
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.LinearAlgebra.Countable

@[expose] public section

/-! Choosing the perturbed stage shifts (Showcase-D, d:shifts). -/

noncomputable section

open MeasureTheory
open scoped ENNReal Topology

namespace ShowcaseProofs.D

/-- Choose each shift outside the rational linear span of the preceding shifts. -/
theorem exists_independent_shifts (n : ℕ) (l u : Fin n → ℝ) (h : ∀ i, l i < u i) :
    ∃ s : Fin n → ℝ, LinearIndependent ℚ s ∧ ∀ i, s i ∈ Set.Ioo (l i) (u i) := by
  induction n with
  | zero =>
    exact ⟨Fin.elim0, linearIndependent_empty_type, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨s, hs, hsur⟩ := ih (l ∘ Fin.succ) (u ∘ Fin.succ) fun i => h i.succ
    have hcount : (↑(Submodule.span ℚ (Set.range s)) : Set ℝ).Countable :=
      Set.countable_coe_iff.mp (inferInstanceAs (Countable (Submodule.span ℚ (Set.range s))))
    have hnot : ¬ Set.Ioo (l 0) (u 0) ⊆ Submodule.span ℚ (Set.range s) := by
      intro hsub
      exact (not_le_of_gt (h 0)) (Cardinal.Real.Ioo_countable_iff.mp (hcount.mono hsub))
    obtain ⟨x, hx, hx'⟩ := Set.not_subset.mp hnot
    refine ⟨Fin.cons x s, linearIndependent_finCons.mpr ⟨hs, hx'⟩, ?_⟩
    intro i
    exact Fin.cases hx (fun j => hsur j) i

/-- A common perturbation radius controls every coefficient vector. -/
theorem perturbStageShifts {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {n : ℕ} (v : RealLp p) (nominal : Fin n → ℝ) (Z : (Fin n → ℝ) → ℝ)
    {K ε cutoff : ℝ} (hK : 0 < K) (hε : 0 < ε)
    (hlarge : ∀ i, cutoff + 1 < |nominal i|)
    (hcoeff : ∀ b, ∑ i, |b i| ≤ K * Z b) :
    ∃ s : Fin n → ℝ, LinearIndependent ℚ s ∧ (∀ i, cutoff < |s i|) ∧
      ∀ b, ‖∑ i, b i • (translate (s i) v - translate (nominal i) v)‖ ≤ ε * Z b := by
  have hct : ContinuousAt (fun a : ℝ => translate a v) 0 := (continuous_translate hp v).continuousAt
  have hc := Metric.continuousAt_iff.mp hct (ε / K) (div_pos hε hK)
  obtain ⟨δ, hδ, hδ'⟩ := hc
  let r := min δ 1
  have hr : 0 < r := lt_min hδ zero_lt_one
  have hrδ : r ≤ δ := min_le_left _ _
  have hr1 : r ≤ 1 := min_le_right _ _
  obtain ⟨s, hs, hclose⟩ := exists_independent_shifts n
    (fun i => nominal i - r) (fun i => nominal i + r) (fun i => by linarith)
  have hd (i : Fin n) : |s i - nominal i| < r := by
    rw [abs_lt]
    exact ⟨by linarith [(hclose i).1], by linarith [(hclose i).2]⟩
  refine ⟨s, hs, fun i => ?_, fun b => ?_⟩
  · have hi := abs_add_le (nominal i - s i) (s i)
    rw [sub_add_cancel, abs_sub_comm (nominal i)] at hi
    linarith [hlarge i, hd i]
  · have htranslate (i : Fin n) : ‖translate (s i) v - translate (nominal i) v‖ ≤ ε / K := by
      have he : nominal i + (s i - nominal i) = s i := by ring
      have haux : ‖translate (s i - nominal i) v - v‖ < ε / K := by
        have hsmall : dist (s i - nominal i) 0 < δ := by
          rw [Real.dist_eq, sub_zero]
          exact (hd i).trans_le hrδ
        simpa [dist_eq_norm, translate_zero] using hδ' hsmall
      -- Translate the difference back by the nominal shift.
      calc
        _ = ‖translate (nominal i) (translate (s i - nominal i) v - v)‖ := by
          rw [translate_sub, translate_add, he]
        _ ≤ ε / K := by rw [norm_translate]; exact haux.le
    calc
      _ ≤ ∑ i, ‖b i • (translate (s i) v - translate (nominal i) v)‖ := norm_sum_le _ _
      _ ≤ ∑ i, |b i| * (ε / K) := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (htranslate i) (abs_nonneg _)
      _ ≤ ε * Z b := by
        rw [← Finset.sum_mul]
        calc
          _ ≤ (K * Z b) * (ε / K) := mul_le_mul_of_nonneg_right (hcoeff b) (by positivity)
          _ = _ := by field_simp

end ShowcaseProofs.D
