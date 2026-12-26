module

public import Lean_Code.ShowcaseProofs.Basic

@[expose] public section

/-! The translate span and its Bochner integrals (Showcase-D, lem:wiener). -/

noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace ShowcaseProofs.D

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The closed linear span of all shifts of one Lebesgue class. -/
def translateSpan (v : LebesgueLp 𝕜 p) : Submodule 𝕜 (LebesgueLp 𝕜 p) :=
  (Submodule.span 𝕜 (Set.range (fun a => translate a v))).topologicalClosure

theorem translate_mem_translateSpan (v : LebesgueLp 𝕜 p) (a : ℝ) :
    translate a v ∈ translateSpan v :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨a, rfl⟩)

/-- The norm estimate for the Bochner integral of scalar multiples of translates. -/
theorem norm_integral_smul_translate (v : LebesgueLp 𝕜 p) (H : ℝ → 𝕜) :
    ‖∫ a, H a • translate a v‖ ≤ (∫ a, ‖H a‖) * ‖v‖ := by
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp only [norm_smul, norm_translate, integral_mul_const]

/-- Integrate the continuous Lp-valued function inside the norm-closed translate span. -/
theorem integral_smul_translate_mem (hp : p ≠ ∞) (v : LebesgueLp 𝕜 p)
    (H : ℝ → 𝕜) (hH : Continuous H) (hI : Integrable H) :
    (∫ a, H a • translate a v) ∈ translateSpan v := by
  let E := translateSpan v
  have hE : IsClosed (↑E : Set (LebesgueLp 𝕜 p)) := Submodule.isClosed_topologicalClosure _
  letI : CompleteSpace E := hE.completeSpace_coe
  let f (a : ℝ) : E := ⟨H a • translate a v,
    E.smul_mem _ (translate_mem_translateSpan v a)⟩
  have hf : Continuous f := (hH.smul (continuous_translate hp v)).subtype_mk _
  have hn (a : ℝ) : ‖f a‖ = ‖H a‖ * ‖v‖ := by
    change ‖H a • translate a v‖ = _
    rw [norm_smul, norm_translate]
  have hint : Integrable f := by
    rw [← integrable_norm_iff hf.aestronglyMeasurable]
    simp_rw [hn]
    exact hI.norm.mul_const _
  have h := E.subtypeL.integral_comp_comm hint
  change (∫ a, H a • translate a v) = ((∫ a, f a : E) : LebesgueLp 𝕜 p) at h
  rw [h]
  exact (∫ a, f a).property

end ShowcaseProofs.D
