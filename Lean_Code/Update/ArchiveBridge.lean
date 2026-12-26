module

public import Lean_Code.Update.UpdateTargets
public import Lean_Code.ShowcaseProofs.A.Obstruction
public import Lean_Code.ShowcaseProofs.C.Main

@[expose] public section

/-! Transfer the two quasi-greedy results to the common statement vocabulary. -/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace SCSUpdate
variable {𝕜 : Type} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

theorem noQG_of_lt_two (hp : p < 2) : ¬ HasQG 𝕜 p := by
  rintro ⟨g, a, b, hg, ha, hQ⟩
  apply ShowcaseProofs.no_quasiGreedy_translate_basis hp (hg.toLp g) a b _ hQ
  intro n
  exact (ha n).trans ((measurePreserving_sub_right volume (a n)).quasiMeasurePreserving.ae_eq_comp
    hg.coeFn_toLp.symm)

theorem greedy_iff (p : ℝ≥0∞) [Fact (1 ≤ p)] : Greedy p := by
  intro _ hfin hne
  rcases lt_or_gt_of_ne hne with hp | hp
  · exact ⟨iff_of_false (noQG_of_lt_two hp) hp.not_gt,
      iff_of_false (noQG_of_lt_two hp) hp.not_gt⟩
  · obtain ⟨g, a, hg, ⟨b, hb, hQ⟩, ⟨b', hb', hQ'⟩⟩ :=
      ShowcaseProofs.quasiGreedy_translate_basis hp hfin
    have hc : MemLp (fun x => (g x : ℂ)) p volume := by
      apply hg.congr_norm (Complex.continuous_ofReal.comp_aestronglyMeasurable hg.aestronglyMeasurable)
      exact Filter.Eventually.of_forall fun x => (Complex.norm_real _).symm
    exact ⟨iff_of_true ⟨g, a, b, hg, hb, hQ⟩ hp,
      iff_of_true ⟨_, a, b', hc, hb', hQ'⟩ hp⟩
end SCSUpdate
