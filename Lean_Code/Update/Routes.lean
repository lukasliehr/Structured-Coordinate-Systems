module

public import Lean_Code.Update.Verified
public import Lean_Code.Update.PositiveResults
public import Lean_Code.Update.NegativeResults
public import Lean_Code.Update.Category
public import Lean_Code.Update.Entire
public import Lean_Code.Update.Lattice
public import Lean_Code.Update.Physical
public import Lean_Code.Update.SharpModel

@[expose] public section

/-! Assembly of the ten results. Both finite-family density theorems
are proved in this library. The challenge is compiled separately. -/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace SCSUpdate

theorem common_only_if {P : Set ℝ} (hP : P.Nonempty)
    {g : ℝ → ℂ} (h : P ⊆ Spectrum g) : 1 < sInf P := by
  obtain ⟨r, hr⟩ := hP
  obtain ⟨t, ht, low⟩ := exponentGap g r (h hr)
  exact ht.trans_le (le_csInf ⟨r,hr⟩ (fun u hu => low u (spectrum_subset g (h hu))))

theorem monotone_only_if (𝕜 : Type) [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hf : p < ∞) : HasAM 𝕜 p → p = 2 := (rankInputs 𝕜).only_two hp hf

end SCSUpdate

namespace SCSUpdate.Routes
open Density

theorem lattice : LatticeDensity :=
  Lattice.latticeDensity_of_discrete (fun _ _ _ _ C => Channels.realize C)
    Lattice.discreteDensity

theorem sharp : SharpDensity := SharpModel.sharpDensity

theorem positive : Goal.nonneg_basis := Solutions.nonneg_basis

theorem functionals : Goal.positive_biorthogonal_basis := Solutions.positive_biorthogonal_basis

theorem translates : Goal.translate_basis :=
  Density.translates lattice entireSpaces

theorem prescribed : Goal.prescribed_shifts := Solutions.prescribed_shifts

theorem common : Goal.common_generator :=
  Density.common lattice entireSpaces

theorem greedy : Goal.quasi_greedy_iff := Solutions.quasi_greedy_iff

theorem monotone : Goal.asymptotically_monotone_iff :=
  Density.monotone entireSpaces sharp

theorem rate : Goal.projection_rate := Solutions.projection_rate

theorem dual : Goal.translate_coefficients := Solutions.translate_coefficients

theorem generic : Goal.generic_generators := Density.generic lattice sharp

end SCSUpdate.Routes
