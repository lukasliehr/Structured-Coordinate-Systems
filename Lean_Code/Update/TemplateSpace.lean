module

public import Lean_Code.Update.PowerNorm
public import Lean_Code.ShowcaseProofs.D.TranslateSpan

@[expose] public section

/-! The selection theorem needs only a uniformly continuous realization on
compact exponent intervals, dense editable centers and residual eligibility. -/
noncomputable section
open MeasureTheory Filter Set ShowcaseProofs.D
open scoped ENNReal Topology
namespace SCSUpdate.Density

def Cyclic (v : Raw) : Prop :=
  ∀ (r : ℝ≥0∞) [Fact (1 ≤ r)], 1 < r.toReal →
    ∀ x : L ℝ r, x =ᵐ[volume] v → translateSpan x = ⊤

def Eligible (v : Raw) (D : Set ℝ) (even : Bool) : Prop :=
  (∃ F : ℂ → ℂ, EntireOnReal F v ∧ (even = true → Function.Even F)) ∧
  Tendsto v (cocompact ℝ) (𝓝 0) ∧ (even = false → Integrability (fun t => (v t : ℂ)) ⊆ D)

structure TemplateSpace (s : ℝ) (D : Set ℝ) (even : Bool)
    (X : Type) [TopologicalSpace X] (ι : X → Raw) : Prop where
  mem : ∀ x r, r ∈ D → MemLp (ι x) (.ofReal r) volume
  uniform : ∀ (J : Set ℝ), IsCompact J → J ⊆ D → ∀ x ε, 0 < ε →
    ∀ᶠ y in 𝓝 x, ∀ r ∈ J, power r (ι y - ι x) < ε
  dense : ∀ (U : Set X), IsOpen U → U.Nonempty → ∃ x ∈ U, Center (ι x) ∧ Cyclic (ι x) ∧
    (even = true → Function.Even (ι x)) ∧
    (even = false → ∀ t : ℝ, 1 < t → t < s → ∀ J : Set ℝ, IsCompact J → J ⊆ D →
      Accepts t J false (ι x) (ι '' U)) ∧
    (even = true → Accepts 2 {2} true (ι x) (ι '' U))
  residual_good : {x | Eligible (ι x) D even} ∈ residual X

def HasTemplates (s : ℝ) (D : Set ℝ) (even : Bool) : Prop :=
  ∃ (X : Type) (_ : TopologicalSpace X) (_ : BaireSpace X) (_ : Nonempty X) (ι : X → Raw),
    TemplateSpace s D even X ι

def EntireSpaces : Prop :=
  (∀ s : ℝ, 1 < s → HasTemplates s (Ici s) false ∧ HasTemplates s (Ioi s) false) ∧
    HasTemplates 2 (Ici 2) true

end SCSUpdate.Density
