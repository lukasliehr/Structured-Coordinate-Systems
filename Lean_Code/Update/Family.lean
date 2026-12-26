module

public import Lean_Code.Update.UpdateTargets
public import Lean_Code.Basis.RealScalars
public import Lean_Code.SchauderTranslates.Lp.StepFunctions

@[expose] public section

/-! Proposed finite interfaces. The functional is pulled back to coefficients.
No ambient norm on a product of coefficient spaces is used in the estimates. -/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace SCSUpdate
variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

def translateClass (a : ℝ) (g : L ℝ p) : L ℝ p :=
  Lp.compMeasurePreserving (fun x : ℝ => x - a) (measurePreserving_sub_right volume a) g

def Target (R : ℕ) (h : L ℝ p) : Prop :=
  ‖h‖ = 1 ∧ ∀ᵐ x, (R : ℝ) < |x| → h x = 0

/-- All data for one nonempty ordered block at a fixed exponent. -/
structure Block (p : ℝ≥0∞) [Fact (1 ≤ p)] where
  n : ℕ
  hn : 0 < n
  a : Fin n → ℝ
  y : Fin n → L ℝ p
  lin : LinearIndependent ℝ y
  ell : (Fin n → ℝ) →ₗ[ℝ] ℝ

namespace Block
variable (F : Block p)
def synth (c : Fin F.n → ℝ) : L ℝ p := ∑ i, c i • F.y i
def Geometry (R : ℕ) (S : Set ℝ) : Prop :=
  (∀ i, F.a i ∈ S ∧ (R : ℝ) < |F.a i|) ∧
  (∀ i j, i ≠ j → (R : ℝ) < |F.a i - F.a j|) ∧
  ∃ R' : ℝ, (R : ℝ) < R' ∧ ∀ i, ∀ᵐ x, F.y i x ≠ 0 → (R : ℝ) < |x| ∧ |x| ≤ R'
def Cuts (C : ℝ) : Prop :=
  ∀ (k : ℕ) (c : Fin F.n → ℝ),
    ‖F.synth (fun i => if i.val < k then c i else 0)‖ ≤ C * ‖F.synth c‖
def FunctionalNorm (d : ℝ) : Prop :=
  (∀ c, |F.ell c| ≤ d * ‖F.synth c‖) ∧ ∃ c, ‖F.synth c‖ = 1 ∧ F.ell c = d
def Error (g h : L ℝ p) (e : ℝ) : Prop :=
  ∀ c, ‖(∑ i, c i • translateClass (F.a i) (‖g‖⁻¹ • g)) -
    (F.synth c + F.ell c • h)‖ ≤ e * ‖F.synth c‖
def Coordinates (C : ℝ) : Prop := ∀ c, ∑ i, |c i| ≤ C * ‖F.synth c‖

/-- Precompose a shell projection with restriction to get this whole-space form.
Restrict the domain to any enclosing shell to recover the manuscript form. -/
def Complemented (C : ℝ) : Prop :=
  ∃ P : L ℝ p →L[ℝ] L ℝ p, ‖P‖ ≤ C ∧ (∀ i, P (F.y i) = F.y i) ∧
    ∀ x, P x ∈ Submodule.span ℝ (Set.range F.y)

def PositiveForm : Prop :=
  ∃ D : ℝ, 0 < D ∧ (∀ i, ‖F.y i‖ = D ∧ ∀ᵐ x, 0 ≤ F.y i x) ∧
    (∀ i j, i ≠ j → ∀ᵐ x, F.y i x = 0 ∨ F.y j x = 0) ∧
    ∀ c, F.ell c = D * 2 * (F.n : ℝ) ^ (1 / p.toReal - 1) * ∑ i, c i

/-- Extra invariant for the actual positive tests. It permits the existing
first-vector construction on finitely many intervals plus a spare interval. -/
def PositiveStep : Prop :=
  F.PositiveForm ∧ ∀ i, SchauderTranslates.LpConstruction.IsCompactStep p
    (StructuredBases.complexifyLp p volume (F.y i))

def Family (g h : L ℝ p) (R : ℕ) (S : Set ℝ) (C e : ℝ) : Prop :=
  F.Geometry R S ∧ F.Cuts C ∧ F.Complemented C ∧ F.Error g h e ∧
    ∃ d ∈ Set.Icc (2 : ℝ) C, F.FunctionalNorm d

def HilbertFamily (F : Block 2) (g h : L ℝ 2) (R : ℕ) (c δ e : ℝ) : Prop :=
  F.Geometry R Set.univ ∧ (∃ K < 1 + δ, F.Cuts K) ∧ F.Error g h e ∧
    ∃ d ∈ Set.Ioo (c/2) (4*c), F.FunctionalNorm d
end Block

/-- Sufficient version of 4.2. Positive tests carry the extra step invariant.
The uniform constant precedes all target and accuracy choices. -/
def Supply (g : L ℝ p) (S : Set ℝ) (C : ℝ) (pos : Bool) : Prop :=
  ∀ R : ℕ, 0 < R → ∀ h, Target (p := p) R h → (pos = true → ∀ᵐ x, 0 ≤ h x) →
    ∀ e : ℝ, 0 < e → ∃ F : Block p, F.Family g h R S C e ∧ (pos = true → F.PositiveStep)

def Assembly (p : ℝ≥0∞) [Fact (1 ≤ p)] : Prop :=
  1 < p → p < ∞ → ∀ (g : L ℝ p), g ≠ 0 → ∀ S C pos, 2 ≤ C → Supply g S C pos →
    ∃ a : ℕ → ℝ, (∀ n, a n ∈ S) ∧ Gaps a ∧ Both p g a

/-- 5.1. One raw generator and target work for all exponents of J.
Supply compactness of J and the strict norm window separately. -/
def UniformTest (J : Set ℝ≥0∞) (g h : ℝ → ℝ)
    (R m : ℕ) (S : Set ℝ) (C : ℝ) (pos : Bool) : Prop :=
  J.Nonempty ∧ J ⊆ Set.Ioo 1 ∞ ∧ 0 < m ∧ 0 < R ∧ 2 ≤ C ∧
  ∃ e B : ℝ, 0 < e ∧ e < 1 / (m : ℝ) ∧ 0 < B ∧
    ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], p ∈ J →
      ∃ v h₀ : L ℝ p, v =ᵐ[volume] g ∧ v ≠ 0 ∧ h₀ =ᵐ[volume] h ∧
      let u := ‖h₀‖⁻¹ • h₀
      Target R u ∧ (pos = true → ∀ᵐ x, 0 ≤ u x) ∧
      ∃ F : Block p, F.Family v u R S C e ∧ F.Coordinates B ∧
        (pos = true → F.PositiveStep)

def HilbertSupply (g : L ℝ 2) : Prop :=
  ∀ j m R : ℕ, 11 ≤ j → 0 < m → 0 < R → ∀ h, Target (p := 2) R h →
    ∀ e : ℝ, 0 < e → ∃ F : Block 2, F.HilbertFamily g h R
      (1 / (j * Real.sqrt m)) (1 / ((j : ℝ) * m)) e

def HilbertAssembly : Prop :=
  ∀ g : L ℝ 2, g ≠ 0 → HilbertSupply g → Sharp g

end SCSUpdate
