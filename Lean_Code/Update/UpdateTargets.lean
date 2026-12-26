module

public import Mathlib

@[expose] public section

/-! Internal predicates and proof targets for the ten main statements. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology ComplexOrder
namespace SCSUpdate

abbrev L (𝕜 : Type) [RCLike 𝕜] (p : ℝ≥0∞) := Lp 𝕜 p (volume : Measure ℝ)
abbrev B (𝕜 : Type) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] := SchauderBasis 𝕜 (L 𝕜 p)
variable {𝕜 : Type} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

def AM (b : B 𝕜 p) : Prop := Tendsto (fun n => ‖b.proj n‖) atTop (𝓝 1)
def K (b : B 𝕜 p) : ℝ := b.nnnormProjBound
def Positive (b : B 𝕜 p) : Prop := ∀ n, ∀ᵐ x, 0 ≤ b n x

/-- The paper uses the bilinear pairing, also over ℂ. -/
def Represents {q : ℝ≥0∞} (b : B 𝕜 p) (γ : ℕ → L 𝕜 q) : Prop :=
  ∀ n (x : L 𝕜 p), b.coord n x = ∫ t : ℝ, x t * γ n t

/-- At p = 1 the equation allows exactly q = ∞. -/
def PositiveCoords (b : B 𝕜 p) : Prop :=
  ∃ (q : ℝ≥0∞) (_ : 1 / p + 1 / q = 1) (γ : ℕ → L 𝕜 q),
    Represents b γ ∧ ∀ n, ∀ᵐ x, 0 ≤ γ n x

def Shifts (b : B 𝕜 p) (g : ℝ → 𝕜) (a : ℕ → ℝ) : Prop :=
  ∀ n, b n =ᵐ[volume] fun x => g (x - a n)
def Gaps (a : ℕ → ℝ) : Prop :=
  ∀ R : ℝ, ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N, i ≠ j → R < |a i - a j|

def RationalShifts (a : ℕ → ℝ) : Prop := ∀ n, ∃ r : ℚ, a n = r

/-- F is the entire witness, g its strictly positive real restriction. -/
def EntireOnReal (F : ℂ → ℂ) (g : ℝ → ℝ) : Prop :=
  Differentiable ℂ F ∧ ∀ x : ℝ, F x = (g x : ℂ) ∧ 0 < g x

def Both (p : ℝ≥0∞) [Fact (1 ≤ p)] (g : ℝ → ℝ) (a : ℕ → ℝ) : Prop :=
  (∃ b : B ℝ p, Shifts b g a) ∧ (∃ b : B ℂ p, Shifts b (fun x => (g x : ℂ)) a)

/-- The set S constrains the parameters. The generator is unrestricted in sign. -/
def EveryUnbounded (𝕜 : Type) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] : Prop :=
  ∀ S : Set ℝ, ¬ Bornology.IsBounded S →
    ∃ (g : ℝ → 𝕜) (a : ℕ → ℝ) (b : B 𝕜 p), MemLp g p ∧ (∀ n, a n ∈ S) ∧ Shifts b g a

/-- Real exponents keep the infinite endpoint out of both spectra. -/
def Integrability (g : ℝ → ℂ) : Set ℝ := {r | 1 < r ∧ MemLp g (.ofReal r)}
def Generates (g : ℝ → ℂ) (r : ℝ) (a : ℕ → ℝ) : Prop :=
  ∃ (_ : Fact (1 ≤ ENNReal.ofReal r)), ∃ b : B ℂ (ENNReal.ofReal r), Shifts b g a
def Spectrum (g : ℝ → ℂ) : Set ℝ := {r | 1 < r ∧ ∃ a, Generates g r a}
def ExactRay (D : Set ℝ) : Prop :=
  ∃ (F : ℂ → ℂ) (g : ℝ → ℝ), EntireOnReal F g ∧ Tendsto g (cocompact ℝ) (𝓝 0) ∧
    let h := fun x => (g x : ℂ)
    Spectrum h = D ∧ Integrability h = D ∧
    ∀ r ∈ D, ∃ a, RationalShifts a ∧ Gaps a ∧ Generates h r a

/-- All ties and the empty greedy set are allowed. -/
def QG (b : B 𝕜 p) : Prop :=
  ∃ Q : ℝ, 1 ≤ Q ∧ ∀ (x : L 𝕜 p) (A : Finset ℕ),
    (∀ i ∈ A, ∀ j ∉ A, ‖b.coord j x‖ ≤ ‖b.coord i x‖) →
    ‖GeneralSchauderBasis.proj b A x‖ ≤ Q * ‖x‖
def HasQG (𝕜 : Type) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] : Prop :=
  ∃ (g : ℝ → 𝕜) (a : ℕ → ℝ) (b : B 𝕜 p), MemLp g p ∧ Shifts b g a ∧ QG b
def HasAM (𝕜 : Type) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] : Prop :=
  ∃ (g : ℝ → 𝕜) (a : ℕ → ℝ) (b : B 𝕜 p), MemLp g p ∧ Shifts b g a ∧ AM b

/-- Nonnegative power sums in the extended half-line. -/
def PowerSum (r : ℝ) (u : ℕ → ℝ) : ℝ≥0∞ := ∑' n, ENNReal.ofReal ((u n) ^ r)

/-- A Schauder basis of the closed span, in the specified scalar field. -/
def Basic (𝕜 : Type) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (g : ℝ → ℝ) (a : ℕ → ℝ) : Prop :=
  ∃ v : ℕ → L 𝕜 p, (∀ n, v n =ᵐ[volume] fun x => (g (x - a n) : 𝕜)) ∧
    ∃ b : SchauderBasis 𝕜 ↥(Submodule.span 𝕜 (Set.range v)).topologicalClosure,
      ∀ n, (b n : L 𝕜 p) = v n

abbrev Cone (p : ℝ≥0∞) [Fact (1 ≤ p)] := {g : L ℝ p // ∀ᵐ x, 0 ≤ g x}

/-- 1.10(i,ii). X has the ambient or the relative topology, ι is its inclusion.
The enumeration runs over all of Λ in some order. -/
def GenericAt (𝕜 : Type) [RCLike 𝕜] {X : Type} [TopologicalSpace X] (ι : X → L ℝ p) : Prop :=
  ({x | ∃ a, Gaps a ∧ ∃ b : B 𝕜 p, Shifts b (fun t => (ι x t : 𝕜)) a} ∈ residual X) ∧
  ∀ Λ : Set ℝ, Λ.Countable → Λ.Infinite →
    IsMeagre {x | ∃ a : ℕ → ℝ, Function.Injective a ∧ Set.range a = Λ ∧ Basic 𝕜 p (ι x) a}

/-- 1.10(iii). The tolerance is chosen after choosing the generator. -/
def GenericSharp (𝕜 : Type) [RCLike 𝕜] {X : Type} [TopologicalSpace X] (ι : X → L ℝ 2) : Prop :=
  {x | ∀ ε : ℝ, 0 < ε → ∃ a, RationalShifts a ∧ Gaps a ∧
    ∃ b : B 𝕜 2, Shifts b (fun t => (ι x t : 𝕜)) a ∧ AM b ∧ K b < 1 + ε} ∈ residual X

/-- 1.6. -/
def Greedy (p : ℝ≥0∞) [Fact (1 ≤ p)] : Prop :=
  1 < p → p < ∞ → p ≠ 2 → ((HasQG ℝ p ↔ 2 < p) ∧ (HasQG ℂ p ↔ 2 < p))

def Sharp (g : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ a, RationalShifts a ∧ Gaps a ∧
    (∃ b : B ℝ 2, Shifts b g a ∧ AM b ∧ K b < 1 + ε) ∧
    (∃ b : B ℂ 2, Shifts b (fun x => (g x : ℂ)) a ∧ AM b ∧ K b < 1 + ε)

namespace Goal

/-- 1.1 · thm:positive. -/
def nonneg_basis : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)],
    p < ∞ → ∀ ε : ℝ, 0 < ε →
    (∃ b : B 𝕜 p, Positive b ∧ AM b ∧ K b < 1 + ε) ∧
    (∀ b : B 𝕜 p, Positive b → K b ≠ 1)

/-- 1.2 · cor:functionals. -/
def positive_biorthogonal_basis : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)],
    p < ∞ → ∀ ε : ℝ, 0 < ε →
    (∃ b : B 𝕜 p, PositiveCoords b ∧ AM b ∧ K b < 1 + ε) ∧
    (∀ b : B 𝕜 p, PositiveCoords b → K b ≠ 1)

/-- 1.3 · thm:translates. -/
def translate_basis : Prop := ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], 1 < p → p < ∞ →
    ∃ (F : ℂ → ℂ) (g : ℝ → ℝ) (a : ℕ → ℝ),
      EntireOnReal F g ∧ MemLp g p ∧ Gaps a ∧ Both p g a

/-- 1.4 · thm:prescribed. -/
def prescribed_shifts : Prop := ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], 1 < p → p < ∞ →
    (EveryUnbounded ℝ p ↔ 2 < p) ∧ (EveryUnbounded ℂ p ↔ 2 < p)

/-- 1.5 · thm:common. -/
def common_generator : Prop :=
    (∀ P : Set ℝ, P.Nonempty → P ⊆ Set.Ioi 1 →
      ((∃ g : ℝ → ℂ, AEMeasurable g volume ∧ P ⊆ Spectrum g) ↔ 1 < sInf P)) ∧
    ∀ s : ℝ, 1 < s → ExactRay (Set.Ici s) ∧ ExactRay (Set.Ioi s)

/-- 1.6 · thm:greedy. -/
def quasi_greedy_iff : Prop := ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], 1 < p → p < ∞ → p ≠ 2 →
    (HasQG ℝ p ↔ 2 < p) ∧ (HasQG ℂ p ↔ 2 < p)

/-- 1.7 · thm:monotone. -/
def asymptotically_monotone_iff : Prop :=
    (∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], 1 < p → p < ∞ →
      (HasAM ℝ p ↔ p = 2) ∧ (HasAM ℂ p ↔ p = 2)) ∧
    ∃ (F : ℂ → ℂ) (g : ℝ → ℝ), Function.Even F ∧ EntireOnReal F g ∧
      ∀ ε : ℝ, 0 < ε → ∃ a, RationalShifts a ∧ Gaps a ∧
        (∃ b : B ℝ 2, Shifts b g a ∧ AM b ∧ K b < 1 + ε) ∧
        (∃ b : B ℂ 2, Shifts b (fun x => (g x : ℂ)) a ∧ AM b ∧ K b < 1 + ε)

/-- 1.8 · thm:rate. -/
def projection_rate : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (g : ℝ → 𝕜) (a : ℕ → ℝ) (b : B 𝕜 2),
    Shifts b g a →
    (limsup (fun n : ℕ => ENNReal.ofReal
      ((Real.log ((n : ℝ) + 2))^2 * (‖b.proj (n+1)‖ - 1))) atTop = ∞) ∧
    ∀ t : ℝ, 0 < t → PowerSum t (fun n => ‖b.proj (n+1)‖ - 1) = ∞

/-- 1.9 · thm:dual. -/
def translate_coefficients : Prop :=
    ∀ (𝕜 : Type) [RCLike 𝕜] (p q : ℝ≥0∞) [Fact (1 ≤ p)],
    1 < p → p < ∞ → 1 / p + 1 / q = 1 →
    ∀ (g : ℝ → 𝕜) (a : ℕ → ℝ) (b : B 𝕜 p) (γ : ℕ → L 𝕜 q),
    Shifts b g a → Represents b γ →
    (∀ᵐ x, PowerSum p.toReal (fun n => ‖g (x - a n)‖) < ∞ ∧
      PowerSum q.toReal (fun n => ‖γ n x‖) = ∞) ∧
    ((∀ᵐ x, 0 ≤ g x) → ∀ᵐ x,
      PowerSum q.toReal (fun n => max (RCLike.re (γ n x)) 0) = ∞ ∧
      PowerSum q.toReal (fun n => max (-RCLike.re (γ n x)) 0) = ∞) ∧
    ¬ ∃ (f : L 𝕜 q) (μ : ℕ → ℝ), ∀ n, γ n =ᵐ[volume] fun x => f (x - μ n)

/-- 1.10 · cor:generic. -/
def generic_generators : Prop :=
    (∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], 1 < p → p < ∞ →
      (GenericAt (p := p) ℝ id ∧ GenericAt (p := p) ℝ (fun x : Cone p => x.val)) ∧
      (GenericAt (p := p) ℂ id ∧ GenericAt (p := p) ℂ (fun x : Cone p => x.val))) ∧
    (GenericSharp ℝ id ∧ GenericSharp ℝ (fun x : Cone 2 => x.val)) ∧
    (GenericSharp ℂ id ∧ GenericSharp ℂ (fun x : Cone 2 => x.val))

end Goal
end SCSUpdate
