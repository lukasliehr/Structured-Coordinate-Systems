module

public import Lean_Code

@[expose] public section

/-!
# Structured coordinate systems in Lᵖ(ℝ)

Daniel Freeman, Lukas Liehr, Thomas Schlumprecht, Thomas Speckhofer and Mitchell A. Taylor

The numbering follows `Results/results.pdf`. Each definition appears before its first use.
The proofs use the results assembled in `Lean_Code.Update.Routes`.

## Reading the statements

* `𝕜` denotes the scalar field. The assumption `[RCLike 𝕜]` allows ℝ and ℂ.
* `p : ℝ≥0∞` means p belongs to [0, ∞]. The assumption `[Fact (1 ≤ p)]` supplies p ≥ 1.
  `MemLp g p` means g belongs to Lᵖ for Lebesgue measure on ℝ.
* `∀ᵐ x` means “for almost every x”. The equality `=ᵐ[volume]` is equality almost everywhere.
  For complex-valued functions, `0 ≤ z` means z is real and nonnegative.
* `∧` means “and”, `→` means “implies” and `↔` means “if and only if”.
  In `∃ g, ∀ ε, …` the same g must work for every ε.
* Lean numbers the basis vectors from zero. The projection `b.proj N` sums the first N terms.
  `Tendsto u atTop (𝓝 1)` means uₙ → 1 as n → ∞.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology ComplexOrder

namespace SchauderLp

/-- The space Lᵖ(ℝ) of 𝕜-valued functions modulo equality almost everywhere. -/
abbrev L (𝕜 : Type) [RCLike 𝕜] (p : ℝ≥0∞) := Lp 𝕜 p (volume : Measure ℝ)

/-- A Schauder basis b of Lᵖ(ℝ). Every x has a unique norm-convergent expansion
in the vectors `b n` with coefficients `b.coord n x`. -/
abbrev LpBasis (𝕜 : Type) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] :=
  SchauderBasis 𝕜 (L 𝕜 p)

variable {𝕜 : Type} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The basis constant K(b) is the supremum of the norms of the partial sum projections. -/
def K (b : LpBasis 𝕜 p) : ℝ := b.nnnormProjBound

/-- A basis is asymptotically monotone if the norms of its partial sum projections tend to one. -/
def AsymptoticallyMonotone (b : LpBasis 𝕜 p) : Prop :=
  Tendsto (fun n => ‖b.proj n‖) atTop (𝓝 1)

/-! ## Non-negative bases and positive biorthogonal functionals -/

/-- Every basis vector is non-negative almost everywhere. -/
def IsNonneg (b : LpBasis 𝕜 p) : Prop := ∀ n, ∀ᵐ x, 0 ≤ b n x

/-- Theorem 1.1. For 1 ≤ p < ∞ there are asymptotically monotone non-negative bases
with basis constant arbitrarily close to one. No non-negative basis is monotone. -/
theorem nonneg_basis (𝕜 : Type) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p < ∞) (ε : ℝ) (hε : 0 < ε) :
    (∃ b : LpBasis 𝕜 p, IsNonneg b ∧ AsymptoticallyMonotone b ∧ K b < 1 + ε) ∧
    (∀ b : LpBasis 𝕜 p, IsNonneg b → K b ≠ 1) := by
  exact SCSUpdate.Routes.positive 𝕜 p hp ε hε

/-- The functions γₙ represent the coefficient functionals by the bilinear pairing
aₙ(f) = ∫ f γₙ. This convention also applies to complex scalars. -/
def CoefficientFunctions {q : ℝ≥0∞} (b : LpBasis 𝕜 p) (γ : ℕ → L 𝕜 q) : Prop :=
  ∀ n (f : L 𝕜 p), b.coord n f = ∫ x : ℝ, f x * γ n x

/-- Every coefficient function is non-negative almost everywhere. The conjugate
exponent q is allowed to be ∞ when p = 1. -/
def PositiveBiorthogonals (b : LpBasis 𝕜 p) : Prop :=
  ∃ (q : ℝ≥0∞) (_ : 1 / p + 1 / q = 1) (γ : ℕ → L 𝕜 q),
    CoefficientFunctions b γ ∧ ∀ n, ∀ᵐ x, 0 ≤ γ n x

/-- Corollary 1.2. Both assertions of Theorem 1.1 hold for bases with positive
biorthogonal functionals, including at p = 1. -/
theorem positive_biorthogonal_basis (𝕜 : Type) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p < ∞) (ε : ℝ) (hε : 0 < ε) :
    (∃ b : LpBasis 𝕜 p, PositiveBiorthogonals b ∧ AsymptoticallyMonotone b ∧ K b < 1 + ε) ∧
    (∀ b : LpBasis 𝕜 p, PositiveBiorthogonals b → K b ≠ 1) := by
  exact SCSUpdate.Routes.functionals 𝕜 p hp ε hε

/-! ## Schauder bases of translates -/

/-- The nth basis vector is the translate T_{λₙ} g, where Tₐ g(x) = g(x − a). -/
def IsTranslateBasis (b : LpBasis 𝕜 p) (g : ℝ → 𝕜) (lam : ℕ → ℝ) : Prop :=
  ∀ n, b n =ᵐ[volume] fun x => g (x - lam n)

/-- Growing gaps. Given any distance R, distinct terms of a sufficiently late tail
are more than R apart. -/
def GrowingGaps (lam : ℕ → ℝ) : Prop :=
  ∀ R : ℝ, ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N, i ≠ j → R < |lam i - lam j|

/-- All translation parameters are rational. -/
def RationalShifts (lam : ℕ → ℝ) : Prop := ∀ n, ∃ a : ℚ, lam n = a

/-- F is entire and g is its strictly positive restriction to the real line. -/
def PositiveEntire (F : ℂ → ℂ) (g : ℝ → ℝ) : Prop :=
  Differentiable ℂ F ∧ ∀ x : ℝ, F x = (g x : ℂ) ∧ 0 < g x

/-- Theorem 1.3. For each 1 < p < ∞, a strictly positive entire generator and
one sequence with growing gaps give a basis over both scalar fields. -/
theorem translate_basis (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p) (hfin : p < ∞) :
    ∃ (F : ℂ → ℂ) (g : ℝ → ℝ) (lam : ℕ → ℝ),
      PositiveEntire F g ∧ MemLp g p ∧ GrowingGaps lam ∧
      (∃ b : LpBasis ℝ p, IsTranslateBasis b g lam) ∧
      (∃ b : LpBasis ℂ p, IsTranslateBasis b (fun x => (g x : ℂ)) lam) := by
  exact SCSUpdate.Routes.translates p hp hfin

/-- Every unbounded set S contains all the parameters of some basis of translates.
The generator and the parameters may depend on S. -/
def EveryUnboundedSetWorks (𝕜 : Type) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] : Prop :=
  ∀ S : Set ℝ, ¬ Bornology.IsBounded S →
    ∃ (g : ℝ → 𝕜) (lam : ℕ → ℝ) (b : LpBasis 𝕜 p),
      MemLp g p ∧ (∀ n, lam n ∈ S) ∧ IsTranslateBasis b g lam

/-- Theorem 1.4. The parameters can be chosen from every prescribed unbounded
subset of ℝ if and only if p > 2. -/
theorem prescribed_shifts (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p) (hfin : p < ∞) :
    (EveryUnboundedSetWorks ℝ p ↔ 2 < p) ∧ (EveryUnboundedSetWorks ℂ p ↔ 2 < p) := by
  exact SCSUpdate.Routes.prescribed p hp hfin

/-! ## A common generator for several exponents

Here p ranges over real numbers. `ENNReal.ofReal p` lets Lean use p as an Lᵖ exponent.
`sInf P` is the infimum of P. The sets `Set.Ioi s` and `Set.Ici s` are (s, ∞) and [s, ∞).
-/

/-- 𝓘(g) is the set of exponents 1 < p < ∞ for which g belongs to Lᵖ(ℝ). -/
def Integrability (g : ℝ → ℂ) : Set ℝ := {p | 1 < p ∧ MemLp g (ENNReal.ofReal p)}

/-- The translates of g by λₙ form a basis of the complex space Lᵖ(ℝ). -/
def Generates (g : ℝ → ℂ) (p : ℝ) (lam : ℕ → ℝ) : Prop :=
  ∃ (_ : Fact (1 ≤ ENNReal.ofReal p)), ∃ b : LpBasis ℂ (ENNReal.ofReal p),
    IsTranslateBasis b g lam

/-- 𝓑(g) is the set of exponents 1 < p < ∞ for which g generates a basis of translates. -/
def BasisExponents (g : ℝ → ℂ) : Set ℝ := {p | 1 < p ∧ ∃ lam, Generates g p lam}

/-- A single strictly positive entire generator tends to zero as |x| → ∞ and
satisfies 𝓑(g) = 𝓘(g) = D. For each p in D the shifts can be rational with growing gaps. -/
def RealizesRay (D : Set ℝ) : Prop :=
  ∃ (F : ℂ → ℂ) (g : ℝ → ℝ), PositiveEntire F g ∧ Tendsto g (cocompact ℝ) (𝓝 0) ∧
    let h := fun x => (g x : ℂ)
    BasisExponents h = D ∧ Integrability h = D ∧
    ∀ p ∈ D, ∃ lam, RationalShifts lam ∧ GrowingGaps lam ∧ Generates h p lam

/-- Theorem 1.5. A nonempty set P of exponents admits a common generator exactly
when inf P > 1. Every closed or open ray with endpoint s > 1 is realized exactly. -/
theorem common_generator :
    (∀ P : Set ℝ, P.Nonempty → P ⊆ Set.Ioi 1 →
      ((∃ g : ℝ → ℂ, Measurable g ∧ P ⊆ BasisExponents g) ↔ 1 < sInf P)) ∧
    (∀ s : ℝ, 1 < s → RealizesRay (Set.Ici s) ∧ RealizesRay (Set.Ioi s)) := by
  obtain ⟨common, rays⟩ := SCSUpdate.Routes.common
  refine ⟨fun P hP hsub => ?_, rays⟩
  exact (SCSUpdate.common_measurable_iff P).symm.trans (common P hP hsub)

/-! ## Quasi-greediness and the norms of the partial sum projections -/

/-- The norm of the sum over a greedy set Γ is at most Q times the norm of f.
The coefficients selected by Γ dominate all those outside it in absolute value. -/
def QuasiGreedy (b : LpBasis 𝕜 p) : Prop :=
  ∃ Q : ℝ, ∀ (f : L 𝕜 p) (Γ : Finset ℕ),
    (∀ i ∈ Γ, ∀ j ∉ Γ, ‖b.coord j f‖ ≤ ‖b.coord i f‖) →
    ‖∑ i ∈ Γ, b.coord i f • b i‖ ≤ Q * ‖f‖

/-- There exists a basis of translates with the indicated property. -/
def HasTranslateBasis (𝕜 : Type) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (property : LpBasis 𝕜 p → Prop) : Prop :=
  ∃ (g : ℝ → 𝕜) (lam : ℕ → ℝ) (b : LpBasis 𝕜 p),
    MemLp g p ∧ IsTranslateBasis b g lam ∧ property b

/-- Theorem 1.6. For 1 < p < ∞ with p ≠ 2, a quasi-greedy basis of translates
exists if and only if p > 2. The case p = 2 is left open. -/
theorem quasi_greedy_iff (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : 1 < p) (hfin : p < ∞) (hne : p ≠ 2) :
    (HasTranslateBasis ℝ p QuasiGreedy ↔ 2 < p) ∧
    (HasTranslateBasis ℂ p QuasiGreedy ↔ 2 < p) := by
  have same (𝕜 : Type) [RCLike 𝕜] :
      HasTranslateBasis 𝕜 p QuasiGreedy ↔ SCSUpdate.HasQG 𝕜 p := by
    constructor
    · rintro ⟨g, a, b, hg, hb, h⟩
      exact ⟨g, a, b, hg, hb, (SCSUpdate.qg_iff_paper b).mpr h⟩
    · rintro ⟨g, a, b, hg, hb, h⟩
      exact ⟨g, a, b, hg, hb, (SCSUpdate.qg_iff_paper b).mp h⟩
  obtain ⟨real, complex⟩ := SCSUpdate.Routes.greedy p hp hfin hne
  exact ⟨(same ℝ).trans real, (same ℂ).trans complex⟩

/-- Theorem 1.7. An asymptotically monotone basis of translates exists precisely
at p = 2. One even, strictly positive entire generator works for every ε > 0.
For each ε the same rational shifts work over both fields. -/
theorem asymptotically_monotone_iff :
    (∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], 1 < p → p < ∞ →
      (HasTranslateBasis ℝ p AsymptoticallyMonotone ↔ p = 2) ∧
      (HasTranslateBasis ℂ p AsymptoticallyMonotone ↔ p = 2)) ∧
    ∃ (F : ℂ → ℂ) (g : ℝ → ℝ), Function.Even F ∧ PositiveEntire F g ∧
      ∀ ε : ℝ, 0 < ε → ∃ lam, RationalShifts lam ∧ GrowingGaps lam ∧
        (∃ b : LpBasis ℝ 2, IsTranslateBasis b g lam ∧ AsymptoticallyMonotone b ∧ K b < 1 + ε) ∧
        (∃ b : LpBasis ℂ 2, IsTranslateBasis b (fun x => (g x : ℂ)) lam ∧
          AsymptoticallyMonotone b ∧ K b < 1 + ε) := by
  exact SCSUpdate.Routes.monotone

/-- The series ∑ₙ uₙʳ for non-negative terms. It takes values in [0, ∞], so ∞
expresses divergence. -/
def powerSum (r : ℝ) (u : ℕ → ℝ) : ℝ≥0∞ := ∑' n, ENNReal.ofReal (u n ^ r)

/-- Theorem 1.8. For any basis of translates of L², the logarithmically weighted
excess has infinite limsup, and every positive power of the excess has divergent sum.
The positive index N in the paper is n + 1 here, so log(N + 1) becomes log(n + 2). -/
theorem projection_rate (𝕜 : Type) [RCLike 𝕜] (g : ℝ → 𝕜) (lam : ℕ → ℝ)
    (b : LpBasis 𝕜 2) (hb : IsTranslateBasis b g lam) :
    (limsup (fun n : ℕ => ENNReal.ofReal
      ((Real.log ((n : ℝ) + 2)) ^ 2 * (‖b.proj (n + 1)‖ - 1))) atTop = ∞) ∧
    (∀ t : ℝ, 0 < t → powerSum t (fun n => ‖b.proj (n + 1)‖ - 1) = ∞) := by
  exact SCSUpdate.Routes.rate 𝕜 g lam b hb

/-! ## Coefficient functions -/

/-- Theorem 1.9. Almost everywhere the pth powers of the translates are summable
and the qth powers of the coefficient functions are not. For g ≥ 0 the coefficients
are real almost everywhere, and both signs give divergent sums. For arbitrary g
the coefficient functions cannot themselves be translates of one function. -/
theorem translate_coefficients (𝕜 : Type) [RCLike 𝕜] (p q : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : 1 < p) (hfin : p < ∞) (hpq : 1 / p + 1 / q = 1)
    (g : ℝ → 𝕜) (lam : ℕ → ℝ) (b : LpBasis 𝕜 p) (γ : ℕ → L 𝕜 q)
    (hb : IsTranslateBasis b g lam) (hγ : CoefficientFunctions b γ) :
    (∀ᵐ x, powerSum p.toReal (fun n => ‖g (x - lam n)‖) < ∞ ∧
           powerSum q.toReal (fun n => ‖γ n x‖) = ∞) ∧
    ((∀ᵐ x, 0 ≤ g x) → ∀ᵐ x,
      powerSum q.toReal (fun n => max (RCLike.re (γ n x)) 0) = ∞ ∧
      powerSum q.toReal (fun n => max (-RCLike.re (γ n x)) 0) = ∞) ∧
    ¬ ∃ (f : L 𝕜 q) (μ : ℕ → ℝ), ∀ n, γ n =ᵐ[volume] fun x => f (x - μ n) := by
  exact SCSUpdate.Routes.dual 𝕜 p q hp hfin hpq g lam b γ hb hγ

/-! ## Generic generators

The generators are real-valued. The scalar field refers to the space in which
the translates form a basis. For a set A in X, `A ∈ residual X` means A is comeagre.
`IsMeagre A` means its complement is comeagre.
-/

/-- The closed cone of non-negative functions, with the metric inherited from Lᵖ(ℝ). -/
abbrev Cone (p : ℝ≥0∞) [Fact (1 ≤ p)] := {g : L ℝ p // ∀ᵐ x, 0 ≤ g x}

/-- A sequence of translates is basic if it is a Schauder basis of its closed linear span. -/
def BasicTranslates (𝕜 : Type) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (g : ℝ → ℝ) (lam : ℕ → ℝ) : Prop :=
  ∃ v : ℕ → L 𝕜 p, (∀ n, v n =ᵐ[volume] fun x => (g (x - lam n) : 𝕜)) ∧
    ∃ b : SchauderBasis 𝕜 ↥(Submodule.span 𝕜 (Set.range v)).topologicalClosure,
      ∀ n, (b n : L 𝕜 p) = v n

/-- Parts (i) and (ii). The map ι includes X into the real Lᵖ space.
For fixed Λ, the sequence `lam` must list every element of Λ exactly once. -/
def GenericGenerators (𝕜 : Type) [RCLike 𝕜] {X : Type} [TopologicalSpace X]
    (ι : X → L ℝ p) : Prop :=
  ({g | ∃ lam, GrowingGaps lam ∧
    ∃ b : LpBasis 𝕜 p, IsTranslateBasis b (fun x => (ι g x : 𝕜)) lam} ∈ residual X) ∧
  ∀ Λ : Set ℝ, Λ.Countable → Λ.Infinite →
    IsMeagre {g | ∃ lam : ℕ → ℝ, Function.Injective lam ∧ Set.range lam = Λ ∧
      BasicTranslates 𝕜 p (ι g) lam}

/-- Part (iii). A comeagre set of generators has the stronger property at p = 2.
Each generator works for every tolerance, with shifts allowed to depend on it. -/
def GenericAtTwo (𝕜 : Type) [RCLike 𝕜] {X : Type} [TopologicalSpace X]
    (ι : X → L ℝ 2) : Prop :=
  {g | ∀ ε : ℝ, 0 < ε → ∃ lam, RationalShifts lam ∧ GrowingGaps lam ∧
    ∃ b : LpBasis 𝕜 2, IsTranslateBasis b (fun x => (ι g x : 𝕜)) lam ∧
      AsymptoticallyMonotone b ∧ K b < 1 + ε} ∈ residual X

/-- Corollary 1.10. In the full real space and in its non-negative cone,
(i) generating a basis with growing gaps is comeagre,
(ii) admitting a basic enumeration for a fixed countably infinite set of shifts is meagre,
and (iii) at p = 2 the stronger conclusion with rational shifts is comeagre. -/
theorem generic_generators :
    (∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], 1 < p → p < ∞ →
      (GenericGenerators (p := p) ℝ id ∧ GenericGenerators ℝ (fun g : Cone p => g.val)) ∧
      (GenericGenerators (p := p) ℂ id ∧ GenericGenerators ℂ (fun g : Cone p => g.val))) ∧
    (GenericAtTwo ℝ id ∧ GenericAtTwo ℝ (fun g : Cone 2 => g.val)) ∧
    (GenericAtTwo ℂ id ∧ GenericAtTwo ℂ (fun g : Cone 2 => g.val)) := by
  exact SCSUpdate.Routes.generic

end SchauderLp
