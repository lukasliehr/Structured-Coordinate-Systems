module

public import Lean_Code.Update.Selection

@[expose] public section

/-! No uncountable unions over enumerations. Use real coefficients in the
finite test also when the basic sequence is complex. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
namespace SCSUpdate
variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {X : Type} [TopologicalSpace X]

def FiniteOrder (v : L ℝ p) (Λ : Set ℝ) (K : ℕ) : Prop :=
  ∀ s : Finset ℝ, (s : Set ℝ) ⊆ Λ → ∃ σ : Fin s.card ≃ ↥s,
    ∀ (c : Fin s.card → ℝ) (k : ℕ),
      ‖∑ i : Fin s.card, if i.val < k then c i • translateClass (σ i).val v else 0‖ ≤
        (K : ℝ) * ‖∑ i : Fin s.card, c i • translateClass (σ i).val v‖

def PassesOrder (𝕜 : Type) [RCLike 𝕜] (v : L ℝ p) (Λ : Set ℝ) : Prop :=
  ∃ a : ℕ → ℝ, Function.Injective a ∧ Set.range a = Λ ∧ Basic 𝕜 p v a

/-- B5. This aspect is independent of family selection. -/
def FiniteTests (ι : X → L ℝ p) : Prop :=
  ∀ Λ : Set ℝ, Λ.Countable → Λ.Infinite →
    (∀ K : ℕ, IsNowhereDense {x | FiniteOrder (ι x) Λ K}) ∧
    ∀ x, PassesOrder ℝ (ι x) Λ ∨ PassesOrder ℂ (ι x) Λ → ∃ K : ℕ, FiniteOrder (ι x) Λ K

def OrdinaryInputs (ι : X → L ℝ p) : Prop :=
  {x | HasSupply (ι x)} ∈ residual X ∧ FiniteTests ι

def HilbertTests (ι : X → L ℝ 2) : Prop :=
  {x | ι x ≠ 0 ∧ HilbertSupply (ι x)} ∈ residual X

theorem genericAt_of (A : EveryAssembly) (hp : 1 < p) (hf : p < ∞)
    (ι : X → L ℝ p) (h : OrdinaryInputs ι) : GenericAt ℝ ι ∧ GenericAt ℂ ι := by
  obtain ⟨sel, test⟩ := h
  have neg (Λ : Set ℝ) (hc : Λ.Countable) (hi : Λ.Infinite) :
      IsMeagre {x | PassesOrder ℝ (ι x) Λ ∨ PassesOrder ℂ (ι x) Λ} := by
    obtain ⟨closed, hsub⟩ := test Λ hc hi
    refine (isMeagre_iUnion (fun K => (closed K).isMeagre)).mono ?_
    intro x hx
    obtain ⟨K, hK⟩ := hsub x hx
    exact Set.mem_iUnion.mpr ⟨K, hK⟩
  constructor
  · constructor
    · refine Filter.mem_of_superset sel fun x hx => ?_
      obtain ⟨a, ha, hr, -⟩ := HasSupply.realize A hp hf hx
      exact ⟨a, ha, hr⟩
    · exact fun Λ hc hi => (neg Λ hc hi).mono fun _ hx => Or.inl hx
  · constructor
    · refine Filter.mem_of_superset sel fun x hx => ?_
      obtain ⟨a, ha, -, hc⟩ := HasSupply.realize A hp hf hx
      exact ⟨a, ha, hc⟩
    · exact fun Λ hc hi => (neg Λ hc hi).mono fun _ hx => Or.inr hx

theorem genericSharp_of (A : HilbertAssembly) (ι : X → L ℝ 2) (h : HilbertTests ι) :
    GenericSharp ℝ ι ∧ GenericSharp ℂ ι := by
  constructor
  · refine Filter.mem_of_superset h fun x hx ε he => ?_
    obtain ⟨a, hq, ha, hr, -⟩ := A (ι x) hx.1 hx.2 ε he
    exact ⟨a, hq, ha, hr⟩
  · refine Filter.mem_of_superset h fun x hx ε he => ?_
    obtain ⟨a, hq, ha, -, hc⟩ := A (ι x) hx.1 hx.2 ε he
    exact ⟨a, hq, ha, hc⟩

def GenericInputs : Prop :=
  (∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], 1 < p → p < ∞ →
    OrdinaryInputs (p := p) id ∧ OrdinaryInputs (fun x : Cone p => x.val)) ∧
  HilbertTests id ∧ HilbertTests (fun x : Cone 2 => x.val)

theorem generic_generators_of (A : EveryAssembly) (H : HilbertAssembly) (S : GenericInputs) :
    Goal.generic_generators := by
  obtain ⟨ordinary, all₂, cone₂⟩ := S
  constructor
  · intro p i hp hf
    obtain ⟨full, cone⟩ := ordinary p hp hf
    obtain ⟨ar, ac⟩ := genericAt_of A hp hf id full
    obtain ⟨cr, cc⟩ := genericAt_of A hp hf _ cone
    exact ⟨⟨ar, cr⟩, ac, cc⟩
  · obtain ⟨ar, ac⟩ := genericSharp_of H id all₂
    obtain ⟨cr, cc⟩ := genericSharp_of H _ cone₂
    exact ⟨⟨ar, cr⟩, ac, cc⟩

end SCSUpdate
