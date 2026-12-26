module

public import Lean_Code.Update.Family
public import Lean_Code.Update.Transfer

@[expose] public section

/-! Common interface between the discrete density constructions and the
topological selection argument. All norms in this file are norms on the line. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology
namespace SCSUpdate.Density

abbrev Raw := ℝ → ℝ
def power (r : ℝ) (v : Raw) : ℝ := (eLpNorm v (.ofReal r) volume).toReal

/-- All compact test targets are nonzero and bounded. -/
def TestTarget (R : ℕ) (h : Raw) : Prop :=
  ¬ h =ᵐ[volume] 0 ∧ MemLp h ∞ volume ∧ (∀ t : ℝ≥0∞, 1 ≤ t → MemLp h t volume) ∧
  (∀ᵐ x, (R : ℝ) < |x| → h x = 0)

/-- Properties of the center used for principal placement. -/
def Center (v : Raw) : Prop :=
  ¬ v =ᵐ[volume] 0 ∧ (∀ t : ℝ≥0∞, 1 ≤ t → MemLp v t volume) ∧
  (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ᵐ x, R < |x| → |v x| < ε)

structure SignedList (r : ℕ) where
  wd : ℝ
  pos : 0 < wd
  sign : Fin r → ℝ
  signs : ∀ i, sign i = 1 ∨ sign i = -1
  offset : Fin r → ℝ

def GoodList {r : ℕ} (a : SignedList r) (v h : Raw) (B ε p : ℝ) : Prop :=
  B < a.wd * (r : ℝ)^(-(1/p)) ∧ a.wd * (r : ℝ)^(-(1/p)) < 2*B ∧
  power p (fun x => a.wd⁻¹ * (∑ i, a.sign i * v (x - a.offset i)) -
    (power p h)⁻¹ * h x) < ε

/-- Finite simultaneous approximation (the scalar multiplier need not be integral). -/
def HasLists (v h : Raw) (J : Set ℝ) : Prop :=
  ∀ B ε : ℝ, 0 < B → 0 < ε →
    ∃ (r m : ℕ) (entries : Fin m → SignedList r), 0 < r ∧ 0 < m ∧
      ∀ p ∈ J, ∃ i, GoodList (entries i) v h B ε p

def principal (v : Raw) (a : ℝ) {N : ℕ} (c z : Fin N → ℝ) : Raw :=
  fun x => a * v x + ∑ i, c i * v (x - z i)

def auxiliary (even : Bool) (ξ : ℝ) (w : Raw) : Raw :=
  if even then fun x => (Real.sqrt 2)⁻¹ * (w (x-ξ) + w (-x-ξ))
  else fun x => w (x-ξ)

/-- A nearby generator can be chosen after any sufficiently inexpensive separated
positive edit. The freely chosen last translation is also used in the block data.
This is a property of the ambient generator space, proved on the selection side. -/
def Accepts (s : ℝ) (J : Set ℝ) (even : Bool) (v : Raw) (U : Set Raw) : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∀ (N : ℕ) (a : ℝ) (c : Fin N → ℝ),
    0 ≤ a → |a-1| < η → (∀ i, 0 ≤ c i) → (∑ i, c i ^ s) < η →
    ∃ R : ℝ, 0 < R ∧ ∀ z : Fin N → ℝ, (∀ i, R < |z i|) →
    (∀ i j, i ≠ j → R < |z i-z j|) →
    (even = true → Function.Even (principal v a c z)) →
    ∀ w : Raw, (∀ᵐ x, 0 ≤ w x) → (∃ T : ℝ, ∀ᵐ x, T < |x| → w x = 0) →
    eLpNorm w ∞ volume < .ofReal η → MemLp w ∞ volume →
    eLpNorm w (.ofReal s) volume < .ofReal η →
    ∀ L ε : ℝ, 0 < ε → ∃ ξ : ℝ, L < ξ ∧ ∃ V ∈ U, AEStronglyMeasurable V volume ∧ ∀ p ∈ J,
      eLpNorm (fun x => V x - (principal v a c z x + auxiliary even ξ w x))
        (.ofReal p) volume < .ofReal ε

/-- Allow an auxiliary s below both p₀ and its conjugate. Compact subintervals
can touch the desired integrability threshold of the final generator. -/
def LatticeDensity : Prop :=
  ∀ s p₀ : ℝ, 1 < s → s < p₀ → p₀ < s/(s-1) →
    ∃ d : ℝ, 0 < d ∧ ∀ J : Set ℝ, J.Nonempty → IsCompact J → OrdConnected J →
    J ⊆ Ioo s (s/(s-1)) → J ⊆ Ioo (p₀-d) (p₀+d) →
    ∀ M : ℝ, 2 ≤ M → ∃ C : ℝ, 2 ≤ C ∧
    ∀ R m : ℕ, 0 < R → 0 < m → ∀ v h : Raw, Center v → TestTarget R h →
      HasLists v h J → (∀ p ∈ J, M⁻¹ < power p v ∧ power p v < M) →
      ∀ U : Set Raw, Accepts s J false v U →
        ∃ V ∈ U, UniformTest (ENNReal.ofReal '' J) V h R m Set.univ C false

def SharpTest (v h : Raw) (R m : ℕ) (c δ : ℝ) : Prop :=
  ∃ (g h₀ : L ℝ 2) (F : Block 2) (e B : ℝ), g =ᵐ[volume] v ∧ g ≠ 0 ∧ h₀ =ᵐ[volume] h ∧
    0 < e ∧ e < 1 / (m : ℝ) ∧ 0 < B ∧ F.Coordinates B ∧
    F.HilbertFamily g (‖h₀‖⁻¹ • h₀) R c δ e

def SharpDensity : Prop :=
  ∀ (c δ : ℝ), 0 < c → c < 1 / 10 → 0 < δ → δ < 1 / 10 →
    ∀ R m : ℕ, 0 < R → 0 < m → ∀ v h : Raw, Center v → TestTarget R h →
      HasLists v h {2} → ∀ even : Bool, (even = true → Function.Even v) →
      ∀ U : Set Raw, Accepts 2 {2} even v U → ∃ V ∈ U, SharpTest V h R m c δ

end SCSUpdate.Density
