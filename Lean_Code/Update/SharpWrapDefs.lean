module

public import Lean_Code.Update.SharpChannel
public import Lean_Code.Update.SharpScalarSample
public import Lean_Code.Update.SharpAxisDefs

@[expose] public section

/-! The nearly contractive finite model before enumeration of the columns.
Three disjoint masks describe every strict initial segment. -/
noncomputable section
namespace SCSUpdate.SharpModel
open SCSUpdate.Lattice Finset
open Classical

abbrev Pair (k n : ℕ) := Fin k × Fin (2*n)
abbrev Col (k n r : ℕ) := (Pair k n × Pair k n) × Fin r

variable {k n r : ℕ}

def point (Q : ℕ) (u : Pair k n) : Fin k → ZMod Q :=
  Pi.single u.1 (Cycle.punctured Q n u.2)

def obs (Q : ℕ) [NeZero Q] (b : Scalar.Arr Q) (x : Col k n r → ℝ)
    (l : Fin r) (z : PairGrid k Q) :=
  ∑ i : Pair k n, ∑ j : Pair k n, x ((i,j),l) *
    (Axis.tensor b (z.1 - point Q i) * Axis.tensor b (z.2 - point Q j))

def maskPair (Q : ℕ) (u : Col k n r) :=
  Scalar.mask Q n u.1.1.2 * Scalar.mask Q n u.1.2.2

def reflect {I : Type} (P : I → Prop) (x : I → ℝ) (i : I) := if P i then -x i else x i

def labelMask (j₁ j₂ : Fin k) (u : Col k n r) : Prop :=
  u.1.1.1 < j₁ ∨ u.1.1.1 = j₁ ∧ u.1.2.1 < j₂

def siteMask (j₁ j₂ : Fin k) (t₁ : Fin (2*n)) (u : Col k n r) : Prop :=
  u.1.1.1 = j₁ ∧ u.1.2.1 = j₂ ∧ u.1.1.2 < t₁

def rowMask (j₁ j₂ : Fin k) (t₁ t₂ : Fin (2*n)) (l : Fin r) (u : Col k n r) : Prop :=
  u.1.1.1 = j₁ ∧ u.1.2.1 = j₂ ∧ u.1.1.2 = t₁ ∧
  (u.1.2.2 < t₂ ∨ u.1.2.2 = t₂ ∧ u.2 < l)

structure Abstract {Q : ℕ} [NeZero Q] (b : Scalar.Arr Q) (R : Readings (Col k n r))
    (V : (Col k n r → ℝ) → ℝ) (u : (Col k n r → ℝ) →ₗ[ℝ] ℝ)
    (sign : Fin r → ℝ) (ω η ε : ℝ) (m : ℕ) : Prop where
  zero : b 0 = 1
  even : ∀ t, b (-t) = b t
  positive : ∀ t, 0 ≤ Scalar.χ t * b t
  support : ∀ t, b t ≠ 0 → t.valMinAbs.natAbs ≤ Q/8
  small : Axis.tail (Axis.tensor (k := k) b) < ε
  cost : R.cost 2 ^ 2 < η
  nonneg : ∀ x, 0 ≤ V x
  definite : ∀ x, V x = 0 → x = 0
  add : ∀ x y, V (x+y) ≤ V x + V y
  smul : ∀ (t : ℝ) x, V (t • x) = |t| * V x
  upper : ∀ x, |u x| ≤ V x
  test : ∃ x, u x = 1 ∧ V x ≤ 1 + ω
  labels : ∀ j₁ j₂ : Fin k, ∀ x, V (reflect (labelMask j₁ j₂) x) ≤ (1 + ω/8) * V x
  sites : ∀ (j₁ j₂ : Fin k) (t₁ : Fin (2*n)) x,
    V (reflect (siteMask j₁ j₂ t₁) x) ≤ (1 + ω/8) * V x
  rows : ∀ (j₁ j₂ : Fin k) (t₁ t₂ : Fin (2*n)) (l : Fin r) x,
    V (reflect (rowMask j₁ j₂ t₁ t₂ l) x) ≤ (1 + ω/8) * V x
  central : ∀ x, (∑ j, |obs Q b x j 0 - u x * (Real.sqrt r)⁻¹ * sign j|) ≤ 1 / (32*m) * V x
  compare : ∀ x, |(∑ j, ∑ z ∈ univ.erase 0, (obs Q b x j z)^2) + Read.form (Read.A R) x / 2 +
      Read.form (Read.E R) (maskPair Q * x) - V x ^ 2| ≤ ω / 16 * V x ^ 2
  total : ∀ x, (∑ j, ∑ z, (obs Q b x j z)^2) ≤ 10 * V x ^ 2

def AbstractSupply : Prop :=
  ∀ r : ℕ, 0 < r → ∀ sign : Fin r → ℝ, (∀ i, sign i = 1 ∨ sign i = -1) →
    ∀ ω η ε : ℝ, 0 < ω → ω ≤ 1/8 → 0 < η → 0 < ε → ∀ m : ℕ, 0 < m →
    ∃ (k n Q : ℕ) (_ : NeZero Q), 0 < k ∧ 0 < n ∧ Q = 16*(2*n) ∧
      ∃ (b : Scalar.Arr Q) (R : Readings (Col k n r))
        (V : (Col k n r → ℝ) → ℝ) (u : (Col k n r → ℝ) →ₗ[ℝ] ℝ),
        Abstract b R V u sign ω η ε m

end SCSUpdate.SharpModel
