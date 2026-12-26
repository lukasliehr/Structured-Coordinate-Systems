module

public import Lean_Code.Update.SharpDiscrete

@[expose] public section

/-! A single pair of tensor blocks, used at every list position. The
positive tail budget can be chosen independently of the tolerance for the
central functional. All coefficients in this interface include their signs. -/
noncomputable section
namespace SCSUpdate.SharpModel
open Channels

abbrev PairGrid (k Q : ℕ) := (Fin k → ZMod Q) × (Fin k → ZMod Q)
def Fits {k Q : ℕ} [NeZero Q] (x : PairGrid k Q) : Prop :=
  (∀ i, (x.1 i).valMinAbs.natAbs ≤ Q / 8) ∧ (∀ i, (x.2 i).valMinAbs.natAbs ≤ Q / 8)

structure Bank (r : ℕ) where
  k : ℕ
  Q : ℕ
  [period : NeZero Q]
  n : ℕ
  hn : 0 < n
  F : PairGrid k Q → ℝ
  site : Fin n → PairGrid k Q
  slot : Fin n → Fin r
  u : Coeff n →ₗ[ℝ] ℝ
  V : Coeff n → ℝ
  κ : Type
  [fin : Fintype κ]
  C : κ → Channel (Fin n)
  B : ℝ
attribute [instance] Bank.period Bank.fin

namespace Bank
variable {r : ℕ} (A : Bank r)
abbrev G := PairGrid A.k A.Q

def obs (x : Coeff A.n) (j : Fin r) (z : A.G) : ℝ :=
  ∑ i, if A.slot i = j then x i * A.F (z - A.site i) else 0

def mass (x : Coeff A.n) : ℝ := ∑ j, ∑ z ∈ Finset.univ.erase (0 : A.G), (A.obs x j z)^2

structure Bounds (sign : Fin r → ℝ) (S ω η ε : ℝ) (m : ℕ) : Prop where
  Fpos : ∀ z, 0 ≤ A.F z
  Feven : ∀ z, A.F (-z) = A.F z
  zero : A.F 0 = 1
  small : (∑ z ∈ Finset.univ.erase (0 : A.G), A.F z ^ 2) < ε
  support : ∀ z, A.F z ≠ 0 → Fits z
  marked : ∀ i, Fits (A.site i)
  injective : Function.Injective (fun i => (A.slot i, A.site i))
  nonzero : ∀ i, A.site i ≠ 0
  cost_lt : 2 * cost A.C 2 < η
  env_le : ∀ k g, (A.C k).env g ≤ η / 4
  pos : 0 < A.B
  V_nonneg : ∀ x, 0 ≤ A.V x
  cuts : ∀ k x, A.V (Block.trunc k x) ≤ (1 + ω) * A.V x
  coords : ∀ x, ∑ i, |x i| ≤ A.B * A.V x
  upper : ∀ x, |A.u x| ≤ A.V x
  test : ∃ x, A.u x = 1 ∧ A.V x ≤ 1 + ω
  central : ∀ x, ∑ j, |S * A.obs x j 0 - A.u x * (Real.sqrt r)⁻¹ * sign j| ≤
    1 / (32 * m) * A.V x
  compare : ∀ x, |S^2 * A.mass x + channelEnergy A.C x - A.V x ^ 2| ≤ ω / 16 * A.V x ^ 2
  total : ∀ x, S^2 * (∑ j, ∑ z, (A.obs x j z)^2) ≤ 10 * A.V x ^ 2

end Bank

def BankSupply : Prop :=
  ∀ (r : ℕ), 0 < r → ∀ sign : Fin r → ℝ, (∀ i, sign i = 1 ∨ sign i = -1) →
    ∀ S ω η ε : ℝ, 0 < S → 0 < ω → ω ≤ 1 / 8 → 0 < η → 0 < ε →
    ∀ m : ℕ, 0 < m → ∃ A : Bank r, A.Bounds sign S ω η ε m

end SCSUpdate.SharpModel
