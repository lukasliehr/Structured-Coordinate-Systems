module

public import Lean_Code.Update.SharpModelDensity

@[expose] public section

noncomputable section
open scoped ENNReal
namespace SCSUpdate.SharpModel
open Density Channels

abbrev Grid (d : ℕ) := Fin d → ℤ

structure Discrete (r : ℕ) where
  d : ℕ
  n : ℕ
  hn : 0 < n
  K : Grid d →₀ ℝ
  site : Fin n → Grid d
  slot : Fin n → Fin r
  u : Coeff n →ₗ[ℝ] ℝ
  V : Coeff n → ℝ
  κ : Type
  [fin : Fintype κ]
  C : κ → Channel (Fin n)
  B : ℝ
attribute [instance] Discrete.fin

namespace Discrete
variable {r : ℕ} (D : Discrete r)

-- A finite common support for all the shifted outputs.
def region : Finset (Grid D.d) :=
  Finset.univ.biUnion (fun i => D.K.support.image (fun z => z + D.site i))

def cell (x : Coeff D.n) (z : Grid D.d) (j : Fin r) : ℝ :=
  ∑ i, if D.slot i = j then x i * D.K (z - D.site i) else 0

def mass (x : Coeff D.n) : ℝ :=
  ∑ z ∈ D.region.erase 0, ∑ j, (D.cell x z j)^2

def overlap (x : Coeff D.n) : ℝ :=
  ∑ z ∈ D.region.erase 0, ∑ i, ∑ j,
    if i = j then 0 else |D.cell x z i| * |D.cell x z j|

structure Bounds (sign : Fin r → ℝ) (S ω η : ℝ) (m : ℕ) : Prop where
  Kpos : ∀ z, 0 ≤ D.K z
  Keven : ∀ z, D.K (-z) = D.K z
  anchor : |D.K 0 - 1| < η
  small : (∑ z ∈ D.K.support.erase 0, D.K z ^ 2) < η
  injective : Function.Injective D.site
  nonzero : ∀ i, D.site i ≠ 0
  cost_lt : 2 * cost D.C 2 < η
  env_le : ∀ k g, (D.C k).env g ≤ η / 4
  pos : 0 < D.B
  V_nonneg : ∀ x, 0 ≤ D.V x
  cuts : ∀ k x, D.V (Block.trunc k x) ≤ (1 + ω) * D.V x
  coords : ∀ x, ∑ i, |x i| ≤ D.B * D.V x
  upper : ∀ x, |D.u x| ≤ D.V x
  test : ∃ x, D.u x = 1 ∧ D.V x ≤ 1 + ω
  central : ∀ x, ∑ j, |S * D.cell x 0 j - D.u x * (Real.sqrt r)⁻¹ * sign j| ≤
    1 / (32 * m) * D.V x
  compare : ∀ x, |S^2 * D.mass x + channelEnergy D.C x - D.V x ^ 2| ≤ ω / 8 * D.V x ^ 2
  inactive : ∀ x, S^2 * D.overlap x ≤ ω / 8 * D.V x ^ 2

end Discrete

def DiscreteSupply : Prop :=
  ∀ (r : ℕ), 0 < r → ∀ sign : Fin r → ℝ, (∀ i, sign i = 1 ∨ sign i = -1) →
    ∀ S ω η : ℝ, 0 < S → 0 < ω → ω ≤ 1 / 8 → 0 < η →
    ∀ m : ℕ, 0 < m → ∃ D : Discrete r, D.Bounds sign S ω η m

end SCSUpdate.SharpModel
