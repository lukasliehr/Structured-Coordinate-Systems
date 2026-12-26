module

public import Lean_Code.Update.ChannelsBasic
public import Lean_Code.Update.DensityInputs
public import Lean_Code.Update.LatticeInterpolation
public import Lean_Code.Update.Models

@[expose] public section

/-!
# Discrete finite packet for ordinary density

All locations are unscaled. One sufficiently large positive multiplier will
separate all cells on the line. The error arrays are measured one list entry
at a time, since translated templates can overlap inside each cell.
-/

noncomputable section
namespace SCSUpdate.Lattice
open Density Channels

/-- The same edited kernel and channels serve all lists, for every exponent. -/
structure Packet (r m : ℕ) where
  n : ℕ
  hn : 0 < n
  N : ℕ
  c : Fin N → ℝ
  hc : ∀ i, 0 ≤ c i
  z : Fin N → ℝ
  hz : ∀ i, z i ≠ 0
  inj_z : Function.Injective z
  mark : Fin m × Fin n → ℝ
  hm : ∀ i, mark i ≠ 0
  inj_m : Function.Injective mark
  entry : Fin n → Fin r
  sign : Fin m × Fin n → ℝ
  hs : ∀ i, sign i = 1 ∨ sign i = -1
  K : Type
  [finK : Fintype K]
  ch : K → Channel (Fin m × Fin n)
  Ω : Type
  [finΩ : Fintype Ω]
  site : Ω → ℝ
  hsite : ∀ i, site i ≠ 0
  inj_site : Function.Injective site
  tag : Fin m → Ω → Fin r

attribute [instance] Packet.finK Packet.finΩ

namespace Packet
variable {r m : ℕ} (P : Packet r m)

def place : Option P.Ω → ℝ
  | none => 0
  | some i => P.site i

def extras (p : ℝ) (j : Fin m) (x : Fin P.n → ℝ) : Data P.ch :=
  ∑ i, x i • column P.ch P.sign p (j,i)

structure Model (σ : Fin r → ℝ) (j : Fin m) (p C ε B : ℝ) where
  W : (Fin P.n → ℝ) → ℝ
  u : (Fin P.n → ℝ) →ₗ[ℝ] ℝ
  Y : (Fin P.n → ℝ) →ₗ[ℝ] (P.Ω → ℝ)
  D : ((P.Ω → ℝ) × Data P.ch) →ₗ[ℝ] (Fin P.n → ℝ)
  nonneg : ∀ x, 0 ≤ W x
  cuts : ∀ k x, W (Block.trunc k x) ≤ C * W x
  coords : ∀ x, ∑ i, |x i| ≤ B * W x
  functional : ∀ x, |u x| ≤ W x
  test : ∃ x, u x = 1 ∧ W x ≤ 2
  upper : ∀ x, countNorm p (Y x) + Channels.dataNorm P.ch p (P.extras p j x) ≤ C * W x
  inverse : ∀ x, D (Y x, P.extras p j x) = x
  read : ∀ y t, W (D (y,t)) ≤ C * (countNorm p y + Channels.dataNorm P.ch p t)
  expansion : ∀ x, ∃ e : Fin r → Option P.Ω → ℝ,
    (∑ l, countNorm p (e l)) ≤ ε * W x ∧
    ∀ (E : Type) [AddCommGroup E] [Module ℝ E] (T : ℝ → Fin r → E),
      (∑ i, (P.sign (j,i) * x i) •
        (T (P.mark (j,i)) (P.entry i) +
          ∑ a, P.c a • T (P.mark (j,i) + P.z a) (P.entry i))) =
      (∑ z, Y x z • T (P.site z) (P.tag j z)) +
      (u x * (r : ℝ)^(-(1/p))) • (∑ l, σ l • T 0 l) +
      (∑ l, ∑ z, e l z • T (P.place z) l)

end Packet

/-- Uniform discrete input for the physical placement. The reference coefficient
is exactly one, as the odd-step kernel has no perturbation at the origin. -/
def DiscreteDensity : Prop :=
  ∀ s p₀ : ℝ, 1 < s → s < p₀ → p₀ < s/(s-1) →
    ∃ d : ℝ, 0 < d ∧ ∀ J : Set ℝ, J.Nonempty → IsCompact J → Set.OrdConnected J →
    J ⊆ Set.Ioo s (s/(s-1)) → J ⊆ Set.Ioo (p₀-d) (p₀+d) →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ r m : ℕ, 0 < r → 0 < m → ∀ A : Fin m → SignedList r,
      ∀ ε : ℝ, 0 < ε → ∃ (P : Packet r m) (B : ℝ), 0 < B ∧
        (∑ i, P.c i ^ s) < ε ∧ Channels.cost P.ch s < ε ∧
        (∀ k g, (P.ch k).env g ≤ ε) ∧
        ∀ p ∈ J, ∀ j, Nonempty (P.Model (A j).sign j p C ε B)

end SCSUpdate.Lattice
