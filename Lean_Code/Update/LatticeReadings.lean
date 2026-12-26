module

public import Lean_Code.Update.ChannelsBasic
public import Lean_Code.Update.LatticeSites

@[expose] public section

/-! # The finite site readings -/

noncomputable section
namespace SCSUpdate.Lattice
open Channels

abbrev COp (I J : Type) := (I → ℂ) →ₗ[ℂ] (J → ℂ)

structure Readings (I : Type) where
  K : Type
  [fin : Fintype K]
  ch : K → Channel I

attribute [instance] Readings.fin

namespace Readings
variable {I : Type} [Fintype I] (R : Readings I)

abbrev Out := (k : R.K) × (R.ch k).G

def cost (p : ℝ) : ℝ := Channels.cost R.ch p

def peak (C : ℝ) : Prop := ∀ k g, (R.ch k).env g ≤ C

def coeff (p : ℝ) (i : I) (z : R.Out) : ℂ :=
  let c := R.ch z.1
  c.mass ^ p⁻¹ • (c.phase i * c.f (z.2 - c.a i))

def envelope (σ : I → ℝ) (p : ℝ) (i : I) (z : R.Out) : ℝ :=
  let c := R.ch z.1
  c.mass ^ p⁻¹ * (σ i * c.env (z.2 - c.a i))

def read (p : ℝ) : COp I R.Out where
  toFun x z := ∑ i, x i * R.coeff p i z
  map_add' x y := by funext z; simp [add_mul, Finset.sum_add_distrib]
  map_smul' t x := by funext z; simp [Finset.mul_sum, mul_assoc]

def env (σ : I → ℝ) (p : ℝ) : Op I R.Out where
  toFun x z := ∑ i, x i * R.envelope σ p i z
  map_add' x y := by funext z; simp [add_mul, Finset.sum_add_distrib]
  map_smul' t x := by funext z; simp [Finset.mul_sum, mul_assoc]

end Readings

namespace Sites
variable {n a : ℕ} [NeZero n] [NeZero a]

def parity (x : Site n a) : ℝ := (-1 : ℝ) ^ x.2.2.val

def coarse (x : Site n a → ℂ) (t : Site n a) : ℂ :=
  (Fintype.card (Within a) : ℂ)⁻¹ * ∑ u : Within a, x (t.1,u)

def carrier (t : Site n a) : ℂ := profile t

structure Reads (R : Readings (Site n a)) (coarseOnly : Bool) (C : ℝ) : Prop where
  upper : ∀ (p : ℝ), 1 < p → ∀ x, countNorm p (R.read p x) ≤ C * countNorm p x
  upperEnv : ∀ (p : ℝ), 1 < p → ∀ x, countNorm p (R.env parity p x) ≤ C * countNorm p x
  kill : ∀ (p : ℝ), 1 < p → R.read p carrier = 0
  killEnv : ∀ (p : ℝ), 1 < p → R.env parity p profile = 0
  inverse : ∀ (p : ℝ), 1 < p → ∃ D : COp R.Out (Site n a),
    (∀ y, countNorm p (D y) ≤ C * countNorm p y) ∧
    ∀ x, ∃ c : ℂ, D (R.read p x) = (if coarseOnly then coarse x else x) - c • carrier

def SiteReadings : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (n a : ℕ) [NeZero n] [NeZero a],
    ∃ W V : Readings (Site n a), Reads W false C ∧ Reads V true C ∧
      W.peak C ∧ V.peak (C / (width a : ℝ)) ∧ ∀ p : ℝ, 1 < p →
        W.cost p ≤ C ∧ V.cost p ≤ C * (width a : ℝ) ^ (p⁻¹ - 1)

end Sites
end SCSUpdate.Lattice
