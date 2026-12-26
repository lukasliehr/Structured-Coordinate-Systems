module

public import Lean_Code.Update.LatticeAuxInput

@[expose] public section

/-! # Interface for reconstruction on arbitrary finite data -/

noncomputable section
namespace SCSUpdate.Lattice
open Finset Density

namespace Setup
variable {F : Scale} {s ε p H : ℝ} (P : Setup F s ε) {r : ℕ}

abbrev RawData (r : ℕ) :=
  (P.Physical × Fin r → ℝ) × (Aux F.d → P.Output r → ℝ)

def reconstructs (σ : Fin r → ℝ) (p H C : ℝ) : Prop :=
  ∃ D : P.RawData r →ₗ[ℝ] (P.Input r → ℝ),
    (∀ x (y : P.Physical × Fin r → ℝ),
      (∀ z l, z ≠ 0 → y (z,l) = left P.physical (Fin r) x (z,l)) →
      D (y, fun row => P.auxRow σ p H row x) = x) ∧
    ∀ (y : P.Physical × Fin r → ℝ) (t : Aux F.d → P.Output r → ℝ) (M : ℝ), 0 ≤ M → countNorm p y ≤ M →
      (∀ row : Aux F.d, countNorm p (t row) ≤ M) → P.W σ p H (D (y,t)) ≤ C * M

def PhysicalBound (p : ℝ) : Prop :=
  ∀ (r : ℕ) (σ : Fin r → ℝ) (H : ℝ) (x : P.Input r → ℝ),
    countNorm p (left P.physical (Fin r) x) ≤ numFaces F * 6^F.d * P.W σ p H x

end Setup

def FullDecoder : Prop :=
  ∀ (F : Scale) (s : ℝ), 1 < s → ∃ C : ℝ, 1 ≤ C ∧
    ∀ {ε : ℝ} (P : Setup F s ε) {p : ℝ}, Setup.Valid F s p → P.PhysicalBound p →
      ∀ (r : ℕ) [NeZero r] (σ : Fin r → ℝ), (∀ i, |σ i| = 1) →
        ∀ H : ℝ, 1 ≤ H → H*ε ≤ 1 → P.reconstructs σ p H C

end SCSUpdate.Lattice
