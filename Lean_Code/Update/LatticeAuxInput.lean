module

public import Lean_Code.Update.LatticeBounds
public import Lean_Code.Update.LatticeReadingStack

@[expose] public section

/-! # Interface for the auxiliary rows of the measurements -/

noncomputable section
namespace SCSUpdate.Lattice
open Finset Density

abbrev Aux (d : ℕ) :=
  {T : Finset (Fin d) // T.Nonempty} ⊕ (Fin d × Finset (Fin d)) ⊕ Unit ⊕ Fin d

namespace Setup
variable {F : Scale} {s ε p H : ℝ} (P : Setup F s ε) {r m : ℕ}

def auxRow (σ : Fin r → ℝ) (p H : ℝ) : Aux F.d → Op (P.Input r) (P.Output r)
  | .inl T => left (P.face p T.val) _
  | .inr (.inl (j,T)) => left (P.guard p j T) _
  | .inr (.inr (.inl _)) => pair (P.face p univ) (Penalty.penalty σ H)
  | .inr (.inr (.inr j)) => left (P.coarseObs p j) _

def markerSign (z : Fin m × P.Input r) : ℝ := ∏ i, P.signs (z.2.1 i)

def reading (U : Readings (Fin m × P.Input r)) (p : ℝ) (j : Fin m) (x : P.Input r → ℝ) :
    Channels.Data U.ch :=
  ∑ i, x i • Channels.column U.ch P.markerSign p (j,i)

structure ReadsAux (U : Readings (Fin m × P.Input r)) (p H C : ℝ)
    (j : Fin m) (σ : Fin r → ℝ) : Prop where
  upper : ∀ x, Channels.dataNorm U.ch p (P.reading U p j x) ≤ C * P.W σ p H x
  decode : ∀ row : Aux F.d, ∃ D : Channels.Data U.ch →ₗ[ℝ] (P.Output r → ℝ),
    (∀ y, countNorm p (D y) ≤ C * Channels.dataNorm U.ch p y) ∧
    ∀ x, D (P.reading U p j x) = P.auxRow σ p H row x

end Setup

def Auxiliary : Prop :=
  ∀ (F : Scale) (s : ℝ), 1 < s → ∃ C : ℝ, 1 ≤ C ∧
    ∀ {ε : ℝ} (P : Setup F s ε) (r m : ℕ) [NeZero r] [NeZero m]
      (A : Fin m → SignedList r) (H : ℝ), 1 ≤ H → H*ε ≤ 1 →
      ∃ U : Readings (Fin m × P.Input r),
        U.cost s ≤ C * H * ε ∧ U.peak (C * H * ε) ∧
        ∀ {p : ℝ}, Setup.Valid F s p → ∀ j, P.ReadsAux U p H C j (A j).sign

end SCSUpdate.Lattice
