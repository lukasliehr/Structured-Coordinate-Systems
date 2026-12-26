module

public import Lean_Code.Update.LatticeAxis
public import Lean_Code.Update.LatticeReadingBasic

@[expose] public section

/-! # The single-coordinate measurements -/

noncomputable section
namespace SCSUpdate.Lattice
open Sites
namespace Setup
variable {F : Scale} {s ε : ℝ} (P : Setup F s ε)

def μ : Op P.Col P.K where
  toFun x j := mean (fun t => x (j,t))
  map_add' x y := by
    funext j
    exact map_add mean (fun t => x (j,t)) (fun t => y (j,t))
  map_smul' t x := by
    funext j
    exact map_smul mean t (fun u => x (j,u))

def M (p : ℝ) : Op P.K P.K := F.T P.k p • label P.k F.ν

def scaled (p : ℝ) : Op P.Col P.K := Scale.P P.n P.a p • P.μ

def traceMean (p : ℝ) : Op P.Col P.K := F.T P.k p • P.μ

def marked (p : ℝ) : Op P.Col P.K := (P.M p).comp P.μ

def D : Op P.Col P.Grid := right P.K ((diff (size P.n P.a) F.α).comp put)

def R : Op P.Col P.Col := right P.K rest

def signs (i : P.Col) : ℝ := parity i.2

def coarseRest : Op P.Col P.Col := right P.K (coarseR.comp rest)

end Setup
end SCSUpdate.Lattice


namespace SCSUpdate.Lattice
namespace Setup
variable {F : Scale} {s ε : ℝ} (P : Setup F s ε)

/-- Forward and reverse estimates for one of the local channel families. -/
structure Captures {J : Type} [Fintype J] (U : Readings P.Col) (A : ℝ → Op P.Col J)
    (C costLoss envLoss : ℝ) : Prop where
  cost : U.cost s ≤ costLoss
  peak : U.peak costLoss
  obs : ∀ p : ℝ, Valid F s p → U.Observe p C (A p)
  env : ∀ p : ℝ, Valid F s p → ∀ x, countNorm p (U.env P.signs p x) ≤ envLoss * countNorm p x
  fill : ∀ p : ℝ, Valid F s p → ∀ c,
    countNorm p (U.env P.signs p (P.fill c)) ≤ envLoss * countNorm p c

end Setup

def LocalReadings : Prop :=
  ∀ (F : Scale) (s : ℝ), 1 < s → ∃ C : ℝ, 1 ≤ C ∧
  ∀ (ε : ℝ) (P : Setup F s ε), ∃ U V W Y : Readings P.Col,
    P.Captures U P.scaled C (C*ε) C ∧
    P.Captures V P.traceMean C (C*ε) C ∧
    P.Captures W P.marked C (C*ε) (C*ε) ∧
    P.Captures Y (fun _ => P.D) C C C

end SCSUpdate.Lattice
