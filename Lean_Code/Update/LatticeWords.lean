module

public import Lean_Code.Update.LatticeLetters

@[expose] public section

/-!
# Single-coordinate letters and products

All output spaces are padded to the same product of a label and a site
cycle. The measured mean occupies the zero site in that product.
-/

noncomputable section
namespace SCSUpdate.Lattice
open Finset Sites

inductive Letter where
  | rest
  | diff
  | scaled
  | trace
  | marked
  | coarse
  deriving DecidableEq

namespace Setup
variable {F : Scale} {s ε p : ℝ} (P : Setup F s ε)

abbrev Dims (_P : Setup F s ε) := Fin F.d
abbrev Array := P.Dims → P.Col
abbrev Rows := P.Dims → P.Grid
abbrev Physical := P.Dims → P.Arms

def axis (j : P.K) : P.Grid := (j,0)
lemma axis_inj : Function.Injective P.axis := fun _ _ h => congrArg Prod.fst h

def pad : Op P.K P.Grid := push P.axis
def unpad : Op P.Grid P.K := LinearMap.funLeft ℝ ℝ P.axis

def extendSites : Op P.Col P.Grid := right P.K put
def restrictSites : Op P.Grid P.Col := right P.K get

def letter (p : ℝ) : Letter → Op P.Col P.Grid
  | .rest => P.extendSites.comp P.R
  | .diff => P.D
  | .scaled => P.pad.comp (P.scaled p)
  | .trace => P.pad.comp (P.traceMean p)
  | .marked => P.pad.comp (P.marked p)
  | .coarse => P.extendSites.comp P.coarseRest

def split (T : Finset P.Dims) (i : P.Dims) : Op P.Col P.Grid :=
  if i ∈ T then P.pad.comp P.μ else P.extendSites.comp P.R

def synth (T : Finset P.Dims) (i : P.Dims) : Op P.Grid P.Col :=
  if i ∈ T then P.fill.comp P.unpad else P.restrictSites

def correct (T : Finset P.Dims) (i : P.Dims) : Op P.Grid P.Grid :=
  (P.split T i).comp (P.synth T i)

def mag (p : ℝ) (T : Finset P.Dims) (i : P.Dims) : Op P.Grid P.Grid :=
  if i ∈ T then left (P.M p) P.Z else LinearMap.id

def partialDiff : Op P.Grid P.Grid := right P.K (diff (size P.n P.a) F.α)

def guardMag (p : ℝ) (T : Finset P.Dims) (l i : P.Dims) : Op P.Grid P.Grid :=
  if i < l then P.partialDiff else
    if i = l then Scale.P P.n P.a p • LinearMap.id else
    if i ∈ T then F.T P.k p • LinearMap.id else LinearMap.id


def faceWord (T : Finset P.Dims) (i : P.Dims) : Letter :=
  if i ∈ T then .marked else .rest

def guardWord (l : P.Dims) (S : Finset P.Dims) (i : P.Dims) : Letter :=
  if i < l then .diff else if i = l then .scaled else if i ∈ S then .trace else .rest

def coarseWord (l i : P.Dims) : Letter := if i = l then .coarse else .rest

def observe (p : ℝ) (w : P.Dims → Letter) : Op P.Array P.Rows :=
  tensor (fun i => P.letter p (w i))

def face (p : ℝ) (T : Finset P.Dims) : Op P.Array P.Rows :=
  P.observe p (P.faceWord T)

def guard (p : ℝ) (l : P.Dims) (T : Finset P.Dims) : Op P.Array P.Rows :=
  P.observe p (P.guardWord l T)

def coarseObs (p : ℝ) (l : P.Dims) : Op P.Array P.Rows :=
  P.observe p (P.coarseWord l)

def component (T : Finset P.Dims) : Op P.Array P.Rows := tensor (P.split T)

def restore (T : Finset P.Dims) : Op P.Rows P.Array := tensor (P.synth T)

def physical : Op P.Array P.Physical := tensor (fun _ => P.Q)

end Setup

def PairDecode : Prop :=
  ∀ (F : Scale) (s : ℝ), 1 < s → ∃ C : ℝ, 1 ≤ C ∧
  ∀ {ε : ℝ} (P : Setup F s ε) (p : ℝ), Setup.Valid F s p →
    ∀ (T : Finset P.Dims) (l : P.Dims) (w : ℝ), 0 < w →
      let A : Op P.Rows P.Rows := w • tensor (P.mag p T)
      let B : Op P.Rows P.Rows := tensor (P.guardMag p T l)
      ∃ D : ((P.Rows → ℝ) × (P.Rows → ℝ)) →ₗ[ℝ] (P.Rows → ℝ),
        (∀ x, D (A x, B x) = x) ∧
        ∀ y z, countNorm p (A (D (y,z))) + countNorm p (B (D (y,z))) ≤
          C * (countNorm p y + countNorm p z)

end SCSUpdate.Lattice
