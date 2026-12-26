module

public import Lean_Code.Update.LatticeMasks

@[expose] public section

/-! # The two kinds of boxes in a lattice prefix -/

noncomputable section
namespace SCSUpdate.Lattice
open Finset Sites
namespace Setup
variable {F : Scale} {s ε p H B : ℝ} (P : Setup F s ε) {r : ℕ}

def SiteBox (j : P.Dims) (V : P.Dims → Finset P.X) : Prop :=
  (∀ i, P.ICut (V i)) ∧ (∀ i, i < j → ∃ t, V i = {t}) ∧ (∀ i, j < i → V i = univ)

structure Boxes (σ : Fin r → ℝ) (p H B : ℝ) : Prop where
  large : 1 ≤ B
  labels : ∀ J : P.Dims → Finset P.K, (∀ i, Cut (J i)) → ∀ x : P.Input r → ℝ,
    P.W σ p H (left (tensor (fun i => P.labelCut (J i))) (Fin r) x) ≤ B * P.W σ p H x
  sites : ∀ (u : P.Dims → P.K) (V : P.Dims → Finset P.X) (j : P.Dims), P.SiteBox j V →
    ∀ (L : Finset (Fin r)) (x : P.Input r → ℝ),
      P.W σ p H (pair (tensor (fun i => P.trim (u i) (V i))) (mask L) x) ≤ B * P.W σ p H x

def Ordered (e : Fin (Fintype.card (P.Input r)) ≃ P.Input r)
    (σ : Fin r → ℝ) (p H B : ℝ) : Prop :=
  ∀ (k : ℕ) (x : P.Input r → ℝ),
    P.W σ p H (fun i => if (e.symm i).val < k then x i else 0) ≤ B * P.W σ p H x

end Setup

def OrderBoxes : Prop :=
  ∀ (F : Scale) (B : ℝ), 1 ≤ B → ∃ C : ℝ, 1 ≤ C ∧
    ∀ {s ε : ℝ} (P : Setup F s ε) (r : ℕ) [NeZero r],
    ∃ e : Fin (Fintype.card (P.Input r)) ≃ P.Input r,
      ∀ {p H : ℝ} (σ : Fin r → ℝ), Setup.Valid F s p → P.Boxes σ p H B → P.Ordered e σ p H C

end SCSUpdate.Lattice
