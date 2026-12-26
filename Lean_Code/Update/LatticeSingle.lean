module

public import Lean_Code.Update.LatticeInputs

@[expose] public section

/-! # The single lattice in the discrete construction -/

noncomputable section
namespace SCSUpdate.Lattice
open Density Channels

/-- This kernel is the nonnegative signed modulation of the tensor kernel.
Only those sums of sites with its support must be represented additively. -/
structure Bank (r m : ℕ) where
  n : ℕ
  hn : 0 < n
  G : Type
  [grp : AddCommGroup G]
  [fin : Fintype G]
  a : G → ℝ
  ha : ∀ i, 0 ≤ a i
  h0 : a 0 = 1
  mark : Fin n → G
  hm : ∀ i, mark i ≠ 0
  entry : Fin n → Fin r
  distinct : ∀ i j, entry i = entry j → mark i = mark j → i = j
  e : G → ℝ
  e0 : e 0 = 0
  inj : Function.Injective e
  add : ∀ i z, a z ≠ 0 → e (mark i + z) = e (mark i) + e z
  sign : Fin m × Fin n → ℝ
  hs : ∀ i, sign i = 1 ∨ sign i = -1
  K : Type
  [finK : Fintype K]
  ch : K → Channel (Fin m × Fin n)

attribute [instance] Bank.finK Bank.grp Bank.fin

namespace Bank
variable {r m : ℕ} (P : Bank r m)

def extras (p : ℝ) (j : Fin m) (x : Fin P.n → ℝ) : Data P.ch :=
  ∑ i, x i • column P.ch P.sign p (j,i)

def obs (j : Fin m) (x : Fin P.n → ℝ) (w : Fin r × P.G) : ℝ :=
  ∑ i, if P.entry i = w.1 then (P.sign (j,i) * x i) * P.a (w.2 - P.mark i) else 0

def off : P.G → ℝ := by
  classical
  exact fun z => if z = 0 then 0 else P.a z

structure Model (σ : Fin r → ℝ) (j : Fin m) (p C ε B : ℝ) where
  W : (Fin P.n → ℝ) → ℝ
  u : (Fin P.n → ℝ) →ₗ[ℝ] ℝ
  D : ((Fin r × P.G → ℝ) × Data P.ch) →ₗ[ℝ] (Fin P.n → ℝ)
  nonneg : ∀ x, 0 ≤ W x
  cuts : ∀ k x, W (Block.trunc k x) ≤ C * W x
  coords : ∀ x, ∑ i, |x i| ≤ B * W x
  functional : ∀ x, |u x| ≤ W x
  test : ∃ x, u x = 1 ∧ W x ≤ 2
  upper : ∀ x, countNorm p (P.obs j x) + Channels.dataNorm P.ch p (P.extras p j x) ≤ C * W x
  inverse : ∀ x (y : Fin r × P.G → ℝ), (∀ l z, z ≠ 0 → y (l,z) = P.obs j x (l,z)) →
    D (y, P.extras p j x) = x
  read : ∀ y t, W (D (y,t)) ≤ C * (countNorm p y + Channels.dataNorm P.ch p t)
  center : ∀ x, (∑ l, |P.obs j x (l,0) - u x * (r : ℝ)^(-(1/p)) * σ l|) ≤ ε * W x

end Bank

def SingleDensity : Prop :=
  ∀ s p₀ : ℝ, 1 < s → s < p₀ → p₀ < s/(s-1) →
    ∃ d : ℝ, 0 < d ∧ ∀ J : Set ℝ, J.Nonempty → IsCompact J → Set.OrdConnected J →
    J ⊆ Set.Ioo s (s/(s-1)) → J ⊆ Set.Ioo (p₀-d) (p₀+d) →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ r m : ℕ, 0 < r → 0 < m → ∀ A : Fin m → SignedList r,
      ∀ ε : ℝ, 0 < ε → ∃ (P : Bank r m) (B : ℝ), 0 < B ∧
        countNorm s P.off ≤ ε ∧ Channels.cost P.ch s < ε ∧
        (∀ k g, (P.ch k).env g ≤ ε) ∧
        ∀ p ∈ J, ∀ j, Nonempty (P.Model (A j).sign j p C ε B)

end SCSUpdate.Lattice
