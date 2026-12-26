module

public import Lean_Code.Update.LatticeSites

@[expose] public section

/-! Scale requirements for the single lattice. A common interpolation
window, tensor dimension and fractional orders are fixed near the initial
exponent. The coarse width may be chosen before the other sizes. -/
noncomputable section
set_option autoImplicit false

open Filter ShowcaseProofs.D
open scoped ENNReal Topology
namespace SCSUpdate.Lattice

structure Scale where
  W : Window
  d : ℕ
  hd : 0 < d
  α : ℝ
  ha : 0 < α
  ha' : α < W.b⁻¹
  ν : ℝ
  hv : 0 < ν
  hv' : ν < 1 - W.a⁻¹

namespace Scale

instance (F : Scale) : NeZero F.d := ⟨F.hd.ne'⟩

def T (F : Scale) (k : ℕ) (p : ℝ) :=
  (k:ℝ)^(1 - p⁻¹) * (1 - cycleDamping k)^F.ν

def E (F : Scale) (n a : ℕ) (p : ℝ) :=
  (Sites.size n a : ℝ)^(p⁻¹ - F.α)

def P (n a : ℕ) (p : ℝ) := (Sites.size n a : ℝ)^p⁻¹

structure Bounds (F : Scale) (s ε : ℝ) (k n a H : ℕ) : Prop where
  k_ge : 2 ≤ k
  n_pos : 0 < n
  a_pos : 0 < a
  H_pos : 0 < H
  radius : H ≤ Sites.radius n a
  E_one : ∀ p, F.W.covers p → 1 ≤ F.E n a p
  E_le : ∀ p, F.W.covers p → F.E n a p ≤ F.T k p
  penalty : ∀ p, F.W.covers p → F.T k p ^ F.d / P n a p ≤ ε
  ratio : ∀ p, F.W.covers p → (k:ℝ) / P n a p ≤ ε
  test : ∀ p, F.W.covers p → P n a p * F.T k p ^ (F.d-1) * ((k:ℝ)^(p⁻¹-1))^F.d ≤ ε
  kernel : (k:ℝ)^2 * (2 * (2 * (H:ℝ))^(s⁻¹ - 1)) ≤ ε
  flat : ∀ p, F.W.covers p → (k:ℝ) * (2 * ((H:ℝ) / n) * P n a p) ≤ ε
  coarse : 2 * (Sites.width a : ℝ)^2 / H ≤ ε
  width : (Sites.width a : ℝ)^(s⁻¹ - 1) ≤ ε
  mass : (k : ℝ) / Sites.size n a ≤ ε
  decay : (Sites.size n a : ℝ)^(s⁻¹ - 1) ≤ ε

/-- After fixing a sufficiently large coarse block, all remaining dimensions
can be made larger than any further threshold. -/
def Available (F : Scale) (s : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ A : ℕ, ∃ a : ℕ, A ≤ a ∧ 0 < a ∧
    ∀ L : ℕ, ∃ k n H : ℕ, L ≤ k ∧ L ≤ n ∧ L ≤ H ∧ F.Bounds s ε k n a H

end Scale

def ScaleChoice : Prop :=
  ∀ s p₀ : ℝ, 1 < s → s < p₀ → p₀ < s/(s-1) →
    ∃ (δ : ℝ) (F : Scale), 0 < δ ∧
      (∀ p ∈ Set.Ioo (p₀-δ) (p₀+δ), F.W.covers p) ∧ F.Available s

end SCSUpdate.Lattice
