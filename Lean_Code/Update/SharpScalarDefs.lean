module

public import Lean_Code.Update.LatticeKernel
public import Lean_Code.Update.SharpModelDyadic

@[expose] public section

/-! Scalar building blocks for the finite Hilbert model. -/
noncomputable section
namespace SCSUpdate.SharpModel.Scalar
open SCSUpdate.Lattice
open SCSUpdate.Lattice.Kernel
open Finset

abbrev Arr (Q : ℕ) := ZMod Q → ℝ
variable {Q H a n w A : ℕ} [NeZero Q]

/-- Difference of identity and the ordinary interval mean. -/
def ordinary (Q H : ℕ) [NeZero Q] : Op (ZMod Q) (ZMod Q) :=
  LinearMap.id - avg 1 (2*H)

/-- The alternating kernel before normalization. -/
def raw (Q H a : ℕ) [NeZero Q] : Arr Q :=
  (conv (2*H) ^ a) (Pi.single 0 1)

def κ (Q H a : ℕ) [NeZero Q] : Arr Q :=
  (raw Q H a 0)⁻¹ • raw Q H a

def convolve (k x : Arr Q) (z : ZMod Q) : ℝ := ∑ t, x t * k (z-t)

def χ (x : ZMod Q) : ℝ := (-1:ℝ) ^ x.valMinAbs

def modulated (x : Arr Q) : Dyadic.Vec Q :=
  WithLp.toLp 2 fun i : Fin Q => χ (i.val : ZMod Q) * x (i.val : ZMod Q)

/-- A plateau convolved repeatedly with the interval mean on [-w,w). -/
def profile (Q n a w : ℕ) [NeZero Q] : Arr Q :=
  (avg 1 w ^ a) (fun z => if z.valMinAbs.natAbs ≤ n-a*w then 1 else 0)

def D (a : ℕ) : ℝ := (4:ℝ)^(2*a+2)

structure KernelBounds (Q H a : ℕ) [NeZero Q] (k : Arr Q) : Prop where
  anchor : k 0 = 1
  even : ∀ t, k (-t) = k t
  sign : ∀ t, 0 ≤ χ t * k t
  support : ∀ t, k t ≠ 0 → t.valMinAbs.natAbs ≤ a*(2*H)
  small : (∑ t ∈ univ.erase 0, k t ^ 2) ≤ D a / H
  top : ∀ t, t ≠ 0 → |k t| ≤ D a / H
  bound : ∀ x, countNorm 2 (convolve k x) ≤ 3^a * countNorm 2 x
  compare : ∀ x, countNorm 2 (convolve k x - (ordinary Q H ^ a) x) ≤
    D a * (countNorm 2 (avg (-1) (2*H) x) + (H:ℝ)⁻¹ * countNorm 2 x)

structure ProfileBounds (Q n a w : ℕ) [NeZero Q] (b : Arr Q) : Prop where
  good : ∀ t, b t ∈ Set.Icc (0:ℝ) 1
  inner : ∀ t, t.valMinAbs.natAbs + 2*(a*w) ≤ n → b t = 1
  outer : ∀ t, n < t.valMinAbs.natAbs → b t = 0
  anchor : b 0 = 1
  step : ∀ t, |b (t+1) - b t| ≤ (w:ℝ)⁻¹

end SCSUpdate.SharpModel.Scalar
