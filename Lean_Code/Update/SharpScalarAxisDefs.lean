module

public import Lean_Code.Update.SharpModelConfig
public import Lean_Code.Update.SharpScalarAxes

@[expose] public section

/-! Quadratic forms for one signed convolution axis. -/
noncomputable section
namespace SCSUpdate.SharpModel.Config
open SCSUpdate.Lattice
open SCSUpdate.SharpModel.Dyadic
open Scalar (Arr convolve)
open Finset Matrix
open scoped MatrixOrder Kronecker
variable {k n r Q : ℕ} [NeZero Q]

def col (u : Arr Q) (i : Pair k n) (z : Fin k → ZMod Q) := Axis.tensor u (z - point Q i)
def outside (u : Arr Q) : Form (Pair k n) :=
  Form.gram fun i z => if z = 0 then 0 else col u i z
def zeroVec (u : Arr Q) (i : Pair k n) := col u i 0
def atZero (u : Arr Q) : Form (Pair k n) := vecMulVec (zeroVec u) (zeroVec u)
def zeroError (C : Config k n r Q) (u : Arr Q) : Form (Pair k n) :=
  vecMulVec (zeroVec u - C.lambda) (zeroVec u - C.lambda)

def axisBudget (C : Config k n r Q) := C.P + C.ρ • C.U + C.M

structure AxisData (C : Config k n r Q) (u : Arr Q) (G : Form (Fin (2*n))) (K δ : ℝ) : Prop where
  pos : 0 < δ
  small : δ ≤ 1
  unit : u 0 = 1
  tail : Axis.tail (Axis.tensor (k:=k) u) ≤ δ
  axes : ∀ x : Fin k → Arr Q, (∀ i, x i 0 = 0) →
    Axis.energy (Axis.synth u x - Axis.axes (Axis.rows u x)) ≤ δ * Axis.total x
  norm : ∀ x, countNorm 2 (convolve u x) ≤ K * countNorm 2 x
  gram : 0 ≤ G
  compare : ∀ v : Vec (2*n),
    |countNorm 2 (convolve u (Cycle.insertAt (Cycle.punctured Q n) v)) ^ 2 - Form.eval G v.ofLp| ≤
      δ * (‖v‖^2 + Form.eval C.Z₀ v.ofLp)
  profile : countNorm 2 (convolve u (Cycle.insertAt (Cycle.punctured Q n) C.b) +
    ((Real.sqrt (2*(n:ℝ)))⁻¹) • u)^2 * k ≤ δ*C.ρ
  gSmall : Form.eval G C.b.ofLp ≤ δ*C.ρ
  guard : 0 ≤ C.Z₀
  zSmall : Form.eval C.Z₀ C.b.ofLp ≤ δ*C.ρ
  center : C.Λ ≤ C.M

structure AxisResults (C : Config k n r Q) (u : Arr Q) (G : Form (Fin (2*n))) (K δ : ℝ) : Prop where
  origin : C.zeroError u ≤ (4*δ) • C.axisBudget
  upper : outside u ≤ (2*K^2+16) • C.axisBudget
  above : outside u - ((1:Form (Fin k)) ⊗ₖ G) ≤
    ((2*K^2+24)*Real.sqrt δ) • (C.axisBudget+C.Z)
  below : ((1:Form (Fin k)) ⊗ₖ G) - outside u ≤
    ((2*K^2+24)*Real.sqrt δ) • (C.axisBudget+C.Z)

end SCSUpdate.SharpModel.Config
