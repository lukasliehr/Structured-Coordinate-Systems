module

public import Lean_Code.Update.SharpWrapDefs
public import Lean_Code.Update.SharpModelForms
public import Lean_Code.Update.SharpModelModulation

@[expose] public section

/-! Quadratic forms for one label and site, and for the full array. -/
noncomputable section
set_option autoImplicit false
open Finset Matrix
open scoped MatrixOrder Kronecker
namespace SCSUpdate.SharpModel
open SCSUpdate.Lattice SCSUpdate.SharpModel.Dyadic

structure Config (k n r Q : ℕ) [NeZero Q] where
  hn : 0 < n
  hk : 0 < k
  hr : 0 < r
  period : Q = 16 * (2*n)
  m : ℕ
  d : ℕ
  m2 : 2 ≤ m
  sites : 2*n = 2^m
  labels : k = 2^d
  q : ℝ
  p : ℝ
  qlo : 8/9 ≤ q
  qhi : q < 1
  plo : 1 < p
  phi : p ≤ 9/8
  sign : Fin r → ℝ
  signs : ∀ i, sign i = 1 ∨ sign i = -1
  b : Vec (2*n)
  norm_b : ‖b‖ ≤ 1
  bsum : 0 < ∑ i, b i
  scales : Finset ℕ
  nonempty : scales.Nonempty
  subset : scales ⊆ range m
  B : ℝ
  H : ℝ
  T : ℝ
  Bpos : 1 ≤ B
  Hpos : 1 ≤ H
  Tpos : 1 ≤ T

namespace Config
variable {k n r Q : ℕ} [NeZero Q] (C : Config k n r Q)

theorem qpos : 0 < C.q := lt_of_lt_of_le (by norm_num) C.qlo
theorem ppos : 0 < C.p := zero_lt_one.trans C.plo

def ρ := C.q^C.m
def σ := ((k : ℝ) / (2*n)) / C.p^C.d
def a := (∑ i, C.b i)⁻¹
def μ (x : Fin (2*n) → ℝ) := C.a * ∑ i, x i
def R (x : Fin (2*n) → ℝ) (i : Fin (2*n)) := x i - C.μ x * C.b i

def P₀ : Form (Fin (2*n)) := Form.gram fun i j => (if i = j then 1 else 0) - C.a * C.b j
def U₀ : Form (Fin (2*n)) := Matrix.of fun _ _ => C.a^2
def D₀ := Form.main (Read.haar (2*n) C.m C.qpos.le)
def M₀ := C.σ • Form.main (Read.haar k C.d C.ppos.le)
def Z₀ : Form (Fin (2*n)) := (C.T^2 / C.scales.card) •
  ∑ j ∈ C.scales, Matrix.of (fun i l =>
    Scalar.mask Q n i * Scalar.mask Q n l * Read.matrix (2^(j+1)) i l)

def P : Form (Pair k n) := (1 : Form (Fin k)) ⊗ₖ C.P₀
def U : Form (Pair k n) := (1 : Form (Fin k)) ⊗ₖ C.U₀
def D : Form (Pair k n) := (1 : Form (Fin k)) ⊗ₖ C.D₀
def M : Form (Pair k n) := C.M₀ ⊗ₖ C.U₀
def Z : Form (Pair k n) := (1 : Form (Fin k)) ⊗ₖ C.Z₀

def lambda (_ : Pair k n) : ℝ := -(Real.sqrt (2*(n:ℝ)))⁻¹ * C.a
def Λ : Form (Pair k n) := vecMulVec C.lambda C.lambda
def center (x : Col k n r → ℝ) (l : Fin r) :=
  ∑ i : Pair k n, ∑ j : Pair k n, (x ((i,j),l) * C.lambda i) * C.lambda j

def direction (i : Fin r) := (Real.sqrt r)⁻¹ * C.sign i
def J : Form (Fin r) := 1 - vecMulVec C.direction C.direction

def core : Form (Pair k n × Pair k n) :=
  ((1 : Form (Pair k n)) ⊗ₖ C.P) + (C.D ⊗ₖ C.U)

def W : Form (Col k n r) :=
  (C.core ⊗ₖ (1 : Form (Fin r))) +
  C.B^2 • ((C.P ⊗ₖ C.M) ⊗ₖ (1 : Form (Fin r))) +
  ((C.M ⊗ₖ C.M) ⊗ₖ ((1 : Form (Fin r)) + C.H^2 • C.J))

def guard : Form (Col k n r) :=
  ((C.Z ⊗ₖ (1 : Form (Pair k n))) + ((1 : Form (Pair k n)) ⊗ₖ C.Z)) ⊗ₖ (1 : Form (Fin r))

def total : Form (Col k n r) := C.W + C.guard
def V (x : Col k n r → ℝ) := Real.sqrt (Form.eval C.total x)

end Config
end SCSUpdate.SharpModel
