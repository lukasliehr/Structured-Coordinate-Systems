module

public import Lean_Code.Update.SharpBank

@[expose] public section

/-! Energy in a product and on its punctured axes. -/
noncomputable section
open Finset
namespace SCSUpdate.SharpModel.Axis

variable {G : Type} [Fintype G] [DecidableEq G] [Zero G] {k : ℕ}

def energy (a : G → ℝ) := ∑ t, a t ^ 2
def tail (a : G → ℝ) := ∑ t ∈ univ.erase 0, a t ^ 2
def tensor (a : G → ℝ) (z : Fin k → G) := ∏ i, a (z i)
def arm (a : G → ℝ) (w : Fin k → G → ℝ) (i : Fin k) (z : Fin k → G) :=
  w i (z i) * ∏ j ∈ univ.erase i, a (z j)
def line (w : Fin k → G → ℝ) (i : Fin k) (z : Fin k → G) :=
  if (∀ j, j ≠ i → z j = 0) ∧ z i ≠ 0 then w i (z i) else 0
def axes (w : Fin k → G → ℝ) (z : Fin k → G) := ∑ i, line w i z
def total (w : Fin k → G → ℝ) := ∑ i, energy (w i)

section Add
variable {H : Type} [Fintype H] [AddCommGroup H]

def conv (a b : H → ℝ) (t : H) := ∑ u, b u * a (t - u)
def rows (a : H → ℝ) (x : Fin k → H → ℝ) := fun i => conv a (x i)
def synth (a : H → ℝ) (x : Fin k → H → ℝ) (z : Fin k → H) := ∑ i, arm a (rows a x) i z

end Add

/-- Dimension-independent estimate with squared norms. -/
def Uniform : Prop :=
  ∀ C ε : ℝ, 0 < C → 0 < ε → ∃ d : ℝ, 0 < d ∧
    ∀ (k Q : ℕ) [NeZero Q], 0 < k → ∀ a : ZMod Q → ℝ, a 0 = 1 →
    (k:ℝ) * tail a < d → (∀ b, energy (conv a b) ≤ C * energy b) →
    tail (tensor (k := k) a) ≤ ε ∧
    ∀ x : Fin k → ZMod Q → ℝ, (∀ i, x i 0 = 0) →
      energy (synth a x - axes (rows a x)) ≤ ε * total x

end SCSUpdate.SharpModel.Axis
