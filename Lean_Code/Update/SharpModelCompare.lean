module

public import Lean_Code.Update.SharpModelSignals
public import Lean_Code.Update.SharpScalarAxisObs

@[expose] public section

/-! The full two-site norm comparison after adjoining the auxiliary channels. -/
noncomputable section
set_option autoImplicit false
open Matrix Finset
open scoped MatrixOrder Kronecker
namespace SCSUpdate.SharpModel.Config
open Form SCSUpdate.Lattice
variable {k n r Q : ℕ} [NeZero Q] {C : Config k n r Q}
    {G R S : Form (Pair k n)} {K ε γ L ω η : ℝ} {u : Scalar.Arr Q}

theorem Recovery.compare_signals
    (h : C.Recovery G R S γ) (he : C.Exterior G (outside u) (atZero u) K ε)
    (x : Col k n r → ℝ) :
    |(∑ j, ∑ z ∈ univ.erase 0, (obs Q u x j z)^2) + eval (C.signalsFull G R S) x +
      eval C.guard x - C.V x ^ 2| ≤ (166 * K * ε + 40 * γ) * C.V x ^ 2 := by
  let X := outside (k:=k) (n:=n) u
  let Y := atZero (k:=k) (n:=n) u
  let F := X ⊗ₖ X + X ⊗ₖ Y + Y ⊗ₖ X
  let P := C.core + C.B^2 • (C.P ⊗ₖ C.M)
  let xl (l : Fin r) (z : Pair k n × Pair k n) := x (z,l)
  have heq : (∑ j, ∑ z ∈ univ.erase 0, (obs Q u x j z)^2) + eval (C.signalsFull G R S) x +
      eval C.guard x - C.V x ^ 2 =
      ∑ l, (eval F (xl l) + eval (C.signals G R S) (xl l) - eval P (xl l)) := by
    rw [obs_exterior, signalsFull, C.V_sq, total, Config.W, eval_add, eval_add,
      eval_add, eval_add]
    unfold P
    simp only [add_kronecker, eval_add, eval_smul, tensor_one,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, xl, F, X, Y]
    ring
  have hb : ∑ l, eval C.budget (xl l) ≤ C.V x ^ 2 := by
    rw [C.V_sq, ← tensor_one]
    exact eval_mono (C.budget_le_total C.J_nonneg) x
  have hp := he.hK
  have hε := he.pos
  have hγ := h.pos
  rw [heq]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (fun l _ => h.full he (xl l))).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hb (by positivity)


theorem Recovery.compare (h : C.Recovery G R S γ)
    (he : C.Exterior G (outside u) (atZero u) K ε)
    (hr : C.Realizers G R S L)
    (hω : 0 < ω) (hω' : ω ≤ 1/8) (hnum : 166*K*ε + 40*γ ≤ ω/32)
    (henv : fullConst L (1-C.q)⁻¹ C.B C.H r / C.T^2 ≤ ω/64)
    {A : ℕ} (hA : 0 < A) (ha : ∀ i ∈ C.scales, A ≤ 2^(i+1)) (hcost : 6*C.T^2/(A:ℝ) < η) :
    ∃ B : Readings (Col k n r), B.cost 2 ^ 2 < η ∧
      ∀ x, |(∑ j, ∑ z ∈ univ.erase 0, (obs Q u x j z)^2) + Read.form (Read.A B) x / 2 +
          Read.form (Read.E B) (maskPair Q * x) - C.V x ^ 2| ≤ ω / 16 * C.V x ^ 2 := by
  obtain ⟨B,hB,hv⟩ := C.attach_guard (by positivity : 0 ≤ ω/64) (by linarith)
    (hr.full.mono (scalar_mono henv C.guard_nonneg)) hA ha
  refine ⟨B, hB.trans_lt hcost, ?_⟩
  intro x
  have hh := (h.compare_signals he x).trans (mul_le_mul_of_nonneg_right hnum (sq_nonneg _))
  have hy := hv x
  apply abs_le.mpr
  constructor <;> linarith [(abs_le.mp hh).1, (abs_le.mp hh).2, (abs_le.mp hy).1, (abs_le.mp hy).2]

end SCSUpdate.SharpModel.Config
