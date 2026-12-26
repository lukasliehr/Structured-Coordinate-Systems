module

public import Lean_Code.Update.SharpModelChoice
public import Lean_Code.Update.SharpOrigin
public import Lean_Code.Update.SharpScalarPrepare
public import Lean_Code.Update.SharpScalarRecovery
public import Lean_Code.Update.SharpScalarReading

@[expose] public section

/-!
# Assembly of the finite near-isometric packet

Bound the noncentral energy by the product comparison. Then estimate the
central energy in the direction selected by the signed list. Finally restore
the three independent reflection bounds.
-/
noncomputable section
set_option autoImplicit false
open Matrix Finset
open scoped MatrixOrder Kronecker
namespace SCSUpdate.SharpModel.Config
open Form SCSUpdate.Lattice
variable {k n r Q : ℕ} [NeZero Q] {C : Config k n r Q}
  {m N A : ℕ} {u : Scalar.Arr Q} {ω γ η ε δ K L β : ℝ}

theorem size_of_small (hs : C.Small β) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (hr : (k : ℝ) / (2*n) ≤ ε) (hb : (C.B^2)⁻¹ ≤ ε) : C.Size ε := by
  refine ⟨he, he', hr, hb, ?_⟩
  have hh := tensor_mono_right (nonneg_one (I := Fin k)) (C.PU_upper hs)
  rwa [kronecker_smul, one_kronecker_one, kronecker_add] at hh

set_option maxHeartbeats 600000 in
theorem finite {ν : ℝ} (hm : 0 < m) (hω : 0 < ω) (hω' : ω ≤ 1/8)
    (hsmall : C.Small β) (hβ : β ≤ (ω/1000000000)^2)
    (hsize : C.Size ε) (heps : ε ≤ 1/(1000000*m^2*(r:ℝ)))
    (hδ : (2*K^2+24)*Real.sqrt δ ≤ ε) (hH : 1000*m*(r:ℝ) ≤ C.H)
    (hnum : 166*(2*K^2+24)*ε + 40*γ ≤ ω/32)
    (henv : fullConst L (1-C.q)⁻¹ C.B C.H r / C.T^2 ≤ ω/64)
    (hA : 0 < A) (ha : ∀ i ∈ C.scales, A ≤ 2^(i+1)) (hcost : 6*C.T^2/(A:ℝ) < η)
    (test : ∃ x, C.u x = 1 ∧ C.V x ≤ 1 + ω)
    (even : ∀ t, u (-t) = u t) (positive : ∀ t, 0 ≤ Scalar.χ t * u t)
    (support : ∀ t, u t ≠ 0 → t.valMinAbs.natAbs ≤ Q/8)
    (tail : Axis.tail (Axis.tensor (k:=k) u) < ν)
    {G R S : Readings (Fin (2*n))}
    (h : C.AxisData u (main G) K δ)
    (hr : C.Recovery (along (main G)) (along (main R)) (along (main S)) γ)
    (hc : C.Realizers (along (main G)) (along (main R)) (along (main S)) L) :
    ∃ B : Readings (Col k n r), Abstract u B C.V C.u C.sign ω η ν m := by
  have hg := hr.gbound (tensor_nonneg nonneg_one (main_nonneg R))
  have he := h.toExterior hsize hδ hg
  obtain ⟨B,hB,hcmp⟩ := hr.compare he hc hω hω' hnum henv hA ha hcost
  refine ⟨B, h.unit, even, positive, support, tail, hB, C.V_nonneg, C.V_definite, C.V_add,
    C.V_smul, C.center_bound, test, ?_, ?_, ?_, h.central_estimate hsize hδ hH hm heps,
    hcmp, h.total_estimate hsize hδ hm heps hω' hcmp⟩
  · exact C.label_bound hω hω' (by nlinarith [hsmall.p])
  · exact C.site_bound hω hω' hsmall.pos hβ hsmall.q hsmall.p hsmall.close hsmall.guard hsmall.labels
  · exact C.row_bound hω hω' hsmall.pos hβ hsmall.q hsmall.p hsmall.close hsmall.guard hsmall.labels

end SCSUpdate.SharpModel.Config
