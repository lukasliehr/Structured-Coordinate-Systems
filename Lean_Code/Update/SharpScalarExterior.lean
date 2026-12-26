module

public import Lean_Code.Update.SharpScalarRecovery
public import Lean_Code.Update.SharpScalarReading

@[expose] public section

/-! Package the one-axis bounds for the comparison of the two-axis model. -/
noncomputable section
namespace SCSUpdate.SharpModel.Config
open Form Matrix Finset
open scoped MatrixOrder Kronecker
variable {k n r Q : ℕ} [NeZero Q] {C : Config k n r Q}
  {u : Scalar.Arr Q} {G : Form (Fin (2*n))} {δ K ε γ : ℝ} {R S : Form (Pair k n)}

theorem AxisData.origin_upper (h : C.AxisData u G K δ) :
    atZero u ≤ (2:ℝ) • C.M + (8*δ) • C.axisBudget := by
  apply Form.le_of_eval (Form.hermitian_of_nonneg (atZero_nonneg u))
    (Form.hermitian_of_nonneg (add_nonneg (scale_nonneg (by norm_num) C.M_nonneg)
      (scale_nonneg (mul_nonneg (by norm_num) h.pos.le) C.axisBudget_nonneg)))
  intro x
  have hh := h.origin x
  rw [eval_orig_error,axis_origin] at hh
  have hl := eval_mono h.center x
  rw [eval_lambda] at hl
  rw [atZero,Form.eval_rank_one,Form.eval_add,Form.eval_smul,Form.eval_smul]
  nlinarith [sq_nonneg ((∑ i, x i * zeroVec u i) - 2*∑ i, x i * C.lambda i)]

theorem Recovery.size_bound {X : Form (Pair k n)} (hr : C.Recovery X R S γ) :
    C.P + C.U ≤ (2:ℝ) • (1 : Form (Pair k n)) := by
  have hh := sub_le_iff_le_add.mp hr.profile.1
  apply hh.trans
  rw [two_smul ℝ]
  have hb := scalar_mono hr.small (nonneg_one (I := Pair k n))
  rw [one_smul] at hb
  exact add_le_add hb le_rfl

theorem Recovery.light_bound {X : Form (Pair k n)} (hr : C.Recovery X R S γ)
    (hR : 0 ≤ R) : X ≤ (2:ℝ) • C.light := by
  apply (le_add_of_nonneg_right hR).trans
  apply (sub_le_iff_le_add.mp hr.bands.1).trans
  rw [two_smul ℝ]
  exact add_le_add (by simpa only [one_smul] using scalar_mono hr.small C.light_nonneg)
    (le_add_of_nonneg_right (scale_nonneg C.rho_pos.le C.U_nonneg))

theorem AxisData.exterior (h : C.AxisData u G K δ)
    (hr : C.Recovery ((1:Form (Fin k)) ⊗ₖ G) R S γ)
    (hR : 0 ≤ R) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (hratio : (k : ℝ)/(2*n) ≤ ε)
    (hgain : (C.B^2)⁻¹ ≤ ε) (hx : (2*K^2+24)*Real.sqrt δ ≤ ε) :
    C.Exterior ((1:Form (Fin k)) ⊗ₖ G) (outside u) (atZero u) (2*K^2+16) ε := by
  have hh : 8*δ ≤ ε := by
    have hu : δ ≤ Real.sqrt δ := by
      apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
      rw [Real.sq_sqrt h.pos.le,pow_two]
      exact mul_le_of_le_one_left h.pos.le h.small
    nlinarith [h.pos, mul_nonneg (sq_nonneg K) (Real.sqrt_nonneg δ)]
  have he := scalar_mono hx (add_nonneg C.axisBudget_nonneg C.Z_nonneg)
  exact ⟨⟨hε,hε₁,hratio,hgain,hr.size_bound⟩,by nlinarith [sq_nonneg K],
    tensor_nonneg nonneg_one h.gram,outside_nonneg u,atZero_nonneg u,
    (hr.light_bound hR).trans (scalar_mono (by nlinarith [sq_nonneg K]) C.light_nonneg),
    h.results.upper,h.origin_upper.trans (add_le_add le_rfl
      (scalar_mono hh C.axisBudget_nonneg)),h.results.above.trans he,h.results.below.trans he⟩

end SCSUpdate.SharpModel.Config

namespace SCSUpdate.SharpModel.Config
open SCSUpdate.Lattice
variable {k n r Q s a w A : ℕ} [NeZero Q] {C : Config k n r Q}
  {H : ℕ → ℕ} {ε : ℝ}

theorem AxisSetup.coarse_upper (h : C.AxisSetup H s a w A ε) {R : Readings (Fin (2*n))}
    (hR : ∀ x : Dyadic.Vec (2*n), Read.form (Read.E R) x.ofLp ≤ 3 * ‖Dyadic.C A x‖^2)
    (x : Dyadic.Vec (2*n)) : Read.form (Read.E R) x.ofLp ≤ 3 * ‖x‖^2 := by
  let V := Dyadic.averages 1 (2*n) (fun _ => A) (fun _ _ => h.hA)
    (fun _ _ => dvd_mul_of_dvd_right h.divides 2) (fun _ _ _ _ => dvd_refl _)
  exact (hR x).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (V.contraction (Nat.lt_succ_self 0) x) 2) (by norm_num))

end SCSUpdate.SharpModel.Config
