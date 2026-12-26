module

public import Lean_Code.Update.SharpScalarRecoverBase

@[expose] public section

/-! Reconstruction in squared norm from the high-pass filter and the coarse
and fine profile-annihilating channels. -/
noncomputable section
namespace SCSUpdate.SharpModel.Config
open SCSUpdate.Lattice
open SCSUpdate.SharpModel.Dyadic
open Finset Matrix
open scoped MatrixOrder Kronecker Topology InnerProductSpace
variable {k n r Q s a w A : ℕ} [NeZero Q] {δ ε t γ : ℝ} {H : ℕ → ℕ}

namespace Recover

theorem residual_estimate {C : Config k n r Q} {G : Form (Fin (2*n))}
    (h : C.AxisSetup H s a w A ε) (ht : Loss γ t)
    {d : ℝ} (hd : 0 < d)
    (hs : 2 * Real.sqrt ((2^a+2)^2/(s:ℝ) + (2^a+2)*Cycle.modulus a d) ≤ t)
    (hdiv : ∀ i<s, H i ∣ n) (hnested : ∀ i j, i ≤ j → j < s → H i ∣ H j)
    (hgap : ∀ i j, i < j → j < s → 2*H i ≤ H j ∧ (H i:ℝ)/H j ≤ d)
    (hg : ∀ x : Vec (2*n), Form.eval G x.ofLp =
        countNorm 2 (Cycle.high s a H (Cycle.insertAt (Cycle.punctured Q n) x)) ^ 2)
    {Rc : Readings (Fin (2*n))}
    (hc : Scalar.Captures C.b A t
      (fun x => ∑ i ∈ range s, theta s i * ‖Dyadic.C (H i) x‖^2) Rc)
    (x : Vec (2*n)) (hx : (∑ i, x i) = 0) :
    |Form.eval (G + Form.main Rc) x.ofLp - ‖x‖^2| ≤ 4*t*‖x‖^2 := by
  let V := averages s (2*n) H (fun i hi => (h.scale i hi).1)
    (fun i hi => dvd_mul_of_dvd_right (hdiv i hi) 2) hnested
  let y := Cycle.high s a H (Cycle.insertAt (Cycle.punctured Q n) x)
  have hdivQ : ∀ i<s, H i ∣ Q := by
    intro i hi
    rw [C.period]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (hdiv i hi) 2) 16
  let z := Cycle.insertAt (Cycle.punctured Q n) (V.V x)
  have he : countNorm 2 (y-z) ≤ t * ‖x‖ :=
    (Cycle.compare_high V (fun _ _ _ => rfl) C.axis_period h.ha h.hs hd.le
      (fun i hi => (h.scale i hi).1) hdiv
      hdivQ hgap x).trans
      (mul_le_mul_of_nonneg_right hs (norm_nonneg _))
  have hz : countNorm 2 z = ‖V.V x‖ := Cycle.insert_norm (Cycle.punctured_inj C.axis_period) _
  have hdiff : |countNorm 2 y-‖V.V x‖| ≤ t * ‖x‖ := by
    rw [← hz,← Cycle.vec_norm,← Cycle.vec_norm]
    have hh := abs_norm_sub_norm_le (Cycle.vec y) (Cycle.vec z)
    rw [← Cycle.vec_sub,Cycle.vec_norm (y-z)] at hh
    exact hh.trans he
  have hadd : countNorm 2 y + ‖V.V x‖ ≤ 3 * ‖x‖ := by
    nlinarith [V.V_bound x,(abs_le.mp hdiff).2,ht.small,norm_nonneg x]
  have hG : |Form.eval G x.ofLp - ‖V.V x‖^2| ≤ 3*t*‖x‖^2 := by
    rw [hg]
    change |countNorm 2 y ^ 2 - _| ≤ _
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (countNorm_nonneg _ _) (norm_nonneg _))]
    exact (mul_le_mul hadd hdiff (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hv : ‖V.V x‖^2 + (∑ i ∈ range s, theta s i * ‖Dyadic.C (H i) x‖^2) = ‖x‖^2 :=
    V.energy x
  have hR : |Form.eval (Form.main Rc) x.ofLp -
      (∑ i ∈ range s, theta s i * ‖Dyadic.C (H i) x‖^2)| ≤ t*‖x‖^2 := hc.estimate x hx
  rw [Form.eval_add]
  exact abs_le.mpr ⟨by linarith [(abs_le.mp hG).1,(abs_le.mp hR).1],
    by linarith [(abs_le.mp hG).2,(abs_le.mp hR).2]⟩

theorem lift {C : Config k n r Q} {G : Form (Fin (2*n))}
    (ht : Loss γ t) (hγ : 0 < γ) (hG : 0 ≤ G)
    (hres : ∀ x : Vec (2*n), (∑ i, x i) = 0 →
      |Form.eval G x.ofLp - ‖x‖^2| ≤ 4*t*‖x‖^2)
    {b : ℝ} (hb : 0 ≤ b) (hsmall : Form.eval G C.b.ofLp ≤ t*b) :
    Nearby ((1:Form (Fin k)) ⊗ₖ G) C.P (γ • (C.P + b • C.U)) := by
  apply near_of_bound (Form.tensor_nonneg Form.nonneg_one hG) C.P_nonneg
    (Form.scale_nonneg hγ.le (add_nonneg C.P_nonneg (Form.scale_nonneg hb C.U_nonneg)))
  intro x
  rw [Form.one_tensor,Form.eval_smul,Form.eval_add,Form.eval_smul,C.eval_U,P,Form.one_tensor,
    ← sum_sub_distrib,mul_sum,← sum_add_distrib,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun i _ => ?_
  let y := fun j => x (i,j)
  apply comparison hG (x := y) (y := C.R y)
    (Form.eval_nonneg C.P₀_nonneg y) (mul_nonneg hb (sq_nonneg _)) ht
  · have hh := hres (WithLp.toLp 2 (C.R y)) (residual_zero C y)
    rw [residual_norm] at hh
    exact hh
  · rw [remainder,Form.eval_scaled_vector]
    exact (mul_le_mul_of_nonneg_left hsmall (sq_nonneg _)).trans_eq (by unfold y; ring)

end Recover


theorem recovery_tolerance {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
  ∃ t > (0:ℝ), ∀ a : ℕ, 0 < a → ∃ s₀ > (0:ℕ), ∃ d₀ > (0:ℝ),
    ∀ {k n r Q : ℕ} [NeZero Q] (C : Config k n r Q) {s w A : ℕ} {ε : ℝ}, s₀ ≤ s →
    ∀ H : ℕ → ℕ, C.AxisSetup H s a w A ε →
    (∀ i<s, H i ∣ n) → (∀ i<s, A ∣ H i) →
    (∀ i<s, 16*(2*a*w+H i) ≤ 2*n) →
    (∀ i<s, 40*(2*(a:ℝ)*w+H i)/(2*n) ≤ t) →
    (∀ i j, i ≤ j → j < s → H i ∣ H j) →
    (∀ i j, i < j → j < s → 2*H i ≤ H j ∧ (H i:ℝ)/H j ≤ d₀) →
    ‖C.b - Scalar.level n‖ ≤ t →
    ∀ G : Form (Fin (2*n)), 0 ≤ G →
      (∀ x : Vec (2*n), Form.eval G x.ofLp =
        countNorm 2 (Cycle.high s a H (Cycle.insertAt (Cycle.punctured Q n) x)) ^ 2) →
    Form.eval G C.b.ofLp ≤ t*C.ρ →
    ∃ Rc Ro : Readings (Fin (2*n)),
    C.Recovery ((1:Form (Fin k)) ⊗ₖ G)
      ((1:Form (Fin k)) ⊗ₖ Form.main Rc)
      ((1:Form (Fin k)) ⊗ₖ Form.main Ro) γ ∧
    (∀ x:Vec (2*n), Read.form (Read.E Rc) x.ofLp ≤ 3 * ‖Dyadic.C A x‖^2) ∧
    (∀ x:Vec (2*n), Read.form (Read.E Ro) x.ofLp ≤ 3 * ‖x‖^2) ∧
    Rc.cost 2 ^ 2 ≤ 1 / (A : ℝ) ∧ Ro.cost 2 ^ 2 ≤ 1 := by
  obtain ⟨t,ht⟩ := Recover.loss_exists hγ
  refine ⟨t,ht.pos,?_⟩
  intro a _
  obtain ⟨s₀,hs,d₀,hd,hsize⟩ := Recover.scale_exists a ht.pos
  refine ⟨s₀,hs,d₀,hd,?_⟩
  intro k n r Q inst C s w A ε hss H h hdiv hA hl ha hn hgap hclose G hG hhigh hsmall
  obtain ⟨Rc,Ro,hc,ho⟩ := Scalar.aggregates h.profile C.axis_period H h.hs h.hA
    (fun i hi => (h.scale i hi).1) hdiv hA hl ha
  rw [← h.shape] at hc ho
  refine ⟨Rc,Ro,?_,hc.coarse,ho.upperEnv,hc.cost,by simpa using ho.cost⟩
  constructor
  · exact hγ.le
  · exact hγ1
  · exact add_nonneg (Form.tensor_nonneg Form.nonneg_one hG)
      (Form.tensor_nonneg Form.nonneg_one (Form.main_nonneg _))
  · have hh := Recover.residual_estimate h ht hd (hsize s hss) hdiv hn hgap hhigh hc
    have hu : Form.eval (G + Form.main Rc) C.b.ofLp ≤ t*C.ρ := by
      rw [Form.eval_add, show Form.eval (Form.main Rc) C.b.ofLp = 0 from hc.kill,add_zero]
      exact hsmall
    have hw := Recover.lift ht hγ (add_nonneg hG (Form.main_nonneg Rc)) hh C.rho_pos.le hu
    rw [Matrix.kronecker_add] at hw
    exact hw
  · have hh (x : Vec (2*n)) (hx : (∑ i, x i) = 0) :
        |Form.eval (Form.main Ro) x.ofLp - ‖x‖^2| ≤ 4*t*‖x‖^2 :=
      (ho.estimate x hx).trans (mul_le_mul_of_nonneg_right (by linarith [ht.pos]) (sq_nonneg _))
    have hu : Form.eval (Form.main Ro) C.b.ofLp ≤ t*0 := by
      rw [show Form.eval (Form.main Ro) C.b.ofLp = 0 from ho.kill,mul_zero]
    simpa only [zero_smul,add_zero] using
      Recover.lift ht hγ (Form.main_nonneg Ro) hh le_rfl hu
  · exact Recover.profile C ht hγ hclose

end SCSUpdate.SharpModel.Config
