module

public import Lean_Code.Update.SharpScalarDamping

@[expose] public section

/-! Simultaneous one-axis data for the mean kernel. -/
noncomputable section
namespace SCSUpdate.SharpModel.Config
open SCSUpdate.Lattice
open SCSUpdate.SharpModel.Dyadic
open Finset Matrix
open scoped MatrixOrder Kronecker

theorem axis_tolerance (a : ℕ) {δ η : ℝ} (hd : 0 < δ) (hd1 : δ ≤ 1) (hη : 0 < η) :
    ∃ T₀ > (0:ℝ), ∃ ε₀ > (0:ℝ), ∀ {k n r Q : ℕ} [NeZero Q]
    (C : Config k n r Q) {H : ℕ → ℕ} {s w A : ℕ} {ε : ℝ},
    T₀ ≤ C.T → ε ≤ ε₀ → 100*C.T^2*ε ≤ δ → C.AxisSetup H s a w A ε →
    ∀ G : Form (Fin (2*n)), 0 ≤ G →
      (∀ x : Vec (2*n), Form.eval G x.ofLp =
        countNorm 2 (Cycle.high s a H (Cycle.insertAt (Cycle.punctured Q n) x)) ^ 2) →
    let u := Cycle.κmean Q a s H
    C.AxisData u G (3^a) δ ∧ (∀ t, u (-t) = u t) ∧ (∀ t, 0 ≤ Scalar.χ t * u t) ∧
      (∀ t, u t ≠ 0 → t.valMinAbs.natAbs ≤ Q/8) ∧ Axis.tail (Axis.tensor (k:=k) u) < η := by
  obtain ⟨d,hD,haxis⟩ := Axis.uniform ((3^a)^2) (min δ (η/2)) (by positivity)
    (lt_min hd (by positivity))
  have hs := surcharge_pos a
  have he := expense_pos a
  have hk : 0 < Scalar.D a := by unfold Scalar.D; positivity
  let T₀ := 2 * surcharge a / δ
  let ε₀ := min ((d/2)/Scalar.D a)
    (min (δ/(4*surcharge a)) (δ/(2*(expense a+4^a))))
  refine ⟨T₀,by unfold T₀; positivity,ε₀,by unfold ε₀; positivity,?_⟩
  intro k n r Q inst C H s w A ε hT hε hZ h G hG hhigh u
  obtain ⟨hd',he₀⟩ := le_min_iff.mp hε
  obtain ⟨ht',he'⟩ := le_min_iff.mp he₀
  have hsmall : (k : ℝ) * Axis.tail u < d := by
    refine h.tail.trans_lt ?_
    rw [mul_comm]
    exact ((le_div_iff₀ hk).mp hd').trans_lt (half_lt_self hD)
  obtain ⟨htail,hh⟩ := haxis k Q C.hk u h.unit hsmall h.energy
  have ha := (le_min_iff.mp htail).1
  have hh' : 2*(expense a+4^a)*ε ≤ δ := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp he'
  have hu : expense a*ε ≤ δ := by
    apply le_trans _ hh'
    apply mul_le_mul_of_nonneg_right _ h.positive.le
    linarith [show 0 ≤ (4:ℝ)^a by positivity]
  refine ⟨⟨hd,hd1,h.unit,ha,?_,h.norm,hG,?_,?_,?_,C.Z₀_nonneg,h.guard_bound hZ,h.center⟩,
    h.even,h.sign,h.support,((le_min_iff.mp htail).2.trans_lt (half_lt_self hη))⟩
  · intro x hx
    exact (hh x hx).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Axis.total_pos _))
  · intro x
    rw [hhigh]
    have h₁ : 2*surcharge a ≤ δ*C.T := by
      rw [mul_comm δ]
      exact (div_le_iff₀ hd).mp hT
    have h₂ : 4*surcharge a*ε ≤ δ := by
      rw [mul_comm];exact (le_div_iff₀ (by positivity)).mp ht'
    exact h.compare h₁ h₂ x
  · exact h.profile_error.trans (mul_le_mul_of_nonneg_right hu C.rho_pos.le)
  · rw [hhigh]
    exact h.high_error.trans (mul_le_mul_of_nonneg_right hh' C.rho_pos.le)

end SCSUpdate.SharpModel.Config
