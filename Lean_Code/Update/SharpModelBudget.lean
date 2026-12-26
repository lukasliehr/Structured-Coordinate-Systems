module

public import Lean_Code.Update.SharpModelBasics
public import Lean_Code.Update.SharpScalarAxisDefs

@[expose] public section

/-!
# Comparing product errors against the model energy

The common budget retains both guard terms but discards the additional
directional penalty. The mixed term with P on the first site carries the
large factor B².
-/

noncomputable section
set_option autoImplicit false
open Finset Matrix
open scoped MatrixOrder Kronecker
namespace SCSUpdate.SharpModel.Config
open SCSUpdate.Lattice SCSUpdate.SharpModel.Dyadic Form

variable {k n r Q : ℕ} [NeZero Q] (C : Config k n r Q)
local notation "I" => Pair k n

def budget : Form (I × I) :=
  C.core + C.B^2 • (C.P ⊗ₖ C.M) + (C.M ⊗ₖ C.M) +
    ((C.Z ⊗ₖ (1 : Form I)) + ((1 : Form I) ⊗ₖ C.Z))

def light := C.P + C.ρ • C.U

theorem rho_pos : 0 < C.ρ := pow_pos C.qpos C.m
theorem rho_bound : C.ρ ≤ 1 := pow_le_one₀ C.qpos.le C.qhi.le

theorem axisBudget_nonneg : 0 ≤ C.axisBudget :=
  add_nonneg (add_nonneg C.P_nonneg (scale_nonneg C.rho_pos.le C.U_nonneg)) C.M_nonneg

theorem light_nonneg : 0 ≤ C.light :=
  add_nonneg C.P_nonneg (scale_nonneg C.rho_pos.le C.U_nonneg)

theorem light_le : C.light ≤ C.axisBudget := le_add_of_nonneg_right C.M_nonneg

theorem base_pos : 0 ≤ C.core :=
  add_nonneg (tensor_nonneg nonneg_one C.P_nonneg) (tensor_nonneg C.D_nonneg C.U_nonneg)

theorem mix_pos : 0 ≤ C.B^2 • (C.P ⊗ₖ C.M) :=
  scale_nonneg (sq_nonneg _) (tensor_nonneg C.P_nonneg C.M_nonneg)

theorem guards_pos : 0 ≤ (C.Z ⊗ₖ (1 : Form I)) + ((1 : Form I) ⊗ₖ C.Z) :=
  add_nonneg (tensor_nonneg C.Z_nonneg nonneg_one) (tensor_nonneg nonneg_one C.Z_nonneg)

theorem budget_nonneg : 0 ≤ C.budget :=
  add_nonneg (add_nonneg (add_nonneg C.base_pos C.mix_pos)
    (tensor_nonneg C.M_nonneg C.M_nonneg)) C.guards_pos

theorem core_le_budget : C.core ≤ C.budget := by
  exact ((le_add_of_nonneg_right C.mix_pos).trans
    (le_add_of_nonneg_right (tensor_nonneg C.M_nonneg C.M_nonneg))).trans
      (le_add_of_nonneg_right C.guards_pos)

theorem IP_le : (1 : Form I) ⊗ₖ C.P ≤ C.budget :=
  (le_add_of_nonneg_right (tensor_nonneg C.D_nonneg C.U_nonneg)).trans C.core_le_budget

theorem DU_le : C.D ⊗ₖ C.U ≤ C.budget :=
  (le_add_of_nonneg_left (tensor_nonneg nonneg_one C.P_nonneg)).trans C.core_le_budget

theorem PM_le : C.B^2 • (C.P ⊗ₖ C.M) ≤ C.budget := by
  exact ((le_add_of_nonneg_left C.base_pos).trans
    (le_add_of_nonneg_right (tensor_nonneg C.M_nonneg C.M_nonneg))).trans
      (le_add_of_nonneg_right C.guards_pos)

theorem MM_le : C.M ⊗ₖ C.M ≤ C.budget :=
  (le_add_of_nonneg_left (add_nonneg C.base_pos C.mix_pos)).trans (le_add_of_nonneg_right C.guards_pos)


theorem guard_le : (C.Z ⊗ₖ (1 : Form I)) + ((1 : Form I) ⊗ₖ C.Z) ≤ C.budget :=
  le_add_of_nonneg_left (add_nonneg (add_nonneg C.base_pos C.mix_pos)
    (tensor_nonneg C.M_nonneg C.M_nonneg))

theorem ZI_le : C.Z ⊗ₖ (1 : Form I) ≤ C.budget :=
  (le_add_of_nonneg_right (tensor_nonneg nonneg_one C.Z_nonneg)).trans C.guard_le

theorem IZ_le : (1 : Form I) ⊗ₖ C.Z ≤ C.budget :=
  (le_add_of_nonneg_left (tensor_nonneg C.Z_nonneg nonneg_one)).trans C.guard_le

theorem budget_le_total (hj : 0 ≤ C.J) :
    C.budget ⊗ₖ (1 : Form (Fin r)) ≤ C.total := by
  simp only [total, Config.W, guard, budget, add_kronecker, smul_kronecker, kronecker_add]
  exact add_le_add (add_le_add le_rfl (le_add_of_nonneg_right
    (tensor_nonneg (tensor_nonneg C.M_nonneg C.M_nonneg) (scale_nonneg (sq_nonneg _) hj)))) le_rfl

theorem D_floor : C.ρ • (1 : Form I) ≤ C.D := by
  have he : C.ρ • (1 : Form (Fin (2*n))) ≤ C.D₀ := by
    refine le_of_eval (Matrix.nonneg_iff_posSemidef.mp (scale_nonneg C.rho_pos.le nonneg_one)).1
      (Matrix.nonneg_iff_posSemidef.mp (Form.main_nonneg _)).1 ?_
    intro x
    rw [eval_smul, eval_one, C.eval_D₀]
    have h := Dyadic.W_lower (dvd_of_eq C.sites.symm) C.qpos.le C.qhi.le (WithLp.toLp 2 x)
    rw [PiLp.norm_sq_eq_of_L2] at h
    simpa only [Real.norm_eq_abs, sq_abs, ρ] using h
  have hh := tensor_mono_right (show (0:Form (Fin k)) ≤ 1 from nonneg_one) he
  rwa [kronecker_smul, one_kronecker_one] at hh


theorem M_upper : C.M ≤ ((k:ℝ)/(2*n)) • C.U := by
  have he : C.M₀ ≤ ((k:ℝ)/(2*n)) • (1 : Form (Fin k)) := by
    refine le_of_eval (Matrix.nonneg_iff_posSemidef.mp C.M₀_nonneg).1
      (Matrix.nonneg_iff_posSemidef.mp (scale_nonneg (by positivity) nonneg_one)).1 ?_
    intro x
    rw [eval_smul, eval_one, C.eval_M₀]
    have hp := C.ppos
    have hu := Dyadic.W_upper (dvd_of_eq C.labels.symm) C.plo.le (WithLp.toLp 2 x)
    refine (mul_le_mul_of_nonneg_left hu (by unfold σ; positivity)).trans_eq ?_
    rw [σ, ← mul_assoc, div_mul_cancel₀ _ (by positivity), PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs]
  have hh := tensor_mono_left he C.U₀_nonneg
  exact hh.trans_eq (smul_kronecker _ _ _)

/-- Elementary bounds used in all estimates on the two axes. -/
structure Size (ε : ℝ) : Prop where
  pos : 0 ≤ ε
  small : ε ≤ 1
  ratio : (k : ℝ) / (2*n) ≤ ε
  gain : (C.B^2)⁻¹ ≤ ε
  sum : C.P + C.U ≤ (2:ℝ) • (1 : Form I)


namespace Size
variable {C} {ε : ℝ} (h : C.Size ε)
include h

theorem P_le : C.P ≤ (2:ℝ) • (1 : Form I) :=
  (le_add_of_nonneg_right C.U_nonneg).trans h.sum

theorem U_le : C.U ≤ (2:ℝ) • (1 : Form I) :=
  (le_add_of_nonneg_left C.P_nonneg).trans h.sum

theorem M_le : C.M ≤ ε • C.U :=
  C.M_upper.trans (scalar_mono h.ratio C.U_nonneg)

theorem axis_le : C.axisBudget ≤ (4:ℝ) • (1 : Form I) := by
  have hU : C.ρ • C.U ≤ C.U := by
    simpa only [one_smul] using scalar_mono C.rho_bound C.U_nonneg
  have hM : C.M ≤ C.U := h.M_le.trans (by
    simpa only [one_smul] using scalar_mono h.small C.U_nonneg)
  exact (add_le_add ((add_le_add le_rfl hU).trans h.sum) (hM.trans h.U_le)).trans_eq (by
    rw [← add_smul]; norm_num)

theorem light_M : C.light ⊗ₖ C.M ≤ (3 * ε) • C.budget := by
  have hc : 0 < C.B := zero_lt_one.trans_le C.Bpos
  have hp : C.P ⊗ₖ C.M ≤ ε • C.budget := by
    have hu := scale_mono (by positivity : 0 ≤ (C.B^2)⁻¹) C.PM_le
    rw [inv_smul_smul₀ (by positivity : C.B^2 ≠ 0)] at hu
    exact hu.trans (scalar_mono h.gain C.budget_nonneg)
  have he : (C.ρ • C.U) ⊗ₖ C.M ≤ (2 * ε) • C.budget := by
    have hu := tensor_mono (scale_mono C.rho_pos.le h.U_le) h.M_le
      (scale_nonneg C.rho_pos.le C.U_nonneg) C.M_nonneg
    have hw := (tensor_mono_left C.D_floor C.U_nonneg).trans C.DU_le
    rw [smul_kronecker] at hw
    conv_rhs at hu => rw [smul_kronecker, smul_kronecker, kronecker_smul, smul_smul, smul_smul,
      show C.ρ * 2 * ε = 2 * ε * C.ρ by ring, ← smul_smul]
    exact hu.trans (scale_mono (mul_nonneg (by norm_num) h.pos) hw)
  rw [light, add_kronecker]
  exact (add_le_add hp he).trans_eq (by rw [← add_smul]; ring_nf)


theorem light_right : C.axisBudget ⊗ₖ C.light ≤ (8:ℝ) • C.budget := by
  have hp := tensor_mono_left h.axis_le C.P_nonneg
  rw [smul_kronecker] at hp
  have he := tensor_mono_left h.axis_le (scale_nonneg C.rho_pos.le C.U_nonneg)
  have hw := (tensor_mono_left C.D_floor C.U_nonneg).trans C.DU_le
  rw [smul_kronecker] at hw
  rw [smul_kronecker (4:ℝ), kronecker_smul C.ρ (1 : Form I) C.U] at he
  rw [light, kronecker_add]
  exact (add_le_add (hp.trans (scale_mono (by norm_num) C.IP_le))
    (he.trans (scale_mono (by norm_num) hw))).trans_eq (by rw [← add_smul]; norm_num)

theorem M_light : C.M ⊗ₖ C.light ≤ (4 * ε) • C.budget := by
  have hm := h.M_le.trans (scale_mono h.pos h.U_le)
  have hp := tensor_mono_left hm C.P_nonneg
  rw [smul_kronecker, smul_kronecker, smul_smul] at hp
  have he := tensor_mono_left hm (scale_nonneg C.rho_pos.le C.U_nonneg)
  have hw := (tensor_mono_left C.D_floor C.U_nonneg).trans C.DU_le
  rw [smul_kronecker] at hw
  conv_rhs at he => rw [smul_kronecker, smul_kronecker, kronecker_smul, smul_smul]
  rw [light, kronecker_add]
  have h2 := mul_nonneg h.pos (by norm_num : (0:ℝ) ≤ 2)
  exact (add_le_add (hp.trans (scale_mono h2 C.IP_le))
    (he.trans (scale_mono h2 hw))).trans_eq (by rw [← add_smul]; ring_nf)

theorem pair_le : C.axisBudget ⊗ₖ C.axisBudget ≤ (12 : ℝ) • C.budget := by
  have hh : C.axisBudget = C.light + C.M := rfl
  calc
    _ = C.axisBudget ⊗ₖ C.light + (C.light ⊗ₖ C.M + C.M ⊗ₖ C.M) := by
      conv_lhs => rhs; rw [hh]
      rw [kronecker_add, hh, add_kronecker C.light C.M C.M]
    _ ≤ (8:ℝ) • C.budget + ((3 * ε) • C.budget + C.budget) :=
      add_le_add h.light_right (add_le_add h.light_M C.MM_le)
    _ ≤ _ := by
      have hh := scalar_mono (by linarith [h.small] : 8 + (3*ε+1) ≤ 12) C.budget_nonneg
      rwa [add_smul, add_smul, one_smul] at hh


theorem guard_left : (C.axisBudget + C.Z) ⊗ₖ C.axisBudget ≤ (16 : ℝ) • C.budget := by
  have he := tensor_mono_right C.Z_nonneg h.axis_le
  rw [kronecker_smul] at he
  rw [add_kronecker]
  exact (add_le_add h.pair_le (he.trans (scale_mono (by norm_num) C.ZI_le))).trans_eq
    (by rw [← add_smul]; norm_num)

theorem guard_right : C.axisBudget ⊗ₖ (C.axisBudget + C.Z) ≤ (16 : ℝ) • C.budget := by
  have he := tensor_mono_left h.axis_le C.Z_nonneg
  rw [smul_kronecker] at he
  rw [kronecker_add]
  exact (add_le_add h.pair_le (he.trans (scale_mono (by norm_num) C.IZ_le))).trans_eq
    (by rw [← add_smul]; norm_num)

end Size

end SCSUpdate.SharpModel.Config
