module

public import Lean_Code.Update.SharpModelEnv
public import Lean_Code.Update.SharpPenalty

@[expose] public section

/-!
# Realizing all auxiliary channels

Every tensor product contains an averaged coordinate with envelope bounded
by a guard. This yields a uniform bound after scaling the guards.
-/

noncomputable section
set_option autoImplicit false
open Matrix Finset
open scoped MatrixOrder Kronecker
namespace SCSUpdate.SharpModel.Config
open Form SCSUpdate.Lattice
variable {k n r Q : ℕ} [NeZero Q] (C : Config k n r Q)

def mx₂ (Q k n : ℕ) (u : Pair k n × Pair k n) :=
  mx Q k n u.1 * mx Q k n u.2

def zsum := (C.Z ⊗ₖ (1 : Form (Pair k n))) + ((1 : Form (Pair k n)) ⊗ₖ C.Z)

theorem zsum_left : C.Z ⊗ₖ (1 : Form (Pair k n)) ≤ C.zsum :=
  le_add_of_nonneg_right (tensor_nonneg nonneg_one C.Z_nonneg)
theorem zsum_right : (1 : Form (Pair k n)) ⊗ₖ C.Z ≤ C.zsum :=
  le_add_of_nonneg_left (tensor_nonneg C.Z_nonneg nonneg_one)

theorem masked_left {G F : Form (Pair k n)} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hG : Has (mx Q k n) G (a • C.Z))
    (hF : Has (mx Q k n) F (b • (1 : Form (Pair k n)))) :
    Has (mx₂ Q k n) (G ⊗ₖ F) ((a*b) • C.zsum) := by
  apply (hG.tensor hF).mono
  rw [smul_kronecker, kronecker_smul, smul_smul]
  exact scale_mono (mul_nonneg ha hb) C.zsum_left

theorem masked_right {G F : Form (Pair k n)} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hG : Has (mx Q k n) G (a • (1 : Form (Pair k n))))
    (hF : Has (mx Q k n) F (b • C.Z)) :
    Has (mx₂ Q k n) (G ⊗ₖ F) ((a*b) • C.zsum) := by
  apply (hG.tensor hF).mono
  rw [smul_kronecker, kronecker_smul, smul_smul]
  exact scale_mono (mul_nonneg ha hb) C.zsum_right

def mainConst (G D B : ℝ) : ℝ := 6*G + 9 + 6 + 2*D + 6*B^2

structure Realizers (G R S : Form (Pair k n)) (K : ℝ) : Prop where
  pos : 0 ≤ K
  high : Has (mx Q k n) G (K • (1 : Form (Pair k n)))
  coarse : Has (mx Q k n) R ((3/C.T^2) • C.Z)
  coarse₂ : Has (mx Q k n) R ((3:ℝ) • (1 : Form (Pair k n)))
  direct : Has (mx Q k n) S ((3:ℝ) • (1 : Form (Pair k n)))
  mean : Has (mx Q k n) C.U ((2/C.T^2) • C.Z)
  labels : Has (mx Q k n) C.M ((2/C.T^2) • C.Z)
  label₂ : Has (mx Q k n) C.M ((2:ℝ) • (1 : Form (Pair k n)))

def signalsFull (G R S : Form (Pair k n)) : Form (Col k n r) :=
  C.signals G R S ⊗ₖ (1 : Form (Fin r)) +
    (C.M ⊗ₖ C.M) ⊗ₖ ((1 : Form (Fin r)) + C.H^2 • C.J)


def fullConst (G D B H : ℝ) (r : ℕ) :=
  mainConst G D B + 4*(1+H^2*(r:ℝ)^2)

namespace Realizers
variable {C} {G R S : Form (Pair k n)} {K : ℝ} (h : C.Realizers G R S K)
include h

theorem signal :
    Has (mx₂ Q k n) (C.signals G R S)
      ((mainConst K (1-C.q)⁻¹ C.B / C.T^2) • C.zsum) := by
  have hh := C.masked_right h.pos (by positivity : 0 ≤ 3/C.T^2) h.high h.coarse
  have hl := C.masked_left (by positivity : 0 ≤ 3/C.T^2) h.pos h.coarse h.high
  have hc := C.masked_left (by positivity : 0 ≤ 3/C.T^2) (by norm_num : (0:ℝ) ≤ 3)
    h.coarse h.coarse₂
  have hm := C.masked_left (by positivity : 0 ≤ 2/C.T^2) (by norm_num : (0:ℝ) ≤ 3)
    h.mean h.direct
  have hd := C.masked_right (inv_nonneg.mpr (sub_nonneg.mpr C.qhi.le))
    (by positivity : 0 ≤ 2/C.T^2) C.HaarD h.mean
  have hb := (C.masked_right (by norm_num : (0:ℝ) ≤ 3)
    (by positivity : 0 ≤ 2/C.T^2) h.direct h.labels).scale (sq_nonneg C.B)
  apply (((((hh.add hl).add hc).add hm).add hd).add hb).mono
  apply le_of_eq
  simp only [smul_smul, ← add_smul, mainConst]
  ring_nf

theorem full :
    Has (maskPair Q) (C.signalsFull G R S)
      ((fullConst K (1-C.q)⁻¹ C.B C.H r / C.T^2) • C.guard) := by
  have h₁ := h.signal.tensor (Has.unit r (σ := fun _ => 1) (fun _ => abs_one))
  have h₂ := (C.masked_left (by positivity : 0 ≤ 2/C.T^2) (by norm_num : (0:ℝ) ≤ 2)
    h.labels h.label₂).tensor C.penalty_channel
  have h₃ := h₁.add h₂
  simp only [mul_one] at h₃
  apply h₃.mono
  apply le_of_eq
  simp only [smul_kronecker, kronecker_smul, smul_smul, ← add_smul, fullConst, guard, zsum]
  ring_nf

end Realizers


def along (G : Form (Fin (2*n))) : Form (Pair k n) := (1 : Form (Fin k)) ⊗ₖ G

theorem signal_readings {A : ℕ} (hA : C.Coarsest A)
    (hs : C.P + C.U ≤ (2:ℝ) • (1 : Form (Pair k n)))
    (hsm : (k:ℝ)/(2*n) ≤ (C.p - 1)/2)
    (G R S : Readings (Fin (2*n))) {K : ℝ} (hK : 0 ≤ K)
    (hg : ∀ v : Dyadic.Vec (2*n), Read.form (Read.E G) v.ofLp ≤ K * ‖v‖^2)
    (hr : ∀ v : Dyadic.Vec (2*n), Read.form (Read.E R) v.ofLp ≤ 3 * ‖v‖^2)
    (hr' : ∀ v : Dyadic.Vec (2*n), Read.form (Read.E R) v.ofLp ≤ 3 * ‖Dyadic.C A v‖^2)
    (ho : ∀ v : Dyadic.Vec (2*n), Read.form (Read.E S) v.ofLp ≤ 3 * ‖v‖^2) :
    C.Realizers (along (main G)) (along (main R)) (along (main S)) K := by
  refine ⟨hK, ?_, ?_, ?_, ?_, C.mean_pair hA hs, C.M_pair hA hs hsm, C.M_pair_unit hs hsm⟩
  · have hh := expand_site (masked_bound (Q := Q) G hg) k
    rwa [one_kronecker_one] at hh
  · exact expand_site (show Has (Scalar.mask Q n) (main R) ((3 / C.T^2) • C.Z₀) from
      ⟨R, rfl, C.coarse_bound hA (by norm_num) (env_nonneg R) hr'⟩) k
  · have hh := expand_site (masked_bound (Q := Q) R hr) k
    rwa [one_kronecker_one] at hh
  · have hh := expand_site (masked_bound (Q := Q) S ho) k
    rwa [one_kronecker_one] at hh

theorem Recovery.gbound {C : Config k n r Q} {γ : ℝ} {G R S : Form (Pair k n)}
    (h : C.Recovery G R S γ) (hr : 0 ≤ R) : G ≤ (2:ℝ) • C.light := by
  have hh := sub_le_iff_le_add.mp h.bands.1
  have hl : γ • C.light ≤ C.light := by
    simpa only [one_smul] using scalar_mono h.small C.light_nonneg
  have hp : C.P ≤ C.light := le_add_of_nonneg_right (scale_nonneg C.rho_pos.le C.U_nonneg)
  exact ((le_add_of_nonneg_right hr).trans hh).trans
    ((add_le_add hl hp).trans_eq (by rw [two_smul ℝ]))


end SCSUpdate.SharpModel.Config
