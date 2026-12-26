module

public import Lean_Code.Update.SharpModelBudget

@[expose] public section

/-!
# Tensor comparison in the squared norm

The principal two-site contribution away from zero consists of two mixed
terms and one wholly exterior term. Both are estimated before reinstating
the coarse measurements. All comparisons are in the semidefinite order.
-/
noncomputable section
set_option autoImplicit false
open Matrix
open scoped MatrixOrder Kronecker
namespace SCSUpdate.SharpModel
open Form

section Tensor
variable {I J : Type} [Fintype I] [Fintype J]
    {A B D : Form I} {V T W : Form J} {a b d : ℝ} {M : Form (I × J)}

theorem tensor_bound (hA : A ≤ a • B) (hV : V ≤ b • T) (hV₀ : 0 ≤ V)
    (hB : 0 ≤ B) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : B ⊗ₖ T ≤ d • M) :
    A ⊗ₖ V ≤ (a*b*d) • M := by
  refine ((tensor_mono_left hA hV₀).trans (tensor_mono_right (scale_nonneg ha hB) hV)).trans ?_
  rw [smul_kronecker, kronecker_smul, smul_smul, ← smul_smul (a*b)]
  exact scale_mono (mul_nonneg ha hb) h

/-- Symmetric additive comparison of quadratic forms. -/
def Nearby (A B D : Form I) : Prop := A-B ≤ D ∧ B-A ≤ D

theorem Nearby.bound {x : I → ℝ} (h : Nearby A B D) :
    |Form.eval A x - Form.eval B x| ≤ Form.eval D x := by
  exact abs_sub_le_iff.mpr ⟨by simpa only [eval_sub] using eval_mono h.1 x,
    by simpa only [eval_sub] using eval_mono h.2 x⟩

theorem Nearby.tensor_left (h : Nearby A B (a • D)) (ha : 0 ≤ a)
    (hV : 0 ≤ V) (hb : 0 ≤ b) (hv : V ≤ b • T) (hD : 0 ≤ D)
    (hdt : D ⊗ₖ T ≤ d • M) (x : I × J → ℝ) :
    |eval (A ⊗ₖ V) x - eval (B ⊗ₖ V) x| ≤ a * b * d * eval M x := by
  have hh : Nearby (A ⊗ₖ V) (B ⊗ₖ V) ((a*b*d) • M) := by
    constructor
    · convert tensor_bound h.1 hv hV hD ha hb hdt using 1
      ext ⟨i,j⟩ ⟨k,l⟩; simp [sub_mul]
    · convert tensor_bound h.2 hv hV hD ha hb hdt using 1
      ext ⟨i,j⟩ ⟨k,l⟩; simp [sub_mul]
  simpa only [eval_smul] using (hh.bound (x := x))

theorem Nearby.tensor_right (h : Nearby V T (b • W)) (hb : 0 ≤ b)
    (hA : 0 ≤ A) (ha : 0 ≤ a) (hu : A ≤ a • B) (hW : 0 ≤ W)
    (hdt : B ⊗ₖ W ≤ d • M) (x : I × J → ℝ) :
    |eval (A ⊗ₖ V) x - eval (A ⊗ₖ T) x| ≤ a * b * d * eval M x := by
  have aux {W' : Form J} (hw : W' ≤ b • W) :
      A ⊗ₖ W' ≤ (a*b*d) • M := by
    refine ((tensor_mono_right hA hw).trans (tensor_mono_left hu (scale_nonneg hb hW))).trans ?_
    rw [smul_kronecker, kronecker_smul, smul_smul, ← smul_smul (a*b)]
    exact scale_mono (mul_nonneg ha hb) hdt
  have hh : Nearby (A ⊗ₖ V) (A ⊗ₖ T) ((a*b*d) • M) := by
    constructor
    · convert aux h.1 using 1
      ext ⟨i,j⟩ ⟨k,l⟩; simp [mul_sub]
    · convert aux h.2 using 1
      ext ⟨i,j⟩ ⟨k,l⟩; simp [mul_sub]
  simpa only [eval_smul] using (hh.bound (x := x))

end Tensor


namespace Config
variable {k n r Q : ℕ} [NeZero Q] {C : Config k n r Q}
local notation "I" => Pair k n

/-- Single-axis estimates used to compare the punctured product. The
form G describes ordinary convolution, X the punctured outputs and Y
the origin. -/
structure Exterior (C : Config k n r Q) (G X Y : Form I) (K ε : ℝ) : Prop
    extends C.Size ε where
  large : 1 ≤ K
  gpos : 0 ≤ G
  xpos : 0 ≤ X
  ypos : 0 ≤ Y
  gbound : G ≤ K • C.light
  xbound : X ≤ K • C.axisBudget
  ybound : Y ≤ (2:ℝ) • C.M + ε • C.axisBudget
  compare : Nearby X G (ε • (C.axisBudget + C.Z))

namespace Exterior
variable {G X Y : Form (Pair k n)} {K ε : ℝ} (h : C.Exterior G X Y K ε)
include h

theorem hK : 0 ≤ K := zero_le_one.trans h.large
theorem hG : G ≤ K • C.axisBudget := h.gbound.trans (scale_mono h.hK C.light_le)

theorem hY : Y ≤ (3:ℝ) • C.axisBudget := by
  have hm : C.M ≤ C.axisBudget := le_add_of_nonneg_left C.light_nonneg
  exact h.ybound.trans ((add_le_add (scale_mono (by norm_num : (0:ℝ) ≤ 2) hm)
    (scalar_mono h.small C.axisBudget_nonneg)).trans_eq (by rw [← add_smul]; norm_num))

theorem gg (x : I × I → ℝ) :
    |eval (X ⊗ₖ X) x - eval (G ⊗ₖ G) x| ≤ 32 * K * ε * eval C.budget x := by
  have hm := add_nonneg C.axisBudget_nonneg C.Z_nonneg
  have h₁ := h.compare.tensor_left h.pos h.xpos h.hK h.xbound hm h.toSize.guard_left x
  have h₂ := h.compare.tensor_right h.pos h.gpos h.hK h.hG hm h.toSize.guard_right x
  exact (abs_sub_le _ _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))


theorem gy : G ⊗ₖ Y ≤ (18 * K * ε) • C.budget := by
  have hh := tensor_mono h.gbound h.ybound h.gpos h.ypos
  have ha := (tensor_mono_left C.light_le C.axisBudget_nonneg).trans h.toSize.pair_le
  have hp := scale_mono (by norm_num : (0:ℝ) ≤ 2) h.toSize.light_M
  have hu := scale_mono h.pos ha
  refine hh.trans ?_
  rw [smul_kronecker, kronecker_add, kronecker_smul, kronecker_smul]
  exact (scale_mono h.hK (add_le_add hp hu)).trans_eq (by
    simp only [smul_smul, ← add_smul]
    ring_nf)

theorem yg : Y ⊗ₖ G ≤ (20 * K * ε) • C.budget := by
  have hh := tensor_mono h.ybound h.gbound h.ypos h.gpos
  have ha := (tensor_mono_right C.axisBudget_nonneg C.light_le).trans h.toSize.pair_le
  have hp := scale_mono (by norm_num : (0:ℝ) ≤ 2) h.toSize.M_light
  have hu := scale_mono h.pos ha
  refine hh.trans ?_
  rw [kronecker_smul, add_kronecker, smul_kronecker, smul_kronecker]
  exact (scale_mono h.hK (add_le_add hp hu)).trans_eq (by
    simp only [smul_smul, ← add_smul]
    ring_nf)

theorem punctured (x : I × I → ℝ) :
    |eval ((X ⊗ₖ X) + (X ⊗ₖ Y) + (Y ⊗ₖ X)) x - eval (G ⊗ₖ G) x| ≤
      166 * K * ε * eval C.budget x := by
  have hm := add_nonneg C.axisBudget_nonneg C.Z_nonneg
  have h₁ := h.compare.tensor_left h.pos h.ypos (by norm_num : (0:ℝ) ≤ 3) h.hY hm h.toSize.guard_left x
  have h₂ := h.compare.tensor_right h.pos h.ypos (by norm_num : (0:ℝ) ≤ 3) h.hY hm h.toSize.guard_right x
  have h₃ := eval_mono h.gy x
  have h₄ := eval_mono h.yg x
  rw [eval_smul] at h₃ h₄
  have h₅ := eval_nonneg (tensor_nonneg h.xpos h.ypos) x
  have h₆ := eval_nonneg (tensor_nonneg h.ypos h.xpos) x
  have h₇ := mul_le_mul_of_nonneg_right h.large (mul_nonneg h.pos (eval_nonneg C.budget_nonneg x))
  rw [eval_add, eval_add]
  obtain ⟨hl,hu⟩ := abs_le.mp (h.gg x)
  exact abs_le.mpr ⟨by linarith, by linarith [(abs_le.mp h₁).2, (abs_le.mp h₂).2]⟩

end Exterior


structure Recovery (C : Config k n r Q) (G R S : Form I) (γ : ℝ) : Prop where
  pos : 0 ≤ γ
  small : γ ≤ 1
  nonneg : 0 ≤ G + R
  bands : Nearby (G + R) C.P (γ • C.light)
  direct : Nearby S C.P (γ • C.P)
  profile : Nearby (C.P + C.U) 1 (γ • (1 : Form I))

/-- The non-principal components of the model on the two sites. -/
def signals (C : Config k n r Q) (G R S : Form I) : Form (I × I) :=
  (G ⊗ₖ R + R ⊗ₖ G + R ⊗ₖ R) + C.U ⊗ₖ S + C.D ⊗ₖ C.U + C.B^2 • (S ⊗ₖ C.M)

namespace Recovery
variable {G X Y R S : Form (Pair k n)} {K ε γ : ℝ} (h : C.Recovery G R S γ)
include h

theorem upper : G + R ≤ (2:ℝ) • C.axisBudget := by
  have hh := sub_le_iff_le_add.mp h.bands.1
  have hl : γ • C.light ≤ C.light := by
    simpa only [one_smul] using scalar_mono h.small C.light_nonneg
  have hp : C.P ≤ C.light := le_add_of_nonneg_right (scale_nonneg C.rho_pos.le C.U_nonneg)
  exact (hh.trans (add_le_add (hl.trans C.light_le) (hp.trans C.light_le))).trans_eq
    (by rw [two_smul ℝ])

theorem square (hX : C.Size ε) (x : I × I → ℝ) :
    |eval ((G+R) ⊗ₖ (G+R)) x - eval (C.P ⊗ₖ C.P) x| ≤
      36 * γ * eval C.budget x := by
  have hp : C.P ≤ C.axisBudget :=
    (le_add_of_nonneg_right (scale_nonneg C.rho_pos.le C.U_nonneg)).trans C.light_le
  have ht := (tensor_mono_left C.light_le C.axisBudget_nonneg).trans hX.pair_le
  have hl := (tensor_mono_right C.axisBudget_nonneg C.light_le).trans hX.pair_le
  have ha := h.bands.tensor_left h.pos h.nonneg (by norm_num : (0:ℝ) ≤ 2) h.upper C.light_nonneg ht x
  have hb := h.bands.tensor_right h.pos C.P_nonneg (show (0:ℝ) ≤ 1 by norm_num)
    (by rw [one_smul]; exact hp) C.light_nonneg hl x
  exact (abs_sub_le _ _ _).trans ((add_le_add ha hb).trans_eq (by ring))


theorem direct_error (hX : C.Size ε) (x : I × I → ℝ) :
    |eval (C.U ⊗ₖ S) x - eval (C.U ⊗ₖ C.P) x| ≤
      2 * γ * eval C.budget x := by
  have ht : (1 : Form I) ⊗ₖ C.P ≤ (1:ℝ) • C.budget := by rw [one_smul]; exact C.IP_le
  simpa only [mul_one] using h.direct.tensor_right h.pos C.U_nonneg
    (by norm_num : (0:ℝ) ≤ 2) hX.U_le C.P_nonneg ht x

theorem profile_error (x : I × I → ℝ) :
    |eval ((C.P+C.U) ⊗ₖ C.P) x - eval ((1 : Form I) ⊗ₖ C.P) x| ≤ γ * eval C.budget x := by
  have ht : (1 : Form I) ⊗ₖ C.P ≤ (1:ℝ) • C.budget := by rw [one_smul]; exact C.IP_le
  simpa only [mul_one] using h.profile.tensor_left h.pos C.P_nonneg
    (show (0:ℝ) ≤ 1 by norm_num) (le_of_eq (one_smul ℝ C.P).symm) nonneg_one ht x

theorem penalty_error (x : I × I → ℝ) :
    |eval (C.B^2 • (S ⊗ₖ C.M)) x - eval (C.B^2 • (C.P ⊗ₖ C.M)) x| ≤ γ * eval C.budget x := by
  have hu : C.P ⊗ₖ (C.B^2 • C.M) ≤ (1:ℝ) • C.budget := by
    rw [kronecker_smul, one_smul]
    exact C.PM_le
  simpa only [kronecker_smul, mul_one] using h.direct.tensor_left h.pos
    (scale_nonneg (sq_nonneg C.B) C.M_nonneg) (show (0:ℝ) ≤ 1 by norm_num)
    (le_of_eq (one_smul ℝ (C.B^2 • C.M)).symm) C.P_nonneg hu x

theorem full (he : C.Exterior G X Y K ε) (x : I × I → ℝ) :
    |eval (X ⊗ₖ X + X ⊗ₖ Y + Y ⊗ₖ X) x + eval (C.signals G R S) x -
      eval (C.core + C.B^2 • (C.P ⊗ₖ C.M)) x| ≤
        (166 * K * ε + 40 * γ) * eval C.budget x := by
  have h₁ := abs_le.mp (he.punctured x)
  have h₂ := abs_le.mp (h.square he.toSize x)
  have h₃ := abs_le.mp (h.direct_error he.toSize x)
  have h₄ := abs_le.mp (h.profile_error x)
  have h₅ := abs_le.mp (h.penalty_error x)
  simp only [signals, core, kronecker_add, add_kronecker, eval_add] at h₁ h₂ h₄ ⊢
  apply abs_le.mpr
  constructor <;> linarith

end Recovery
end Config
end SCSUpdate.SharpModel
