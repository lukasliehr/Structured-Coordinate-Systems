module

public import Lean_Code.Update.SharpScalarPrepare
public import Lean_Code.Update.SharpScalarAggregate
public import Lean_Code.Update.SharpModelTensor
public import Lean_Code.Update.SharpModelProfile

@[expose] public section

/-! Small comparison errors in the blocks of the mean-zero energy. -/
noncomputable section
namespace SCSUpdate.SharpModel.Config
open SCSUpdate.Lattice
open SCSUpdate.SharpModel.Dyadic
open Finset Matrix
open scoped MatrixOrder Kronecker Topology InnerProductSpace
variable {k n r Q s a w A : ℕ} [NeZero Q] {δ ε t γ : ℝ} {H : ℕ → ℕ}

namespace Recover

structure Loss (γ t : ℝ) : Prop where
  pos : 0 < t
  small : t ≤ 1/4
  close : 20*t ≤ γ
  drift : 4*t + 2*Real.sqrt t ≤ γ

theorem loss_exists (hγ : 0 < γ) : ∃ t : ℝ, Loss γ t := by
  have hc : Continuous (fun t : ℝ => 4*t+2*Real.sqrt t) := by fun_prop
  have hu : Continuous (fun t : ℝ => 20*t) := by fun_prop
  have h1 := (hc.continuousWithinAt (x := 0) (s := Set.Ioi 0)).eventually
    (gt_mem_nhds (show 4*(0:ℝ)+2*Real.sqrt 0 < γ by simpa))
  have h2 := (hu.continuousWithinAt (x := 0) (s := Set.Ioi 0)).eventually
    (gt_mem_nhds (show 20*(0:ℝ) < γ by simpa))
  have h3 : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1/4 := mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (by norm_num : (0:ℝ)<1/4))
  obtain ⟨t,ht,ht₁,ht₂,ht₃⟩ :=
    ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and
      (h1.and (h2.and h3))).exists
  exact ⟨t,ht,ht₃.le,ht₂.le,ht₁.le⟩

theorem scale_exists (a : ℕ) (ht : 0 < t) :
    ∃ s₀ > (0:ℕ), ∃ d > (0:ℝ), ∀ s ≥ s₀,
      2 * Real.sqrt ((2^a + 2)^2 / (s:ℝ) + (2^a+2) * Cycle.modulus a d) ≤ t := by
  let f (z : ℝ) := 2 * Real.sqrt ((2^a + 2)^2 * z + (2^a+2) * Cycle.modulus a z)
  have hc : Continuous f := by unfold f Cycle.modulus; fun_prop
  have h0 : f 0 < t := by simpa [f,Cycle.modulus] using ht
  obtain ⟨d,hd,hf⟩ := ((show ∀ᶠ z in 𝓝[>] (0:ℝ), 0 < z from self_mem_nhdsWithin).and
    ((hc.continuousWithinAt (x := 0)).eventually (gt_mem_nhds h0))).exists
  obtain ⟨s₀,hs₀⟩ := exists_nat_gt d⁻¹
  have hs : 0 < s₀ := by exact_mod_cast (inv_pos.mpr hd).trans hs₀
  refine ⟨s₀,hs,d,hd,?_⟩
  intro s hs'
  apply le_trans _ hf.le
  unfold f
  have hh : (s:ℝ)⁻¹ ≤ d := by
    exact (inv_anti₀ (inv_pos.mpr hd) (hs₀.le.trans
      (show (s₀:ℝ) ≤ s by exact_mod_cast hs'))).trans_eq (inv_inv d)
  rw [div_eq_mul_inv]
  gcongr

theorem comparison {I : Type} [Fintype I] {G : Form I} (hG : 0 ≤ G)
    {x y : I → ℝ} {P U : ℝ} (hp : 0 ≤ P) (hu : 0 ≤ U) (h : Loss γ t)
    (hy : |Form.eval G y-P| ≤ 4*t*P) (hd : Form.eval G (x-y) ≤ t*U) :
    |Form.eval G x-P| ≤ γ*(P+U) := by
  have hh := Form.eval_difference hG x y h.pos (by linarith [h.small]) hd
  apply (abs_sub_le _ (Form.eval G y) _).trans
  apply (add_le_add hh hy).trans
  have he : Form.eval G y ≤ 2*P := by nlinarith [(abs_le.mp hy).2,h.small]
  have h1 := mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg t)
  have h2 := mul_le_mul_of_nonneg_right h.drift (add_nonneg hp hu)
  linarith [mul_nonneg h.pos.le hu]

theorem near_of_bound {I : Type} [Fintype I] {G P B : Form I}
    (hg : 0 ≤ G) (hp : 0 ≤ P) (hb : 0 ≤ B)
    (h : ∀ x, |Form.eval G x-Form.eval P x| ≤ Form.eval B x) : Nearby G P B := by
  have hG := Form.hermitian_of_nonneg hg
  have hP := Form.hermitian_of_nonneg hp
  have hB := Form.hermitian_of_nonneg hb
  constructor
  · apply Form.le_of_eval (hG.sub hP) hB
    intro x; rw [Form.eval_sub];exact (abs_le.mp (h x)).2
  · apply Form.le_of_eval (hP.sub hG) hB
    intro x; rw [Form.eval_sub];linarith [(abs_le.mp (h x)).1]

variable (C : Config k n r Q)

def normalizeProfile (h : Loss γ t) (hclose : ‖C.b - Scalar.level n‖ ≤ t) :
    Profile (Vec (2*n)) t where
  u := Scalar.level n
  b := C.b
  unit := Scalar.level_norm C.hn
  bound := C.norm_b
  close := hclose
  small := by linarith [h.small]

theorem level_mean (x : Vec (2*n)) :
    ⟪Scalar.level n,x⟫_ℝ = (Real.sqrt (2*(n:ℝ)))⁻¹ * ∑ i, x i := by
  simp only [PiLp.inner_apply,Real.inner_apply,Scalar.level_apply,Finset.mul_sum]

theorem norm_profile (h : Loss γ t) (hclose : ‖C.b - Scalar.level n‖ ≤ t)
    (x : Fin (2*n) → ℝ) :
    |Form.eval C.P₀ x + Form.eval C.U₀ x - ∑ i, x i ^ 2| ≤ γ * ∑ i, x i ^ 2 := by
  let p := normalizeProfile C h hclose
  let y : Vec (2*n) := WithLp.toLp 2 x
  have hn := C.hn
  have hm : p.μ y = C.μ x := by
    change ⟪Scalar.level n,y⟫_ℝ / ⟪Scalar.level n,C.b⟫_ℝ = _
    rw [level_mean,level_mean,mul_div_mul_left _ _ (by positivity)]
    change (∑ i, x i) / _ = _
    rw [μ,a,div_eq_inv_mul]
  have hR : p.R y = (WithLp.toLp 2 (C.R x) : Vec (2*n)) := by
    rw [Profile.R,hm]
    rfl
  have he := (p.energy y).trans (mul_le_mul_of_nonneg_right h.close (sq_nonneg _))
  rw [hR,hm,PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,sq_abs] at he
  rw [C.eval_P₀,C.eval_U₀]
  simpa only [Real.norm_eq_abs,sq_abs,y,WithLp.ofLp_toLp] using he

theorem profile (h : Loss γ t) (hγ : 0 < γ) (hclose : ‖C.b - Scalar.level n‖ ≤ t) :
    Nearby (C.P+C.U) 1 (γ • (1 : Form (Pair k n))) := by
  apply near_of_bound (add_nonneg C.P_nonneg C.U_nonneg) Form.nonneg_one
    (Form.scale_nonneg hγ.le Form.nonneg_one)
  intro x
  rw [Form.eval_add,Form.eval_smul,Form.eval_one,Fintype.sum_prod_type,P,U,
    Form.one_tensor,Form.one_tensor,← sum_add_distrib,← sum_sub_distrib,mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ =>
    norm_profile C h hclose (fun j => x (i,j)))

theorem residual_zero (x : Fin (2*n) → ℝ) : ∑ i, C.R x i = 0 := by
  simp only [R,sum_sub_distrib,← Finset.mul_sum,μ,a]
  rw [mul_comm _ (∑ i, x i), mul_assoc,inv_mul_cancel₀ C.bsum.ne',mul_one,sub_self]

theorem residual_norm (x : Fin (2*n) → ℝ) :
    ‖(WithLp.toLp 2 (C.R x) : Vec (2*n))‖^2 = Form.eval C.P₀ x := by
  rw [PiLp.norm_sq_eq_of_L2,C.eval_P₀]
  simp [Real.norm_eq_abs]

theorem remainder (x : Fin (2*n) → ℝ) :
    x-C.R x = C.μ x • C.b.ofLp := by
  funext i
  simp only [Pi.sub_apply,R,Pi.smul_apply,smul_eq_mul,sub_sub_cancel]

end Recover
end SCSUpdate.SharpModel.Config
