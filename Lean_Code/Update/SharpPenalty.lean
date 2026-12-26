module

public import Lean_Code.Update.SharpModelRealize

@[expose] public section

/-! The last coordinate contributes an identity and an orthogonal
projection away from the sign vector. Realize that projection by a
single cyclic channel and estimate the constant envelope by Cauchy–Schwarz. -/
noncomputable section
set_option autoImplicit false
open Finset Matrix
open scoped MatrixOrder ComplexConjugate

namespace SCSUpdate.SharpModel.Config
open Form SCSUpdate.Lattice
variable {k n r Q : ℕ} [NeZero Q]

namespace PenaltyChannel

variable [NeZero r]

def kernel (i : ZMod r) : ℝ := (if i = 0 then 1 else 0) - (r:ℝ)⁻¹

theorem kernel_bound (i : ZMod r) : |kernel i| ≤ 1 := by
  have hr : 1 ≤ (r:ℝ) := by exact_mod_cast NeZero.pos r
  have ha := inv_le_one_of_one_le₀ hr
  have hb : (0:ℝ) ≤ (r:ℝ)⁻¹ := by positivity
  unfold kernel
  split <;> rw [abs_le] <;> constructor <;> linarith

theorem kernel_gram (i j : ZMod r) :
    ∑ t, kernel (t-i) * kernel (t-j) =
      (if i = j then 1 else 0) - (r:ℝ)⁻¹ := by
  have hr : (r:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne r
  simp only [kernel, sub_eq_zero, sub_mul, mul_sub, sum_sub_distrib,
    ite_mul, mul_ite, mul_zero, zero_mul, mul_one, one_mul, sum_ite_eq',
    mem_univ, ite_true, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  by_cases h : i = j <;> simp only [h,eq_comm (a := j), ite_true, ite_false] <;> field_simp <;> ring

abbrev reading (σ : Fin r → ℝ) (hs : ∀ i, |σ i| = 1) : Readings (Fin r) where
  K := Unit
  ch _ := {
    G := ZMod r
    f t := kernel t
    env _ := 1
    dom t := by rw [Complex.norm_real,Real.norm_eq_abs]; exact kernel_bound t
    mass := 1
    pos := one_pos
    a := Cycle.idx r
    phase i := σ i
    unit i := by rw [Complex.norm_real, Real.norm_eq_abs, hs] }

variable (σ : Fin r → ℝ) (hs : ∀ i, |σ i| = 1)

theorem coeff (i : Fin r) (t : ZMod r) :
    (reading σ hs).coeff 2 i ⟨(),t⟩ = ((σ i * kernel (t - Cycle.idx r i) : ℝ) : ℂ) := by
  change (1:ℝ)^((2:ℝ)⁻¹) • ((σ i : ℂ) * (kernel (t - Cycle.idx r i) : ℂ)) = _
  rw [Real.one_rpow, one_smul, Complex.ofReal_mul]

theorem gram (i j : Fin r) :
    main (reading σ hs) i j = (if i = j then 1 else 0) - (r:ℝ)⁻¹ * σ i * σ j := by
  rw [main, Matrix.of_apply, Read.A, Fintype.sum_sigma, Fintype.sum_unique]
  change (∑ t : ZMod r, ((reading σ hs).coeff 2 i ⟨(),t⟩ *
    conj ((reading σ hs).coeff 2 j ⟨(),t⟩)).re) = _
  have he (t : ZMod r) :
      ((reading σ hs).coeff 2 i ⟨(),t⟩ * conj ((reading σ hs).coeff 2 j ⟨(),t⟩)).re =
        σ i * σ j * (kernel (t - Cycle.idx r i) * kernel (t - Cycle.idx r j)) := by
    rw [coeff σ hs i t, coeff σ hs j t, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  rw [sum_congr rfl fun t _ => he t, ← mul_sum, kernel_gram]
  simp only [(Cycle.idx r).injective.eq_iff]
  split
  · subst j
    have hu : σ i ^ 2 = 1 := by rw [← sq_abs, hs, one_pow]
    linear_combination hu
  · ring

theorem env_eq (i j : Fin r) : env (reading σ hs) i j = (r:ℝ) := by
  rw [env, Matrix.of_apply, Read.E, Fintype.sum_sigma, Fintype.sum_unique]
  change (∑ _ : ZMod r, (1:ℝ)^((2:ℝ)⁻¹) * (1*1) * (1^((2:ℝ)⁻¹)*(1*1))) = _
  simp [ZMod.card]

theorem env_bound : env (reading σ hs) ≤ (r:ℝ)^2 • (1 : Form (Fin r)) := by
  refine le_of_eval (Matrix.nonneg_iff_posSemidef.mp (env_nonneg _)).isHermitian
    (Matrix.nonneg_iff_posSemidef.mp (scale_nonneg (sq_nonneg (r:ℝ)) nonneg_one)).isHermitian ?_
  intro x
  have hh := sum_mul_sq_le_sq_mul_sq univ x (fun _ => (1:ℝ))
  simp only [mul_one, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
  rw [eval_smul, eval_one]
  simp only [eval, Read.form, env_eq, ← sum_mul, ← mul_sum]
  nlinarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg r)]

end PenaltyChannel

theorem penalty_channel (C : Config k n r Q) :
    Has (fun _ => 1) ((1 : Form (Fin r)) + C.H^2 • C.J)
      ((1 + C.H^2 * (r:ℝ)^2) • (1 : Form (Fin r))) := by
  let : NeZero r := ⟨C.hr.ne'⟩
  have hs : ∀ i, |C.sign i| = 1 := fun i => by rcases C.signs i with h | h <;> simp [h]
  have hc : Has (fun _ => 1) C.J ((r:ℝ)^2 • (1 : Form (Fin r))) := by
    refine ⟨PenaltyChannel.reading C.sign hs, ?_, ?_⟩
    · ext i j
      rw [PenaltyChannel.gram, J, Matrix.sub_apply, Matrix.one_apply, vecMulVec_apply,
        direction, direction, mul_mul_mul_comm, ← sq, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      ring
    · rw [twistGram_const]
      exact PenaltyChannel.env_bound _ _
  rw [add_smul, one_smul, mul_smul]
  exact (Has.unit r (fun _ => abs_one)).add (hc.scale (sq_nonneg _))

end SCSUpdate.SharpModel.Config
