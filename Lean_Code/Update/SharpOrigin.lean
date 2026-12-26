module

public import Lean_Code.Update.SharpOriginBase

@[expose] public section

/-! Estimates at the common origin in the direction prescribed by the
signed list, and for the unpunctured product. -/
noncomputable section
namespace SCSUpdate.SharpModel.Config.AxisData
open SCSUpdate.Lattice Form Matrix Finset
open scoped MatrixOrder Kronecker
variable {k n r Q m : ℕ} [NeZero Q] {C : Config k n r Q}
  {u : Scalar.Arr Q} {G : Form (Fin (2*n))} {δ K ε : ℝ}

lemma l1_sq (v : Fin r → ℝ) : (∑ j, |v j|)^2 ≤ r * (∑ j, v j^2) := by
  simpa only [one_mul,one_pow,nsmul_eq_mul,sum_const,mul_one,card_univ,Fintype.card_fin,sq_abs]
    using sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin r => (1:ℝ)) (fun j => |v j|)

lemma central_numerical {v : ℝ} (hr : 0 < r) (hm : 0 < m)
    (he : ε ≤ 1/(1000000*m^2*(r:ℝ))) :
    (r:ℝ) * (96*ε*v^2) ≤ (1/(64*m) * v)^2 := by
  rw [mul_pow,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have hh := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (r:ℝ)*96)
  rw [← mul_assoc]
  refine hh.trans ?_
  field_simp
  norm_num

lemma penalty_numerical {v H : ℝ} (hr : 0 < r) (hm : 0 < m)
    (hH : 1000*m*(r:ℝ) ≤ H) :
    (r:ℝ) * (v^2/H^2) ≤ (1/(64*m) * v)^2 := by
  rw [← mul_div_assoc,mul_pow,mul_comm (r:ℝ),mul_comm _ (v^2),mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (pow_le_pow_left₀
    (by positivity) hH 2)).trans ?_
  have h₁ : (1:ℝ) ≤ r := by exact_mod_cast hr
  field_simp
  linarith

variable (he : C.AxisData u G K δ) (hsize : C.Size ε)
    (hδ : (2*K^2+24)*Real.sqrt δ ≤ ε)
include he hsize hδ

theorem central_estimate (hH : 1000*m*(r:ℝ) ≤ C.H) (hm : 0 < m)
    (heps : ε ≤ 1/(1000000*m^2*(r:ℝ))) (x : Col k n r → ℝ) :
    (∑ j, |obs Q u x j 0 - C.u x * (Real.sqrt r)⁻¹ * C.sign j|) ≤ 1 / (32*m) * C.V x := by
  have hp := C.V_nonneg x
  have hh : (∑ j, |obs Q u x j 0 - C.center x j|) ≤ 1/(64*m) * C.V x := by
    refine le_of_sq_le_sq ?_ (by positivity)
    exact (l1_sq _).trans ((mul_le_mul_of_nonneg_left (he.error_sq hsize hδ x)
      (Nat.cast_nonneg r)).trans (central_numerical C.hr hm heps))
  have hg : (∑ j, |C.center x j - C.u x * C.direction j|) ≤ 1/(64*m) * C.V x := by
    refine le_of_sq_le_sq ?_ (by positivity)
    exact (l1_sq _).trans ((mul_le_mul_of_nonneg_left (C.center_error x)
      (Nat.cast_nonneg r)).trans (penalty_numerical C.hr hm hH))
  refine le_trans ?_ ((add_le_add hh hg).trans_eq (by ring))
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => by rw [mul_assoc, direction]; exact abs_sub_le _ _ _


theorem total_estimate (hm : 0 < m) (heps : ε ≤ 1/(1000000*m^2*(r:ℝ)))
    {R : Readings (Col k n r)} {ω : ℝ} (hw : ω ≤ 1/8)
    (hcompare : ∀ x, |(∑ j, ∑ z ∈ univ.erase 0, (obs Q u x j z)^2) + Read.form (Read.A R) x / 2 +
      Read.form (Read.E R) (maskPair Q * x) - C.V x ^ 2| ≤ ω / 16 * C.V x ^ 2)
    (x : Col k n r → ℝ) :
    (∑ j, ∑ z, (obs Q u x j z)^2) ≤ 10 * C.V x ^ 2 := by
  have hh : 96*ε ≤ 1 := by
    have hr : (1:ℝ) ≤ r := by exact_mod_cast C.hr
    have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
    have hd : 1000000 ≤ 1000000*(m:ℝ)^2*r :=
      le_trans (show 1000000 ≤ 1000000*(m:ℝ)^2 by nlinarith)
        (le_mul_of_one_le_right (by positivity) hr)
    have hu := heps.trans (one_div_le_one_div_of_le (by norm_num) hd)
    linarith
  have hx : ∑ j, (C.center x j)^2 ≤ C.V x ^ 2 :=
    (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (eval_nonneg C.J_nonneg _))).trans (C.center_le x)
  have he₁ : (∑ j, (obs Q u x j 0)^2) ≤ 4 * C.V x ^ 2 := by
    have hh₁ := (he.error_sq hsize hδ x).trans (mul_le_of_le_one_left (sq_nonneg _) hh)
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left (add_le_add hh₁ hx)
      (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))
    rw [← sum_add_distrib,mul_sum]
    exact sum_le_sum fun i _ => by nlinarith [sq_nonneg (obs Q u x i 0 - 2*C.center x i)]
  have he₂ : (∑ j, ∑ z ∈ univ.erase 0, (obs Q u x j z)^2) ≤ 2*C.V x^2 := by
    have ha : 0 ≤ Read.form (Read.A R) x := eval_nonneg (main_nonneg R) _
    have hb : 0 ≤ Read.form (Read.E R) (maskPair Q * x) := eval_nonneg (env_nonneg R) _
    linarith [(abs_le.mp (hcompare x)).2, mul_le_mul_of_nonneg_right hw (sq_nonneg (C.V x)),
      sq_nonneg (C.V x)]
  have hz := add_le_add he₂ he₁
  rw [← sum_add_distrib] at hz
  simp_rw [sum_erase_add _ _ (mem_univ _)] at hz
  linarith [sq_nonneg (C.V x)]

end SCSUpdate.SharpModel.Config.AxisData
