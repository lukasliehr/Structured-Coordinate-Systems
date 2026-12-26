module

public import Lean_Code.Update.SharpScalarSetup

@[expose] public section

/-! Small response of the profile for both mean kernels. -/
noncomputable section
namespace SCSUpdate.SharpModel.Config
open SCSUpdate.Lattice
open SCSUpdate.Lattice.Kernel
open SCSUpdate.SharpModel.Dyadic
open Scalar (Arr convolve κ ordinary)
open SCSUpdate.SharpModel.Cycle (κmean insertAt punctured high)
open Finset Matrix
open scoped MatrixOrder Kronecker
variable {k n r Q s a w A : ℕ} [NeZero Q] {δ ε : ℝ} {H : ℕ → ℕ}

private theorem ordinary_flat {L : ℕ} (hL : 0 < L) (hw : 0 < w) (a : ℕ) (x : Arr Q) :
    countNorm 2 ((ordinary Q L ^ a) ((avg 1 w ^ a) x)) ≤
      (4*(L:ℝ)/w)^a * countNorm 2 x := by
  have he : Commute (ordinary Q L) (avg 1 w) := by
    apply LinearMap.ext
    intro f
    rw [Module.End.mul_apply,Module.End.mul_apply,Scalar.ordinary_apply,
      Scalar.ordinary_apply,map_sub, Scalar.avg_comm]
  have hb (v : Arr Q) :
      countNorm 2 (ordinary Q L (avg 1 w v)) ≤ (4*(L:ℝ)/w) * countNorm 2 v := by
    rw [Scalar.ordinary_apply,← neg_sub,countNorm_neg]
    apply avg_close (by norm_num) (by omega)
    intro i hi
    push_cast at hi
    apply (avg_move (by norm_num : (1:ℝ) ≤ 2) (by simp : |(1:ℝ)| = 1) hw v i).trans
    apply mul_le_mul_of_nonneg_right _ (countNorm_nonneg _ _)
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) L]) (by positivity)
  rw [← Module.End.mul_apply,← he.mul_pow]
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ',Module.End.mul_apply,Module.End.mul_apply,pow_succ',mul_assoc]
    exact (hb _).trans (mul_le_mul_of_nonneg_left ih (by positivity))

private theorem ordinary_profile {L : ℕ} (hL : 0 < L) (hw : 0 < w) (a : ℕ) :
    countNorm 2 ((ordinary Q L ^ a) (Scalar.profile Q n a w)) ≤
      (4*(L:ℝ)/w)^a * Real.sqrt Q := by
  apply (ordinary_flat hL hw a (Scalar.bar Q (n-a*w))).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have ht (z) : ‖Scalar.bar Q (n-a*w) z‖ ^ (2:ℝ) ≤ 1 := by
    unfold Scalar.bar
    split <;> norm_num
  have hh := Finset.sum_le_card_nsmul Finset.univ _ _ (fun z _ => ht z)
  rw [card_univ,ZMod.card,nsmul_eq_mul,mul_one] at hh
  rw [countNorm,← one_div,← Real.sqrt_eq_rpow]
  exact Real.sqrt_le_sqrt hh

private theorem mean_energy {f : ℕ → Arr Q} {B : ℝ} (hs : 0 < s)
    (h : ∀ i < s, countNorm 2 (f i)^2 ≤ B) :
    countNorm 2 ((s:ℝ)⁻¹ • ∑ i ∈ range s, f i)^2 ≤ B := by
  have hB := (sq_nonneg _).trans (h 0 hs)
  rw [← Real.sq_sqrt hB]
  apply pow_le_pow_left₀ (countNorm_nonneg _ _)
  apply Cycle.norm_mean hs
  intro i hi
  exact le_of_sq_le_sq ((h i hi).trans_eq (Real.sq_sqrt hB).symm) (Real.sqrt_nonneg _)

def expense (a : ℕ) := 16 * (4:ℝ)^(2*a)
theorem expense_pos (a : ℕ) : 0 < expense a := by unfold expense; positivity

namespace AxisSetup
variable {C : Config k n r Q} (h : C.AxisSetup H s a w A ε)
include h

theorem profile_count (x : ℕ → Arr Q)
    (hx : ∀ i < s, countNorm 2 (x i) ≤ (4*(H i:ℝ)/w)^a * Real.sqrt Q) :
    countNorm 2 ((Real.sqrt (2*(n:ℝ)))⁻¹ • ((s:ℝ)⁻¹ • ∑ i ∈ range s, x i))^2 * k ≤
      (expense a * ε) * C.ρ := by
  have hn := C.hn
  have hk := C.hk
  have hr := C.rho_pos
  rw [← le_div_iff₀ (by positivity : 0 < (k:ℝ))]
  rw [countNorm_smul (by norm_num),Real.norm_of_nonneg (by positivity),mul_pow,inv_pow,
    Real.sq_sqrt (by positivity),inv_mul_le_iff₀ (by positivity)]
  apply mean_energy h.hs
  intro i hi
  apply (pow_le_pow_left₀ (countNorm_nonneg _ _) (hx i hi) 2).trans
  have hf := (div_le_iff₀ hr).mp (h.flat i hi)
  have he : (Q:ℝ) = 16*(2*(n:ℝ)) := by exact_mod_cast C.period
  rw [mul_pow,Real.sq_sqrt (by positivity),he,← pow_mul,mul_comm a (2:ℕ),
    mul_div_assoc,mul_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
  unfold expense
  linarith only [mul_le_mul_of_nonneg_left hf
    (by positivity : 0 ≤ 16*(2*(n:ℝ))*(4:ℝ)^(2*a))]

theorem profile_error :
    countNorm 2 (convolve (κmean Q a s H) (insertAt (punctured Q n) C.b) +
      (Real.sqrt (2*(n:ℝ)))⁻¹ • κmean Q a s H)^2 * k ≤ (expense a * ε) * C.ρ := by
  let b := Scalar.profile Q n a w
  have he : Even Q := by rw [C.period]; exact ⟨16*n,by ring⟩
  have hi : b = (Real.sqrt (2*(n:ℝ))) • insertAt (punctured Q n) C.b + Pi.single 0 1 := by
    rw [h.shape]; exact h.profile.full C.axis_period C.hn
  have hl (u : Arr Q) :
      convolve u (insertAt (punctured Q n) C.b) + (Real.sqrt (2*(n:ℝ)))⁻¹ • u =
        (Real.sqrt (2*(n:ℝ)))⁻¹ • convolve u b := by
    have := C.hn
    rw [hi,Cycle.conv_add_right,smul_add]
    have hsingle : convolve u (Pi.single 0 1) = u := by ext; simp [convolve,Pi.single_apply,ite_mul]
    rw [hsingle]
    congr 1
    ext z
    simp only [convolve,Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum]
    rw [← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]
  rw [hl,Cycle.conv_mean]
  exact h.profile_count _ (fun i hi =>
    Scalar.profile_error he (h.scale i hi).1 (h.big i hi) h.hw)


theorem sample_factor :
    (2*(n:ℝ))⁻¹ ≤ ε*C.ρ := by
  have hw : w ≤ 2*n := (show w ≤ 16*a*w from le_mul_of_one_le_left
    (Nat.zero_le _) (by have := h.ha; omega)).trans h.hsmall.le
  have hp := C.rho_pos
  have hh := h.decay
  have h0 := h.hw
  apply (inv_anti₀ (by positivity : 0 < (w:ℝ)) (by exact_mod_cast hw : (w:ℝ) ≤ 2*n)).trans
  rw [div_le_iff₀ (by positivity),← mul_assoc] at hh
  rwa [inv_le_iff_one_le_mul₀ (by positivity : 0 < (w:ℝ))]

theorem high_error :
    countNorm 2 (high s a H (insertAt (punctured Q n) C.b))^2 ≤
      (2*(expense a+4^a)*ε) * C.ρ := by
  let c := Real.sqrt (2*(n:ℝ))
  have hn := C.hn
  have hc : 0 < c := by unfold c;positivity
  let b := Scalar.profile Q n a w
  let d : Arr Q := Pi.single 0 1
  have hi : b = c • insertAt (punctured Q n) C.b + d := by
    rw [h.shape]; exact h.profile.full C.axis_period C.hn
  have he : high s a H (insertAt (punctured Q n) C.b) =
      c⁻¹ • high s a H b - c⁻¹ • high s a H d := by
    rw [hi]
    have hl : high s a H (c • insertAt (punctured Q n) C.b + d) =
        c • high s a H (insertAt (punctured Q n) C.b) + high s a H d := by
      simp only [high,map_add,map_smul,sum_add_distrib,← smul_sum,smul_add,smul_comm c]
    rw [hl,smul_add,inv_smul_smul₀ hc.ne',add_sub_cancel_right]
  have h1 : countNorm 2 (c⁻¹ • high s a H b)^2 ≤ (expense a*ε)*C.ρ := by
    have hk : (1:ℝ) ≤ k := by exact_mod_cast C.hk
    apply (le_mul_of_one_le_right (sq_nonneg _) hk).trans
    exact h.profile_count (fun i => (ordinary Q (H i)^a) b) (fun i hi =>
      ordinary_profile (h.scale i hi).1 h.hw _)
  have h2 : countNorm 2 (c⁻¹ • high s a H d)^2 ≤ (4^a*ε)*C.ρ := by
    have hlow : countNorm 2 (high s a H d) ≤ 2^a := by
      apply Cycle.norm_mean h.hs
      intro i hi
      have hh := Cycle.ordinary_bound (h.scale i hi).1 a d
      have hu : countNorm 2 d = 1 := by
        apply (sq_eq_sq₀ (countNorm_nonneg _ _) zero_le_one).mp
        rw [Cycle.count_sq]
        simp [d,Pi.single_apply,ite_pow]
      rwa [hu,mul_one] at hh
    rw [countNorm_smul (by norm_num),Real.norm_of_nonneg (inv_nonneg.mpr hc.le),mul_pow,inv_pow,
      show c^2 = 2*(n:ℝ) from Real.sq_sqrt (by positivity), mul_assoc,mul_comm (4^a:ℝ)]
    apply mul_le_mul h.sample_factor _ (sq_nonneg _) (mul_nonneg h.positive.le C.rho_pos.le)
    exact (pow_le_pow_left₀ (countNorm_nonneg _ _) hlow 2).trans_eq
      (by rw [← pow_mul,mul_comm a,pow_mul]; norm_num)
  rw [he]
  have h3 := pow_le_pow_left₀ (countNorm_nonneg _ _) (countNorm_sub_le
    (by norm_num : (1:ℝ) ≤ 2) (c⁻¹ • high s a H b) (c⁻¹ • high s a H d)) 2
  apply h3.trans
  nlinarith [sq_nonneg (countNorm 2 (c⁻¹ • high s a H b) -
    countNorm 2 (c⁻¹ • high s a H d))]

end AxisSetup
end SCSUpdate.SharpModel.Config
