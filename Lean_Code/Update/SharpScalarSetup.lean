module

public import Lean_Code.Update.SharpScalarAxis
public import Lean_Code.Update.SharpModelBudget

@[expose] public section

/-! Scale hypotheses and the averaged odd-step kernel. -/
noncomputable section
namespace SCSUpdate.SharpModel.Config
open SCSUpdate.Lattice
open SCSUpdate.SharpModel.Dyadic
open Scalar (Arr convolve κ)
open SCSUpdate.SharpModel.Cycle (κmean insertAt punctured high)
open Finset Matrix
open scoped MatrixOrder Kronecker
variable {k n r Q s a w A : ℕ} [NeZero Q] {δ ε : ℝ} {H : ℕ → ℕ}

structure AxisSetup (C : Config k n r Q) (H : ℕ → ℕ) (s a w A : ℕ) (ε : ℝ) : Prop where
  ha : 0 < a
  hs : 0 < s
  hw : 0 < w
  hsmall : 16*a*w < 2*n
  shape : C.b = Scalar.sample n (Scalar.profile Q n a w)
  guard : ∃ l : ℕ, A = 2^(l+1) ∧ ∀ i ∈ C.scales, i ≤ l
  divides : A ∣ n
  scale : ∀ i < s, 0 < H i ∧ 8*a*H i < 2*n
  sparsity : ∀ i < s, (k:ℝ)/H i ≤ ε
  ratio : ∀ i < s, (A:ℝ)/(H i * C.ρ) ≤ ε
  flat : ∀ i < s, (k:ℝ) * ((H i:ℝ)/w)^(2*a) / C.ρ ≤ ε
  decay : 1 / (C.ρ * w) ≤ ε
  center : C.Λ ≤ C.M

private theorem mean_le {f : ℕ → ℝ} {b : ℝ} (hs : 0 < s) (h : ∀ i < s, f i ≤ b) :
    (s:ℝ)⁻¹ * ∑ i ∈ range s, f i ≤ b := by
  apply (mul_le_mul_of_nonneg_left (sum_le_card_nsmul (range s) f b
    (fun i hi => h i (mem_range.mp hi))) (by positivity : 0 ≤ (s:ℝ)⁻¹)).trans_eq
  rw [card_range,nsmul_eq_mul,inv_mul_cancel_left₀ (by positivity)]

private theorem mean_sq (f : ℕ → ℝ) (hs : 0 < s) :
    ((s:ℝ)⁻¹ * ∑ i ∈ range s, f i)^2 ≤ (s:ℝ)⁻¹ * ∑ i ∈ range s, f i ^ 2 := by
  have hh := sum_mul_sq_le_sq_mul_sq (range s) (fun _ => (1:ℝ)) f
  simp only [one_mul,one_pow,nsmul_eq_mul,sum_const,mul_one,card_range] at hh
  rw [mul_pow]
  apply (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans_eq
  field_simp

namespace AxisSetup
variable {C : Config k n r Q} (h : C.AxisSetup H s a w A ε)
include h

theorem positive : 0 < ε := by
  have := h.hw
  have := C.rho_pos
  exact lt_of_lt_of_le (by positivity) h.decay

theorem profile : Scalar.ProfileBounds Q n a w (Scalar.profile Q n a w) := by
  have hh := h.hsmall
  rw [Nat.mul_assoc] at hh
  exact Scalar.profile_bounds h.ha h.hw (by omega)

theorem hA : 0 < A := by
  obtain ⟨l,he,-⟩ := h.guard
  rw [he]
  positivity

theorem big (i : ℕ) (hi : i < s) : 4*H i < Q := by
  have hh := (h.scale i hi).2
  have hb : H i ≤ 8*a*H i := le_mul_of_one_le_left (Nat.zero_le _) (by have := h.ha; omega)
  have := C.period
  omega

theorem kernel (i : ℕ) (hi : i < s) : Scalar.KernelBounds Q (H i) a (κ Q (H i) a) :=
  Scalar.kernel_bounds (by rw [C.period]; exact ⟨16*n,by ring⟩) (h.scale i hi).1 (h.big i hi)

theorem unit : κmean Q a s H 0 = 1 := by
  have := h.hs
  rw [κmean,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,sum_congr rfl
    (fun i hi => (h.kernel i (mem_range.mp hi)).anchor),sum_const,card_range,nsmul_eq_mul,
    inv_mul_cancel_left₀ (by positivity)]

theorem even (t : ZMod Q) : κmean Q a s H (-t) = κmean Q a s H t := by
  simp only [κmean,Pi.smul_apply,Finset.sum_apply]
  exact congrArg ((s:ℝ)⁻¹ • ·) (sum_congr rfl
    fun i hi => (h.kernel i (mem_range.mp hi)).even _)

theorem sign (t : ZMod Q) : 0 ≤ Scalar.χ t * κmean Q a s H t := by
  rw [κmean,Pi.smul_apply,smul_eq_mul, Finset.sum_apply,mul_left_comm,Finset.mul_sum]
  exact mul_nonneg (by positivity) (sum_nonneg fun i hi => (h.kernel i (mem_range.mp hi)).sign t)

theorem support (t : ZMod Q) (ht : κmean Q a s H t ≠ 0) : t.valMinAbs.natAbs ≤ Q/8 := by
  rw [κmean,Pi.smul_apply,smul_eq_mul, Finset.sum_apply] at ht
  obtain ⟨i,hi,hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul ht)
  have hi' := mem_range.mp hi
  have h1 := (h.scale i hi').2
  rw [Nat.mul_assoc] at h1
  have h2 := (h.kernel i hi').support t hu
  rw [Nat.mul_left_comm] at h2
  have := C.period
  omega

theorem norm (x : Arr Q) : countNorm 2 (convolve (κmean Q a s H) x) ≤ 3^a * countNorm 2 x := by
  rw [Cycle.conv_mean]
  exact Cycle.norm_mean h.hs (fun i hi => (h.kernel i hi).bound x)

theorem energy (x : Arr Q) :
    Axis.energy (Axis.conv (κmean Q a s H) x) ≤ (3^a)^2 * Axis.energy x := by
  have hh := pow_le_pow_left₀ (countNorm_nonneg _ _) (h.norm x) 2
  rw [mul_pow,Cycle.count_sq,Cycle.count_sq] at hh
  exact hh

theorem tail : (k : ℝ) * Axis.tail (κmean Q a s H) ≤ Scalar.D a * ε := by
  have hi (i) (hi : i < s) : (k:ℝ) * Axis.tail (κ Q (H i) a) ≤ Scalar.D a * ε := by
    apply (mul_le_mul_of_nonneg_left (h.kernel i hi).small (Nat.cast_nonneg k)).trans
    rw [← mul_div_assoc,mul_comm (k:ℝ),mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (h.sparsity i hi) (by unfold Scalar.D; positivity)
  have hh := mean_le h.hs hi
  refine le_trans ?_ hh
  rw [← mul_sum, mul_left_comm (s:ℝ)⁻¹]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  unfold Axis.tail
  rw [sum_comm (s := range s),Finset.mul_sum]
  apply sum_le_sum
  intro t _
  rw [κmean,Pi.smul_apply,smul_eq_mul,Finset.sum_apply]
  exact mean_sq _ h.hs


theorem guard_bound (hT : 100*C.T^2*ε ≤ δ) : Form.eval C.Z₀ C.b.ofLp ≤ δ*C.ρ := by
  have hw : (1:ℝ) ≤ w := by exact_mod_cast h.hw
  have hp := C.rho_pos
  have h1 : (w:ℝ)⁻¹ ≤ ε*C.ρ := by
    have hh := h.decay
    rw [div_le_iff₀ (by positivity),← mul_assoc] at hh
    rwa [inv_le_iff_one_le_mul₀ (by positivity : 0 < (w:ℝ))]
  have he : Even Q := by rw [C.period]; exact ⟨16*n, by ring⟩
  have hh := h.profile.guards_bound he C.sites C.m2 C.subset C.T
  rw [← h.shape] at hh
  rw [C.eval_Z₀]
  apply hh.trans
  calc
    _ ≤ 100 * C.T^2 / (w:ℝ) := div_le_div_of_nonneg_left (by positivity)
      (by positivity) (by nlinarith)
    _ ≤ 100 * C.T^2 * (ε*C.ρ) := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ _ := by rw [← mul_assoc];exact mul_le_mul_of_nonneg_right hT hp.le

theorem divisor : A ∣ Q := by
  rw [C.period]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h.divides _) _

theorem mask_bound (x : Vec (2*n)) :
    C.T^2 * ‖Dyadic.C A (twist (Scalar.mask Q n) x)‖^2 ≤ Form.eval C.Z₀ x.ofLp := by
  obtain ⟨l,hA,hl⟩ := h.guard
  rw [C.eval_Z₀,hA]
  exact guards_coarse C.nonempty hl (hA ▸ dvd_mul_of_dvd_right h.divides 2) C.T x

theorem ratio_le (i : ℕ) (hi : i < s) : ((A:ℝ)+1)/H i ≤ 2*ε := by
  have hA' : (1:ℝ) ≤ A := by exact_mod_cast h.hA
  have hhi := (h.scale i hi).1
  have hh := h.ratio i hi
  rw [div_le_iff₀ (mul_pos (by positivity) C.rho_pos)] at hh
  have hl := mul_le_of_le_one_right (mul_nonneg h.positive.le (Nat.cast_nonneg (H i))) C.rho_bound
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem mod_error (x : Vec (2*n)) :
    let v := insertAt (punctured Q n) x
    countNorm 2 (convolve (κmean Q a s H) v-high s a H v) ≤
      2 * Scalar.D a * (‖Dyadic.C A (twist (Scalar.mask Q n) x)‖ + 2*ε * ‖x‖) := by
  intro v
  have he : Even Q := by rw [C.period]; exact ⟨16*n,by ring⟩
  rw [Cycle.conv_mean,high,← smul_sub,← sum_sub_distrib]
  apply Cycle.norm_mean h.hs
  intro i hi
  apply (Cycle.compare_alternating he C.axis_period (h.scale i hi).1 (h.big i hi)
    h.hA h.divides h.divisor a x).trans
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (h.ratio_le i hi) (norm_nonneg _)))
    (by unfold Scalar.D; positivity)

theorem power_bound (x : Vec (2*n)) :
    countNorm 2 (high s a H (insertAt (punctured Q n) x)) ≤ 2^a * ‖x‖ := by
  apply Cycle.norm_mean h.hs
  intro i hi
  exact (Cycle.ordinary_bound (h.scale i hi).1 _ _).trans_eq
    (by rw [Cycle.insert_norm (Cycle.punctured_inj C.axis_period)])

end AxisSetup

def surcharge (a : ℕ) : ℝ := 2 * Scalar.D a * (3^a+2^a)

theorem surcharge_pos (a : ℕ) : 0 < surcharge a := by unfold surcharge Scalar.D; positivity

theorem AxisSetup.compare {C : Config k n r Q} (h : C.AxisSetup H s a w A ε)
    (hT : 2*surcharge a ≤ δ*C.T) (hε : 4*surcharge a*ε ≤ δ)
    (x : Vec (2*n)) :
    let v := insertAt (punctured Q n) x
    |countNorm 2 (convolve (κmean Q a s H) v)^2 - countNorm 2 (high s a H v)^2| ≤
      δ * (‖x‖^2+Form.eval C.Z₀ x.ofLp) := by
  intro v
  let y := convolve (κmean Q a s H) v
  let z := high s a H v
  let B := ‖Dyadic.C A (twist (Scalar.mask Q n) x)‖
  let X := ‖x‖
  have hpos := h.positive
  have hs := surcharge_pos a
  have hhz := h.mask_bound x
  have hT' := C.Tpos
  have hx : 0 ≤ X := norm_nonneg _
  have hb : 0 ≤ B := norm_nonneg _
  have hu : countNorm 2 y + countNorm 2 z ≤ (3^a+2^a)*X := by
    rw [add_mul]
    exact add_le_add ((h.norm v).trans_eq
      (by unfold v;rw [Cycle.insert_norm (Cycle.punctured_inj C.axis_period)])) (h.power_bound x)
  have he : |countNorm 2 y - countNorm 2 z| ≤ countNorm 2 (y-z) := by
    rw [← Cycle.vec_norm,← Cycle.vec_norm,← Cycle.vec_norm,Cycle.vec_sub]
    exact abs_norm_sub_norm_le _ _
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (countNorm_nonneg _ _) (countNorm_nonneg _ _))]
  apply (mul_le_mul hu (he.trans (h.mod_error x)) (abs_nonneg _) (by positivity)).trans
  change (3^a+2^a)*X * (2 * Scalar.D a * (B + 2*ε * X)) ≤ δ * (X^2+_)
  have h1 : surcharge a * B * X ≤ δ/2 * (X^2 + Form.eval C.Z₀ x.ofLp) := by
    have h2 : C.T^2 * B^2 ≤ Form.eval C.Z₀ x.ofLp := hhz
    have h3 : C.T * B * X ≤ X^2 + Form.eval C.Z₀ x.ofLp := by
      nlinarith [sq_nonneg (C.T * B-X), sq_nonneg X]
    have hd : 0 ≤ δ := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right hT (mul_nonneg hb hx),
      mul_le_mul_of_nonneg_left h3 hd]
  have h2 := mul_le_mul_of_nonneg_right hε (sq_nonneg X)
  have hd : 0 ≤ δ := by nlinarith
  have h3 := mul_nonneg hd (Form.eval_nonneg C.Z₀_nonneg x.ofLp)
  unfold surcharge at h1 h2
  linarith only [h1,h2,h3]

end SCSUpdate.SharpModel.Config
