module

public import Mathlib
public import Lean_Code.ShowcaseProofs.D.FiniteArrayDuality

@[expose] public section

/-!
# Uniform interpolation on finite counting spaces

The mixed grid and the cyclic interval estimates in the archive have a fixed
exponent. Here the spaces, and even their dimensions, may vary. Only two
endpoint constants and the distances to the endpoint exponents enter the bound.
-/

noncomputable section
namespace SCSUpdate.Lattice
open MeasureTheory Set Finset

variable {ι κ E F : Type} [Fintype ι] [Fintype κ]
variable [NormedAddCommGroup E] [NormedAddCommGroup F] {a b p C : ℝ}

/-- Use a real parameter for the exponent, keeping the underlying arrays fixed. -/
def countNorm (p : ℝ) (x : ι → E) : ℝ := (∑ i, ‖x i‖ ^ p) ^ p⁻¹

lemma countNorm_nonneg (p : ℝ) (x : ι → E) : 0 ≤ countNorm p x := by
  unfold countNorm
  positivity

lemma countNorm_rpow (hp : 0 < p) (x : ι → E) :
    countNorm p x ^ p = ∑ i, ‖x i‖ ^ p :=
  Real.rpow_inv_rpow (by positivity) hp.ne'

lemma countNorm_le_iff (hp : 0 < p) (hC : 0 ≤ C) (x : ι → E) (y : κ → F) :
    countNorm p y ≤ C * countNorm p x ↔
      ∑ i, ‖y i‖ ^ p ≤ C ^ p * ∑ i, ‖x i‖ ^ p := by
  rw [← Real.rpow_le_rpow_iff (countNorm_nonneg p y)
    (mul_nonneg hC (countNorm_nonneg _ _)) hp,
    Real.mul_rpow hC (countNorm_nonneg _ _), countNorm_rpow hp, countNorm_rpow hp]

lemma countNorm_smul {𝕜 : Type} [NormedField 𝕜] [NormedSpace 𝕜 E] (hp : 0 < p)
    (r : 𝕜) (x : ι → E) : countNorm p (r • x) = ‖r‖ * countNorm p x := by
  unfold countNorm
  simp only [Pi.smul_apply, norm_smul, Real.mul_rpow (norm_nonneg r) (norm_nonneg _),
    ← Finset.mul_sum]
  rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_rpow_inv (norm_nonneg _) hp.ne']

lemma countNorm_add_le (hp : 1 ≤ p) (x y : ι → E) :
    countNorm p (x+y) ≤ countNorm p x + countNorm p y := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  unfold countNorm
  simp only [← one_div]
  refine le_trans ?_ (Real.Lp_add_le_of_nonneg univ (f := fun i => ‖x i‖)
    (g := fun i => ‖y i‖) hp (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _))
  exact Real.rpow_le_rpow (by positivity) (sum_le_sum fun i _ =>
    Real.rpow_le_rpow (norm_nonneg _) (norm_add_le _ _) hp0.le) (by positivity)

lemma countNorm_mono (hp : 0 < p) {x : ι → E} {y : ι → F}
    (h : ∀ i, ‖x i‖ ≤ ‖y i‖) : countNorm p x ≤ countNorm p y :=
  Real.rpow_le_rpow (by positivity)
    (sum_le_sum fun i _ => Real.rpow_le_rpow (norm_nonneg _) (h i) hp.le) (by positivity)

namespace Interpolate

private def lower (r x : ℝ) := (Ioc 0 x).indicator (fun t => t ^ (r - 1))
private def upper (r x : ℝ) := (Ioi x).indicator (fun t => t ^ (r - 1))

private structure Moment (f : ℝ → ℝ) (c : ℝ) : Prop where
  integrable : Integrable f
  value : ∫ t, f t = c

private lemma Moment.sum {f : ι → ℝ → ℝ} {c : ι → ℝ} (h : ∀ i, Moment (f i) (c i)) :
    Moment (fun t => ∑ i, f i t) (∑ i, c i) := by
  refine ⟨integrable_finsetSum _ (fun i _ => (h i).integrable), ?_⟩
  rw [integral_finsetSum _ (fun i _ => (h i).integrable)]
  exact sum_congr rfl fun i _ => (h i).value

private lemma Moment.mul {f : ℝ → ℝ} {c : ℝ} (h : Moment f c) (d : ℝ) :
    Moment (fun t => d * f t) (d * c) :=
  ⟨h.integrable.const_mul _, by rw [integral_const_mul, h.value]⟩

private lemma lower_moment {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) :
    Moment (lower r x) (x ^ r / r) := by
  have hr' : -1 < r-1 := by linarith
  refine ⟨((intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mp
    (intervalIntegral.intervalIntegrable_rpow' hr')).integrable_indicator measurableSet_Ioc, ?_⟩
  rw [lower, integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hx,
    integral_rpow (Or.inl hr'), sub_add_cancel, Real.zero_rpow hr.ne', sub_zero]

private lemma input_lower {x : ℝ} (ha : 0 < a) (hap : a < p) (hx : 0 ≤ x) :
    Moment (fun t => x ^ a * lower (p-a) x t) (x ^ p / (p-a)) := by
  convert (lower_moment (sub_pos.mpr hap) hx).mul (x ^ a) using 1
  rw [← mul_div_assoc, ← Real.rpow_add_of_nonneg hx ha.le (sub_nonneg.mpr hap.le),
    add_sub_cancel]

private lemma input_upper {x : ℝ} (hp : 0 < p) (hpb : p < b) (hx : 0 ≤ x) :
    Moment (fun t => x ^ b * upper (p-b) x t) (x ^ p / (b-p)) := by
  rcases hx.eq_or_lt with rfl | hx
  · have hb := hp.trans hpb
    simp only [Real.zero_rpow hp.ne', Real.zero_rpow hb.ne', zero_mul, zero_div]
    exact ⟨integrable_zero _ _ _, integral_zero _ _⟩
  have hr : p - b - 1 < -1 := by linarith
  refine ⟨((integrableOn_Ioi_rpow_of_lt hr hx).integrable_indicator measurableSet_Ioi).const_mul _, ?_⟩
  rw [integral_const_mul, upper, integral_indicator measurableSet_Ioi, integral_Ioi_rpow_of_lt hr hx,
    sub_add_cancel, ← mul_div_assoc, mul_neg, ← Real.rpow_add hx, add_sub_cancel]
  rw [← neg_div_neg_eq, neg_neg, neg_sub]

private lemma lower_apply {x t : ℝ} (ht : 0 < t) (r : ℝ) :
    lower r x t = if t ≤ x then t ^ (r-1) else 0 := by
  simp [lower, Set.indicator, ht]

private lemma upper_apply (x t r : ℝ) :
    upper r x t = if x < t then t ^ (r-1) else 0 := by
  simp [upper, Set.indicator]

private lemma level {t z : ℝ} (ht : 0 < t) (ha : 0 < a) (hz : t ≤ z) (p : ℝ) :
    t ^ (p-1) ≤ t ^ (p-a-1) * z ^ a := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.le hz ha.le)
    (Real.rpow_nonneg ht.le (p-a-1)))
  rw [← Real.rpow_add ht, show p-a-1+a = p-1 by ring]

private lemma level_add {t : ℝ} (ht : 0 < t) (ha : 0 < a) (hb : 0 < b) (hC : 0 < C)
    (p : ℝ) (u v : F) :
    lower p (‖u + v‖ / (2*C)) t ≤ t ^ (p-a-1) * (‖u‖ / C) ^ a +
      t ^ (p-b-1) * (‖v‖ / C) ^ b := by
  rw [lower_apply ht]
  split
  · next hx =>
      have hx' := ((le_div_iff₀ (by positivity)).mp hx).trans (norm_add_le _ _)
      rcases le_or_gt t (‖u‖/C) with h | h
      · exact (level ht ha h p).trans (le_add_of_nonneg_right (by positivity))
      · have hv : t ≤ ‖v‖ / C := by
          apply (le_div_iff₀ hC).mpr
          linarith [(div_lt_iff₀ hC).mp h]
        exact (level ht hb hv p).trans (le_add_of_nonneg_left (by positivity))
  · positivity

private lemma scaled_sum (ha : 0 < a) (hC : 0 < C) (x : ι → E) (y : κ → F)
    (h : countNorm a y ≤ C * countNorm a x) :
    ∑ i, (‖y i‖ / C) ^ a ≤ ∑ i, ‖x i‖ ^ a := by
  simp only [Real.div_rpow (norm_nonneg _) hC.le, ← sum_div]
  rw [div_le_iff₀ (by positivity), mul_comm]
  exact (countNorm_le_iff ha hC.le x y).mp h

variable (T : (ι → E) → (κ → F)) (hadd : ∀ x y, T (x+y) = T x + T y)
  (hC : 0 < C) (ha : 0 < a) (hb : 0 < b)
  (hA : ∀ x, countNorm a (T x) ≤ C * countNorm a x)
  (hB : ∀ x, countNorm b (T x) ≤ C * countNorm b x)

include hadd hC ha hb hA hB in
private lemma level_sum (x : ι → E) (p t : ℝ) :
    ∑ i, lower p (‖T x i‖ / (2*C)) t ≤
      (∑ i, ‖x i‖ ^ a * lower (p-a) ‖x i‖ t) + ∑ i, ‖x i‖ ^ b * upper (p-b) ‖x i‖ t := by
  by_cases ht : 0 < t
  swap
  · have hn (i : ι) : ¬ ‖x i‖ < t := not_lt.mpr ((not_lt.mp ht).trans (norm_nonneg _))
    simp [lower, upper, Set.indicator, ht, hn]
  let X (i : ι) := if t ≤ ‖x i‖ then x i else 0
  let Y (i : ι) := if ‖x i‖ < t then x i else 0
  have he : T x = T X + T Y := by
    rw [← hadd, show X + Y = x by
      ext i
      rcases le_or_gt t ‖x i‖ with h | h
      · simp [X, Y, h, not_lt.mpr h]
      · simp [X, Y, h, not_le.mpr h]]
  rw [he]
  refine (sum_le_sum (fun i _ => level_add ht ha hb hC p (T X i) (T Y i))).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  refine add_le_add
    ((mul_le_mul_of_nonneg_left (scaled_sum ha hC X _ (hA X)) (by positivity)).trans_eq ?_)
    ((mul_le_mul_of_nonneg_left (scaled_sum hb hC Y _ (hB Y)) (by positivity)).trans_eq ?_)
  · rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [lower_apply ht]
    unfold X
    split <;> simp [mul_comm, Real.zero_rpow ha.ne']
  · rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [upper_apply]
    unfold Y
    split <;> simp [mul_comm, Real.zero_rpow hb.ne']

include hadd hC ha hA hB in
private lemma integrate (hap : a < p) (hpb : p < b) (x : ι → E) :
    ∑ i, (‖T x i‖ / (2*C)) ^ p ≤
      p * ((p-a)⁻¹ + (b-p)⁻¹) * ∑ i, ‖x i‖ ^ p := by
  have hp := ha.trans hap
  have ho := Moment.sum fun i => lower_moment hp
    (show 0 ≤ ‖T x i‖ / (2*C) by positivity)
  have hl := Moment.sum fun i => input_lower ha hap (norm_nonneg (x i))
  have hr := Moment.sum fun i => input_upper hp hpb (norm_nonneg (x i))
  have h := integral_mono ho.integrable (hl.integrable.add hr.integrable)
    (level_sum T hadd hC ha (hp.trans hpb) hA hB x p)
  rw [ho.value, integral_add' hl.integrable hr.integrable, hl.value, hr.value,
    ← sum_div, ← sum_div, ← sum_div, div_le_iff₀ hp] at h
  exact h.trans_eq (by ring)

include hadd hC ha hA hB in
/-- Uniform strong bound at all exponents separated from both endpoints. -/
theorem bound {δ : ℝ} (hd : 0 < δ) (hp : 1 ≤ p) (hpa : δ ≤ p-a) (hbp : δ ≤ b-p)
    (x : ι → E) :
    countNorm p (T x) ≤ 2*C * (1 + b * (δ⁻¹ + δ⁻¹)) * countNorm p x := by
  have hp0 := zero_lt_one.trans_le hp
  have hap := sub_pos.mp (hd.trans_le hpa)
  have hpb := sub_pos.mp (hd.trans_le hbp)
  have hb' := hp0.trans hpb
  let M := 1 + b * (δ⁻¹ + δ⁻¹)
  have hM : 1 ≤ M := le_add_of_nonneg_right (by positivity)
  have hK : p * ((p-a)⁻¹ + (b-p)⁻¹) ≤ M ^ p := by
    refine le_trans ?_ (Real.self_le_rpow_of_one_le hM hp)
    exact (mul_le_mul hpb.le (add_le_add (inv_anti₀ hd hpa)
      (inv_anti₀ hd hbp))
      (by have := sub_pos.mpr hap; have := sub_pos.mpr hpb; positivity) hb'.le).trans
      (le_add_of_nonneg_left zero_le_one)
  have h := integrate T hadd hC ha hA hB hap hpb x
  simp only [Real.div_rpow (norm_nonneg _) (by positivity : 0 ≤ 2*C), ← sum_div] at h
  have h' := (div_le_iff₀ (by positivity : 0 < (2*C) ^ p)).mp
    (h.trans (mul_le_mul_of_nonneg_right hK (by positivity)))
  have hM0 := zero_le_one.trans hM
  apply (countNorm_le_iff hp0 (mul_nonneg (by positivity) hM0) _ _).mpr
  rw [Real.mul_rpow (by positivity) hM0]
  exact h'.trans_eq (by ring)

end Interpolate

end SCSUpdate.Lattice
