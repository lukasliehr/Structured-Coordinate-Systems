module

public import Lean_Code.Update.LatticeScaleWindow

@[expose] public section

/-! Uniform power estimates throughout a fixed interpolation window. -/
noncomputable section
set_option autoImplicit false

open Filter ShowcaseProofs.D
open scoped ENNReal Topology
namespace SCSUpdate.Lattice

namespace Scale

variable {F : Scale} {p ε : ℝ} {a A B k : ℕ}

def base (a : ℕ) : ℝ := 48 * a

theorem base_one (ha : 0 < a) : 1 ≤ base a := by
  have : (1:ℝ) ≤ a := by exact_mod_cast ha
  unfold base
  linarith

theorem size_eq (k A a : ℕ) :
    (Sites.size (k^A) a : ℝ) = base a * (k:ℝ)^A := by
  unfold Sites.size Sites.radius Sites.width base
  push_cast
  ring

theorem size_ge (ha : 0 < a) (k A : ℕ) :
    (k:ℝ)^A ≤ (Sites.size (k^A) a : ℝ) := by
  rw [size_eq]
  exact le_mul_of_one_le_left (by positivity) (base_one ha)

theorem powers {x : ℝ} (ha : 0 < a) (hx : x ≤ 1) (k A : ℕ) :
    (Sites.size (k^A) a : ℝ)^x ≤ base a * (k:ℝ)^(A * x) := by
  have h := base_one ha
  rw [size_eq, Real.rpow_natCast_mul (by positivity), Real.mul_rpow (by linarith) (by positivity)]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le h hx) (by positivity)

theorem endpoint_inv (h : F.W.covers p) :
    0 < F.W.b⁻¹ ∧ F.W.b⁻¹ ≤ p⁻¹ ∧ p⁻¹ ≤ F.W.a⁻¹ ∧ F.W.a⁻¹ < 1 := by
  have ha := zero_lt_one.trans F.W.lower
  have hb := ha.trans F.W.order
  exact ⟨inv_pos.mpr hb, (inv_le_inv₀ hb (F.W.pos h)).mpr (F.W.upper_gt h).le,
    (inv_le_inv₀ (F.W.pos h) ha).mpr (F.W.lower_lt h).le, inv_lt_one_of_one_lt₀ F.W.lower⟩

theorem upper_P (h : F.W.covers p) (ha : 0 < a) (hk : 1 ≤ (k:ℝ)) (A : ℕ) :
    P (k^A) a p ≤ base a * (k:ℝ)^(A * F.W.a⁻¹) := by
  obtain ⟨_,_,h₁,h₂⟩ := endpoint_inv h
  have hb := zero_le_one.trans (base_one ha)
  exact (powers ha (h₁.trans h₂.le) k A).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hk (mul_le_mul_of_nonneg_left h₁ (by positivity))) hb)

theorem lower_P (h : F.W.covers p) (ha : 0 < a) (hk : 1 ≤ (k:ℝ)) (A : ℕ) :
    (k:ℝ)^(A * F.W.b⁻¹) ≤ P (k^A) a p := by
  obtain ⟨hb,h₁,_⟩ := endpoint_inv h
  unfold P
  rw [Real.rpow_natCast_mul (by positivity)]
  exact (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hk) h₁).trans
    (Real.rpow_le_rpow (by positivity) (size_ge ha k A) (hb.le.trans h₁))

theorem E_one (h : F.W.covers p) (ha : 0 < a) (hk : 1 ≤ (k:ℝ)) (A : ℕ) :
    1 ≤ F.E (k^A) a p := by
  exact Real.one_le_rpow ((one_le_pow₀ hk).trans (size_ge ha k A))
    (sub_nonneg.mpr (F.ha'.le.trans (endpoint_inv h).2.1))

theorem upper_T (F : Scale) (hk : 0 < k) (p : ℝ) :
    F.T k p ≤ (k:ℝ)^(1 - p⁻¹ - F.ν) := by
  let : NeZero k := ⟨hk.ne'⟩
  have h := (one_sub_cycleDamping_bounds k).2
  unfold T
  rw [Real.rpow_sub (by positivity) (1 - p⁻¹) F.ν, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have he := Real.rpow_le_rpow (sub_pos.mpr (cycleDamping_lt_one k)).le h F.hv.le
  rwa [one_div, Real.inv_rpow (by positivity)] at he

theorem lower_T (h : F.W.covers p) (hk : 1 ≤ (k:ℝ)) :
    (k:ℝ)^(1 - F.W.a⁻¹ - F.ν) / 2 ≤ F.T k p := by
  have hp := zero_lt_one.trans_le hk
  let : NeZero k := ⟨by exact_mod_cast hp.ne'⟩
  have ha := inv_pos.mpr (zero_lt_one.trans F.W.lower)
  have hv : F.ν ≤ 1 := by linarith [F.hv']
  have ht := Real.rpow_le_rpow (by positivity) (one_sub_cycleDamping_bounds k).1 F.hv.le
  rw [one_div, Real.inv_rpow (by positivity), Real.mul_rpow (by norm_num) hp.le] at ht
  have he := (inv_le_inv₀ (by positivity) (by positivity)).mpr
    (mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by norm_num : (1:ℝ) ≤ 2) hv)
      (Real.rpow_nonneg hp.le F.ν))
  rw [Real.rpow_sub hp (1 - F.W.a⁻¹)]
  calc
    _ = (k:ℝ)^(1 - F.W.a⁻¹) * (2 * (k:ℝ)^F.ν)⁻¹ := by ring
    _ ≤ _ := mul_le_mul (Real.rpow_le_rpow_of_exponent_le hk
      (sub_le_sub_left (endpoint_inv h).2.2.1 1)) (he.trans ht) (by positivity) (by positivity)

theorem E_le_T (h : F.W.covers p) (ha : 0 < a) (hk : 1 ≤ (k:ℝ))
    (hsmall : (2 * base a) * (k:ℝ)^(A * (F.W.a⁻¹ - F.α) - (1 - F.W.a⁻¹ - F.ν)) ≤ 1) :
    F.E (k^A) a p ≤ F.T k p := by
  have hp := zero_lt_one.trans_le hk
  obtain ⟨_,_,hu,hu'⟩ := endpoint_inv h
  have hs : 1 ≤ (Sites.size (k^A) a : ℝ) := (one_le_pow₀ hk).trans (size_ge ha k A)
  refine (Real.rpow_le_rpow_of_exponent_le hs (sub_le_sub hu le_rfl)).trans ?_
  refine (powers ha (by linarith [F.ha] : F.W.a⁻¹ - F.α ≤ 1) k A).trans ?_
  apply le_trans _ (lower_T h hk)
  rw [Real.rpow_sub hp, ← mul_div_assoc, div_le_iff₀ (by positivity)] at hsmall
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  linarith

theorem estimate_penalty (h : F.W.covers p) (ha : 0 < a) (hk : 1 ≤ (k:ℝ))
    (hT : 1 ≤ F.T k p) (A : ℕ) :
    F.T k p ^ F.d / P (k^A) a p ≤
      (k:ℝ)^((1 - F.W.b⁻¹ - F.ν) * F.d - A * F.W.b⁻¹) := by
  have hp := zero_lt_one.trans_le hk
  have hk' : 0 < k := by exact_mod_cast hp
  have hu := (F.upper_T hk' p).trans
    (Real.rpow_le_rpow_of_exponent_le hk (sub_le_sub
      (sub_le_sub_left (endpoint_inv h).2.1 1) le_rfl))
  rw [Real.rpow_sub hp _ (A * F.W.b⁻¹), Real.rpow_mul_natCast hp.le]
  exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (zero_le_one.trans hT) hu _)
    (by positivity) (lower_P h ha hk A)

theorem estimate_ratio (h : F.W.covers p) (ha : 0 < a) (hk : 1 ≤ (k:ℝ)) (A : ℕ) :
    (k:ℝ) / P (k^A) a p ≤ (k:ℝ)^(1 - A * F.W.b⁻¹) := by
  have hp := zero_lt_one.trans_le hk
  rw [Real.rpow_sub hp, Real.rpow_one]
  exact div_le_div_of_nonneg_left hp.le (by positivity) (lower_P h ha hk A)

theorem estimate_test (h : F.W.covers p) (ha : 0 < a) (hk : 1 ≤ (k:ℝ))
    (hT : 1 ≤ F.T k p) (A : ℕ) :
    P (k^A) a p * F.T k p ^ (F.d-1) * ((k:ℝ)^(p⁻¹-1))^F.d ≤
      base a * (k:ℝ)^(A * F.W.a⁻¹ - F.ν * F.d) := by
  have hp := zero_lt_one.trans_le hk
  have hk' : 0 < k := by exact_mod_cast hp
  have hu : F.T k p ^ (F.d-1) ≤ ((k:ℝ)^(1-p⁻¹-F.ν))^F.d :=
    (pow_le_pow_right₀ hT (Nat.sub_le _ _)).trans
      (pow_le_pow_left₀ (zero_le_one.trans hT) (F.upper_T hk' p) _)
  have hn := zero_le_one.trans (base_one ha)
  have hv := zero_le_one.trans hT
  calc
    _ ≤ base a * (k:ℝ)^(A * F.W.a⁻¹) * ((k:ℝ)^(1-p⁻¹-F.ν))^F.d *
        ((k:ℝ)^(p⁻¹-1))^F.d :=
      mul_le_mul_of_nonneg_right (mul_le_mul (upper_P h ha hk A) hu
        (by positivity) (by positivity)) (by positivity)
    _ = _ := by
      rw [mul_assoc, ← mul_pow, ← Real.rpow_add hp,
        show 1 - p⁻¹ - F.ν + (p⁻¹ - 1) = -F.ν by ring, ← Real.rpow_mul_natCast hp.le,
        neg_mul, Real.rpow_neg hp.le, mul_assoc, ← div_eq_mul_inv, ← Real.rpow_sub hp]

theorem estimate_flat (h : F.W.covers p) (ha : 0 < a) (hk : 1 ≤ (k:ℝ)) (A B : ℕ) :
    (k:ℝ) * (2 * ((↑(k^B) : ℝ) / ↑(k^A)) * P (k^A) a p) ≤
      2 * base a * (k:ℝ)^(1 + (B:ℝ) - A + A * F.W.a⁻¹) := by
  have hp := zero_lt_one.trans_le hk
  push_cast
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (upper_P h ha hk A) (by positivity)) hp.le).trans_eq ?_
  rw [Real.rpow_add hp, Real.rpow_sub hp, Real.rpow_add hp, Real.rpow_one,
    Real.rpow_natCast, Real.rpow_natCast]
  ring

theorem estimate_kernel {s : ℝ} (hs : 1 < s) (hk : 1 ≤ (k:ℝ)) (B : ℕ) :
    (k:ℝ)^2 * (2 * (2 * (↑(k^B) : ℝ))^(s⁻¹-1)) ≤ 2 * (k:ℝ)^(2 + B * (s⁻¹-1)) := by
  have hp := zero_lt_one.trans_le hk
  have hv := (inv_lt_one_of_one_lt₀ hs).le
  push_cast
  have h := Real.rpow_le_rpow_of_nonpos (pow_pos hp B)
    (show (k:ℝ)^B ≤ 2 * (k:ℝ)^B by linarith [pow_pos hp B]) (sub_nonpos.mpr hv)
  rw [Real.rpow_add hp, Real.rpow_two, Real.rpow_natCast_mul hp.le]
  nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (k:ℝ))]

theorem estimate_mass (ha : 0 < a) (hk : 1 ≤ (k:ℝ)) (A : ℕ) :
    (k:ℝ) / Sites.size (k^A) a ≤ (k:ℝ)^(1 - (A:ℝ)) := by
  have hp := zero_lt_one.trans_le hk
  rw [Real.rpow_sub hp, Real.rpow_one, Real.rpow_natCast]
  exact div_le_div_of_nonneg_left hp.le (by positivity) (size_ge ha _ _)

theorem estimate_decay {s : ℝ} (hs : 1 < s) (ha : 0 < a) (hk : 1 ≤ (k:ℝ)) (A : ℕ) :
    (Sites.size (k^A) a : ℝ)^(s⁻¹-1) ≤ (k:ℝ)^(A * (s⁻¹-1)) := by
  have hp := zero_lt_one.trans_le hk
  rw [Real.rpow_natCast_mul hp.le]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (size_ge ha _ _)
    (sub_nonpos.mpr (inv_lt_one_of_one_lt₀ hs).le)

end Scale
end SCSUpdate.Lattice
