module

public import Lean_Code.Update.ChannelsBasic

@[expose] public section

/-! Four exact phase readings per lattice point. Their common rotation q
may depend on that point. The mean decodes the real entry and twice the
first complex moment decodes the complex entry. -/
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter
open scoped ENNReal Topology
namespace SCSUpdate.Channels

open scoped ComplexConjugate

abbrev Pair := ℂ × ℝ

def root : Fin 4 → ℂ := ![1, -1, Complex.I, -Complex.I]

theorem root_norm (b : Fin 4) : ‖root b‖ = 1 := by
  fin_cases b <;> simp [root]

def signal (z : ℂ) : Pair →ₗ[ℝ] ℝ where
  toFun y := y.2 + (conj z * y.1).re
  map_add' x y := by simp [mul_add]; ring
  map_smul' t x := by
    simp [Complex.real_smul, Complex.mul_re, Complex.mul_im]
    ring

def moment (z : ℂ) : ℝ →ₗ[ℝ] Pair where
  toFun t := ((2*t) • z, t)
  map_add' x y := by simp [mul_add, add_smul]
  map_smul' t x := by
    simp
    ring

theorem re_le {z : ℂ} (hz : ‖z‖ = 1) (u : ℂ) : |(conj z * u).re| ≤ ‖u‖ :=
  (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, Complex.norm_conj, hz, one_mul])

theorem signal_bound {z : ℂ} (hz : ‖z‖ = 1) {u : ℂ} {a : ℝ} (ha : ‖u‖ ≤ a) :
    0 ≤ signal z (u,a) ∧ signal z (u,a) ≤ 2*a := by
  have he := abs_le.mp ((re_le hz u).trans ha)
  change 0 ≤ a + (conj z * u).re ∧ a + (conj z * u).re ≤ 2*a
  constructor <;> linarith

theorem signal_power {z : ℂ} (hz : ‖z‖ = 1) (y : Pair) {r : ℝ} (hr : 0 < r) :
    |signal z y|^r ≤ (2 : ℝ)^r * (‖y.1‖^r + |y.2|^r) := by
  have h : |signal z y| ≤ |y.2| + ‖y.1‖ :=
    (abs_add_le _ _).trans (add_le_add le_rfl (re_le hz _))
  rcases le_total |y.2| ‖y.1‖ with hl | hl
  · have hs := Real.rpow_le_rpow (abs_nonneg _) (show |signal z y| ≤ 2 * ‖y.1‖ by linarith) hr.le
    rw [Real.mul_rpow (by norm_num) (norm_nonneg _)] at hs
    exact hs.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity))
  · have hs := Real.rpow_le_rpow (abs_nonneg _) (show |signal z y| ≤ 2 * |y.2| by linarith) hr.le
    rw [Real.mul_rpow (by norm_num) (abs_nonneg _)] at hs
    exact hs.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity))

theorem four_inv {q : ℂ} (hq : ‖q‖ = 1) (y : Pair) :
    ∑ b : Fin 4, moment (q * root b) (signal (q * root b) y) = (4 : ℝ) • y := by
  have h : q.re * q.re + q.im * q.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hq, one_pow]
  rw [Fin.sum_univ_four]
  apply Prod.ext
  · apply Complex.ext
    · simp [root, moment, signal, Complex.mul_re, Complex.mul_im]
      linear_combination 4*y.1.re*h
    · simp [root, moment, signal, Complex.mul_re, Complex.mul_im]
      linear_combination 4*y.1.im*h
  · simp [root, moment, signal, Complex.mul_re, Complex.mul_im]
    ring

theorem four_sq {q : ℂ} (hq : ‖q‖ = 1) (y : Pair) :
    ∑ b : Fin 4, |signal (q * root b) y|^2 =
      (4 : ℝ) * (‖y.1‖^2 / 2 + |y.2|^2) := by
  have h : q.re * q.re + q.im * q.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hq, one_pow]
  rw [Fin.sum_univ_four]
  simp [root, signal, Complex.mul_re, Complex.mul_im, sq_abs, Complex.sq_norm, Complex.normSq_apply]
  linear_combination 2*(y.1.re^2 + y.1.im^2)*h

abbrev Readings (β : Type) := β × Fin 4

def count (β : Type) [Fintype β] : ℝ := Fintype.card (Readings β)

theorem count_pos (β : Type) [Fintype β] [Nonempty β] : 0 < count β := by
  unfold count
  positivity

variable {β : Type} [Fintype β] [Nonempty β]

def spin (q : β → ℂ) (i : Readings β) := q i.1 * root i.2

omit [Fintype β] [Nonempty β] in
theorem spin_norm {q : β → ℂ} (hq : ∀ i, ‖q i‖ = 1) (i : Readings β) :
    ‖spin q i‖ = 1 := by rw [spin, norm_mul, hq, root_norm, one_mul]

def encode (q : β → ℂ) (m r : ℝ) : Pair →ₗ[ℝ] (Readings β → ℝ) :=
  (m ^ r⁻¹)⁻¹ • LinearMap.pi (fun i => signal (spin q i))

def decode (q : β → ℂ) (m r : ℝ) : (Readings β → ℝ) →ₗ[ℝ] Pair :=
  (m ^ r⁻¹ / count β) • ∑ i, (moment (spin q i)).comp (LinearMap.proj i)

omit [Fintype β] [Nonempty β] in
theorem encode_apply (q : β → ℂ) (m r : ℝ) (y : Pair) (i : Readings β) :
    encode q m r y i = (m ^ r⁻¹)⁻¹ * signal (spin q i) y := rfl

omit [Nonempty β] in
theorem decode_apply (q : β → ℂ) (m r : ℝ) (x : Readings β → ℝ) :
    decode q m r x = (m ^ r⁻¹ / count β) • ∑ i, moment (spin q i) (x i) := by
  simp [decode, LinearMap.sum_apply]

variable {q : β → ℂ} {m r : ℝ}

theorem left_inv (hq : ∀ i, ‖q i‖ = 1) (hm : 0 < m) (r : ℝ) (y : Pair) :
    decode q m r (encode q m r y) = y := by
  have he : ∑ i, moment (spin q i) (signal (spin q i) y) = count β • y := by
    rw [Fintype.sum_prod_type]
    simp only [spin, four_inv (hq _), Finset.sum_const, Finset.card_univ, count, Readings,
      Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul]
  rw [decode_apply]
  simp only [encode_apply, ← smul_eq_mul, map_smul, ← Finset.smul_sum, he, smul_smul]
  have hc := count_pos β
  rw [smul_eq_mul, smul_eq_mul, mul_assoc, show (m ^ r⁻¹ / count β) * ((m ^ r⁻¹)⁻¹ * count β) = 1 by field_simp, one_smul]

theorem encode_power (hq : ∀ i, ‖q i‖ = 1) (hm : 0 < m) (hr : 0 < r) (y : Pair) :
    ∑ i, m / count β * |encode q m r y i| ^ r ≤
      (3 : ℝ)^r * (‖y.1‖^r + |y.2|^r) := by
  have hc := count_pos β
  have he (i : Readings β) : m / count β * |encode q m r y i| ^ r =
      (count β)⁻¹ * |signal (spin q i) y| ^ r := by
    rw [encode_apply, abs_mul, abs_of_pos (by positivity : 0 < (m ^ r⁻¹)⁻¹),
      Real.mul_rpow (by positivity) (abs_nonneg _), Real.inv_rpow (Real.rpow_nonneg hm.le r⁻¹),
      Real.rpow_inv_rpow hm.le hr.ne']
    field_simp
  calc
    _ ≤ ∑ _ : Readings β, (count β)⁻¹ * ((3 : ℝ)^r * (‖y.1‖^r + |y.2|^r)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [he]
      refine mul_le_mul_of_nonneg_left ((signal_power (spin_norm hq i) y hr).trans ?_)
        (by positivity)
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by norm_num) (by norm_num) hr.le)
        (by positivity)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_inv_cancel_left₀ hc.ne' _

theorem encode_sq (hq : ∀ i, ‖q i‖ = 1) (hm : 0 < m) (y : Pair) :
    ∑ i, m / count β * |encode q m 2 y i| ^ 2 = ‖y.1‖^2 / 2 + |y.2|^2 := by
  have hc := count_pos β
  have he : ∑ i, |signal (spin q i) y| ^ 2 =
      count β * (‖y.1‖^2 / 2 + |y.2|^2) := by
    rw [Fintype.sum_prod_type]
    simp only [spin, four_sq (hq _), Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      count, Readings, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat, mul_assoc]
  have hm' : (m ^ (2 : ℝ)⁻¹)^2 = m := by
    simpa using Real.rpow_inv_rpow hm.le (by norm_num : (2 : ℝ) ≠ 0)
  simp only [encode_apply, abs_mul, mul_pow, sq_abs, inv_pow, hm', ← Finset.mul_sum]
  simp only [sq_abs] at he
  rw [he]
  field_simp

theorem decode_power (hq : ∀ i, ‖q i‖ = 1) (hm : 0 < m) (hr : 1 ≤ r)
    (x : Readings β → ℝ) :
    ‖(decode q m r x).1‖^r + |(decode q m r x).2|^r ≤
      (3 : ℝ)^r * ∑ i, m / count β * |x i|^r := by
  have hc := count_pos β
  let a := m ^ r⁻¹ / count β
  have ha : 0 < a := by unfold a; positivity
  have h₁ : ‖(decode q m r x).1‖ ≤ a * (2 * ∑ i, |x i|) := by
    rw [decode_apply, Prod.smul_fst, Prod.fst_sum, norm_smul, Real.norm_of_nonneg ha.le]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) ha.le
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    change ‖(2 * x i) • spin q i‖ ≤ _
    rw [norm_smul, spin_norm hq, mul_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  have h₂ : |(decode q m r x).2| ≤ a * ∑ i, |x i| := by
    rw [decode_apply, Prod.smul_snd, Prod.snd_sum, smul_eq_mul, abs_mul, abs_of_pos ha]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) ha.le
  let b := ∑ i, (count β)⁻¹ * |x i|
  have hb : 0 ≤ b := by unfold b; positivity
  have hsum : ∑ _ : Readings β, (count β)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hc.ne'
  have hj : b^r ≤ ∑ i, (count β)⁻¹ * |x i|^r :=
    Real.rpow_arith_mean_le_arith_mean_rpow _ _ _ (fun _ _ => by positivity) hsum
      (fun _ _ => abs_nonneg _) hr
  have hv : ‖(decode q m r x).1‖ + |(decode q m r x).2| ≤ 3 * (m ^ r⁻¹ * b) := by
    refine (add_le_add h₁ h₂).trans_eq ?_
    unfold a b
    rw [← Finset.mul_sum]
    ring
  calc
    _ ≤ (‖(decode q m r x).1‖ + |(decode q m r x).2|)^r :=
      Real.add_rpow_le_rpow_add (norm_nonneg _) (abs_nonneg _) hr
    _ ≤ (3 * (m ^ r⁻¹ * b))^r :=
      Real.rpow_le_rpow (by positivity) hv (zero_le_one.trans hr)
    _ = (3 : ℝ)^r * (m * b^r) := by
      rw [Real.mul_rpow (by norm_num) (by positivity), Real.mul_rpow (by positivity) hb,
        Real.rpow_inv_rpow hm.le (zero_lt_one.trans_le hr).ne']
    _ ≤ _ := by
      rw [← Finset.mul_sum, div_eq_mul_inv, mul_assoc m]
      rw [← Finset.mul_sum] at hj
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hj hm.le) (by positivity)

end SCSUpdate.Channels
