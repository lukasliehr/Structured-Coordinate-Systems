module

public import Lean_Code.ShowcaseProofs.D.CyclicCutConvolution

@[expose] public section

/-! Scalar and mean-zero coordinates at one position (Showcase-D, lem:tauR). -/

noncomputable section

open Finset
open scoped ENNReal

namespace ShowcaseProofs.D

variable {K : Type*} [Fintype K] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Divide the coordinate sum by the sum of the fixed reproducing vector. -/
def positionScalar (c : FiniteLp K ℝ p) : FiniteLp K ℝ p →ₗ[ℝ] ℝ where
  toFun b := (∑ k, b k) / (∑ k, c k)
  map_add' a b := by
    simp only [lp.coeFn_add, Pi.add_apply, sum_add_distrib, add_div]
  map_smul' a b := by
    simp only [RingHom.id_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ← mul_sum, mul_div_assoc]

def positionResidual (c : FiniteLp K ℝ p) : FiniteLp K ℝ p →ₗ[ℝ] FiniteLp K ℝ p :=
  LinearMap.id - (positionScalar c).smulRight c

@[simp] theorem positionResidual_apply (c b : FiniteLp K ℝ p) :
    positionResidual c b = b - positionScalar c b • c := rfl

theorem positionScalar_self (c : FiniteLp K ℝ p) (hc : (∑ k, c k) ≠ 0) :
    positionScalar c c = 1 := div_self hc

theorem positionResidual_sum_zero (c b : FiniteLp K ℝ p) (hc : (∑ k, c k) ≠ 0) :
    ∑ k, positionResidual c b k = 0 := by
  simp only [positionResidual_apply, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, sum_sub_distrib, ← mul_sum]
  change (∑ k, b k) - ((∑ k, b k) / (∑ k, c k)) * (∑ k, c k) = 0
  rw [div_mul_cancel₀ _ hc, sub_self]

theorem positionResidual_fix (c b : FiniteLp K ℝ p) (hb : (∑ k, b k) = 0) :
    positionResidual c b = b := by
  rw [positionResidual_apply]
  change b - ((∑ k, b k) / (∑ k, c k)) • c = b
  simp [hb]

theorem position_reconstruct (c b : FiniteLp K ℝ p) :
    positionResidual c b + positionScalar c b • c = b := by simp

/-- The vector X has its residual on the original positions and one extra scalar slot. -/
def positionNormMap (c : FiniteLp K ℝ p) (w : ℝ) (b : FiniteLp K ℝ p) :
    FiniteLp (Option K) ℝ p :=
  ⟨fun i => i.elim (w * positionScalar c b) (positionResidual c b), Memℓp.all _⟩

theorem positionNormMap_rpow (hp : 0 < p.toReal) (c b : FiniteLp K ℝ p) (w : ℝ) :
    ‖positionNormMap c w b‖ ^ p.toReal =
      ‖positionResidual c b‖ ^ p.toReal + |w * positionScalar c b| ^ p.toReal := by
  rw [lp.norm_rpow_eq_tsum hp, lp.norm_rpow_eq_tsum hp, tsum_fintype, tsum_fintype,
    Fintype.sum_option]
  change ‖w * positionScalar c b‖ ^ p.toReal +
    (∑ i : K, ‖positionResidual c b i‖ ^ p.toReal) = _
  rw [Real.norm_eq_abs, add_comm]

theorem abs_positionScalar_le (hp : 0 < p.toReal) {q : ℝ} (hpq : p.toReal.HolderConjugate q)
    (c b : FiniteLp K ℝ p) :
    |positionScalar c b| ≤ (Fintype.card K : ℝ) ^ (1 / q) / |∑ k, c k| * ‖b‖ := by
  have hsum : |∑ k, b k| ≤ (Fintype.card K : ℝ) ^ (1 / q) * ‖b‖ := by
    calc
      _ ≤ ∑ k, |b k| := abs_sum_le_sum_abs _ _
      _ = ∑ k, (1 : ℝ) * |b k| := by simp
      _ ≤ (∑ k : K, (1 : ℝ) ^ q) ^ (1 / q) *
          (∑ k, |b k| ^ p.toReal) ^ (1 / p.toReal) :=
        Real.inner_le_Lp_mul_Lq_of_nonneg _ hpq.symm (fun _ _ => zero_le_one) (fun _ _ => abs_nonneg _)
      _ = _ := by rw [lp.norm_eq_tsum_rpow hp, tsum_fintype]; simp [Real.norm_eq_abs]
  change |(∑ k, b k) / (∑ k, c k)| ≤ _
  rw [abs_div, ← mul_div_right_comm]
  exact div_le_div_of_nonneg_right hsum (abs_nonneg _)

theorem abs_le_three_positionNorm (c b : FiniteLp K ℝ p) (w : ℝ) (hw : 1 ≤ w)
    (hc : ∀ k, |c k| ≤ 2) (i : K) :
    |b i| ≤ 3 * ‖positionNormMap c w b‖ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  let X := positionNormMap c w b
  have hres : |positionResidual c b i| ≤ ‖X‖ := by
    have h := lp.norm_apply_le_norm hp0 X (some i)
    change ‖positionResidual c b i‖ ≤ ‖X‖ at h
    rwa [Real.norm_eq_abs] at h
  have hs : |positionScalar c b| ≤ ‖X‖ := by
    have h := lp.norm_apply_le_norm hp0 X none
    change ‖w * positionScalar c b‖ ≤ ‖X‖ at h
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (zero_le_one.trans hw)] at h
    exact (le_mul_of_one_le_left (abs_nonneg _) hw).trans h
  have he := congrArg (fun f : FiniteLp K ℝ p => f i) (position_reconstruct c b)
  change positionResidual c b i + positionScalar c b * c i = b i at he
  rw [← he]
  calc
    _ ≤ |positionResidual c b i| + |positionScalar c b * c i| := abs_add_le _ _
    _ ≤ ‖X‖ + ‖X‖ * 2 := by
      rw [abs_mul]
      exact add_le_add hres (mul_le_mul hs (hc i) (abs_nonneg _) (norm_nonneg _))
    _ = _ := by ring

theorem norm_positionResidual_le (c b : FiniteLp K ℝ p) :
    ‖positionResidual c b‖ ≤ ‖b‖ + |positionScalar c b| * ‖c‖ := by
  rw [positionResidual_apply]
  exact (norm_sub_le _ _).trans_eq (by rw [norm_smul, Real.norm_eq_abs])

theorem norm_le_positionResidual_add (c b : FiniteLp K ℝ p) :
    ‖b‖ ≤ ‖positionResidual c b‖ + |positionScalar c b| * ‖c‖ := by
  calc
    ‖b‖ = ‖positionResidual c b + positionScalar c b • c‖ := by rw [position_reconstruct]
    _ ≤ _ := (norm_add_le _ _).trans_eq (by rw [norm_smul, Real.norm_eq_abs])

theorem norm_positionNormMap_le_sum (hp : 0 < p.toReal) (c b : FiniteLp K ℝ p) (w : ℝ) :
    ‖positionNormMap c w b‖ ≤ ‖positionResidual c b‖ + |w * positionScalar c b| := by
  let R : FiniteLp (Option K) ℝ p :=
    ⟨fun i => i.elim 0 (positionResidual c b), Memℓp.all _⟩
  let S : FiniteLp (Option K) ℝ p :=
    ⟨fun i => i.elim (w * positionScalar c b) (fun _ => 0), Memℓp.all _⟩
  have hR : ‖R‖ = ‖positionResidual c b‖ := by
    have he : ‖R‖ ^ p.toReal = ‖positionResidual c b‖ ^ p.toReal := by
      rw [lp.norm_rpow_eq_tsum hp, lp.norm_rpow_eq_tsum hp, tsum_fintype, tsum_fintype,
        Fintype.sum_option]
      change ‖(0 : ℝ)‖ ^ p.toReal + (∑ i, ‖positionResidual c b i‖ ^ p.toReal) = _
      simp [Real.zero_rpow hp.ne']
    exact le_antisymm ((Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hp).mp he.le)
      ((Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hp).mp he.ge)
  have hS : ‖S‖ = |w * positionScalar c b| := by
    have he : ‖S‖ ^ p.toReal = |w * positionScalar c b| ^ p.toReal := by
      rw [lp.norm_rpow_eq_tsum hp, tsum_fintype, Fintype.sum_option]
      change ‖w * positionScalar c b‖ ^ p.toReal + (∑ _ : K, ‖(0 : ℝ)‖ ^ p.toReal) = _
      simp [Real.zero_rpow hp.ne', Real.norm_eq_abs]
    exact le_antisymm ((Real.rpow_le_rpow_iff (norm_nonneg _) (abs_nonneg _) hp).mp he.le)
      ((Real.rpow_le_rpow_iff (abs_nonneg _) (norm_nonneg _) hp).mp he.ge)
  have hsplit : positionNormMap c w b = R + S := by
    apply lp.ext
    funext i
    cases i
    · change w * positionScalar c b = 0 + w * positionScalar c b
      rw [zero_add]
    · change positionResidual c b _ = positionResidual c b _ + 0
      rw [add_zero]
  rw [hsplit]
  exact (norm_add_le _ _).trans_eq (by rw [hR, hS])

theorem norm_positionResidual_le_of_scalarNorm
    (c : FiniteLp K ℝ p) {A B : ℝ} (hB : 0 < B) (hc : ‖c‖ ≤ 4 * B)
    (hscalar : ∀ b, |positionScalar c b| ≤ A / B * ‖b‖)
    (b : FiniteLp K ℝ p) :
    ‖positionResidual c b‖ ≤ (1 + 4 * A) * ‖b‖ := by
  calc
    _ ≤ ‖b‖ + |positionScalar c b| * ‖c‖ := norm_positionResidual_le c b
    _ ≤ ‖b‖ + (A / B * ‖b‖) * (4 * B) := by
      exact add_le_add le_rfl (mul_le_mul (hscalar b) hc (norm_nonneg _)
        ((abs_nonneg _).trans (hscalar b)))
    _ = _ := by field_simp

/-- Restricting to the prefix affects the scalar and residual by the
amount predicted in lem:tauR(c). -/
theorem positionCutoff_bounds [DecidableEq K] (hp : 0 < p.toReal)
    (c b : FiniteLp K ℝ p) {A B w : ℝ} (hA : 0 ≤ A) (hB : 0 < B)
    (hw₀ : 0 ≤ w) (hw : w ≤ B) (hc : ‖c‖ ≤ 4 * B)
    (hscalar : ∀ b, |positionScalar c b| ≤ A / B * ‖b‖) (I : Finset K) :
    ‖positionNormMap c w (cycleCutoff I b)‖ ≤
        (1 + 5 * A) * (‖positionResidual c b‖ + 4 * B * |positionScalar c b|) ∧
      B * |positionScalar c (cycleCutoff I b)| ≤
        A * (‖positionResidual c b‖ + 4 * B * |positionScalar c b|) := by
  let U := ‖positionResidual c b‖ + 4 * B * |positionScalar c b|
  have hcut : ‖cycleCutoff I b‖ ≤ ‖b‖ := by
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
    refine lp.norm_mono (p := p) hp0 fun i => ?_
    rw [cycleCutoff_apply]
    split <;> simp
  have hnorm : ‖b‖ ≤ U := by
    refine (norm_le_positionResidual_add c b).trans ?_
    refine add_le_add le_rfl ?_
    rw [mul_comm (4 * B)]
    exact mul_le_mul_of_nonneg_left hc (abs_nonneg _)
  have hs := mul_le_mul_of_nonneg_left (hscalar (cycleCutoff I b)) hB.le
  have he : B * (A / B * ‖cycleCutoff I b‖) = A * ‖cycleCutoff I b‖ := by field_simp
  rw [he] at hs
  have ht : B * |positionScalar c (cycleCutoff I b)| ≤ A * U :=
    hs.trans (mul_le_mul_of_nonneg_left (hcut.trans hnorm) hA)
  refine ⟨?_, ht⟩
  calc
    _ ≤ ‖positionResidual c (cycleCutoff I b)‖ + |w * positionScalar c (cycleCutoff I b)| :=
      norm_positionNormMap_le_sum hp c (cycleCutoff I b) w
    _ ≤ (1 + 4 * A) * U + A * U := by
      rw [abs_mul, abs_of_nonneg hw₀]
      exact add_le_add
        ((norm_positionResidual_le_of_scalarNorm c hB hc hscalar _).trans
          (mul_le_mul_of_nonneg_left (hcut.trans hnorm) (by positivity)))
        ((mul_le_mul_of_nonneg_right hw (abs_nonneg _)).trans ht)
    _ = _ := by ring

end ShowcaseProofs.D
