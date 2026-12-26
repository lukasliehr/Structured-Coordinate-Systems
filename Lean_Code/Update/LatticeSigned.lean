module

public import Lean_Code.Update.LatticeTest
public import Lean_Code.Update.LatticeBoxes

@[expose] public section

/-! # Sign modulation and the product kernel -/

noncomputable section
namespace SCSUpdate.Lattice
open Finset Sites

lemma abs_parity (z : ℤ) : |(-1:ℝ)^z| = 1 := by rw [abs_zpow]; simp

lemma parity_neg (z : ℤ) : (-1:ℝ)^(-z) = (-1:ℝ)^z := by
  rw [zpow_neg]
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp (abs_parity z) with he|he <;> simp [he]

lemma parity_even (n : ℕ) : (-1:ℝ)^(2*n) = 1 := by rw [pow_mul, neg_one_sq, one_pow]

lemma digit_sign {n a : ℕ} [NeZero n] [NeZero a] (x : Site n a) :
    (-1:ℝ)^(digit x) = -parity x := by
  have hw : (withinEquiv a x.2).val = x.2.2.val + 2 * x.2.1.val :=
    finProdFinEquiv_apply_val (residues a x.2.1, residues 2 x.2.2)
  have he : (-1:ℝ) ^ index x = parity x := by
    rw [index_formula, hw, pow_add, pow_add, parity_even, width,
      show a * 2 * (x.1.2.2.val + n * x.1.1.val) =
        2 * (a * (x.1.2.2.val + n * x.1.1.val)) by ring, parity_even, mul_one, mul_one]
    rfl
  unfold digit
  split
  · simp [zpow_add₀ (by norm_num : (-1:ℝ) ≠ 0), he]
  · rw [parity_neg]
    simp [zpow_add₀ (by norm_num : (-1:ℝ) ≠ 0), he]

namespace Setup
variable {F : Scale} {s ε p H B : ℝ} (P : Setup F s ε) {r m : ℕ}

def product (z : P.Physical) : ℝ := ∏ i, P.φ (z i)
def χ (z : P.Physical) : ℝ := ∏ i, ∏ j, (-1:ℝ)^(z i j).valMinAbs
def phase (z : P.Physical) : ℝ := (-1:ℝ)^F.d * P.χ z
def positive (z : P.Physical) : ℝ := P.χ z * P.product z

lemma product_zero : P.product 0 = 1 := by simp [product, P.φ_zero]

lemma χ_abs (z : P.Physical) : |P.χ z| = 1 := by
  simp only [χ, abs_prod, abs_parity, prod_const_one]

lemma χ_zero : P.χ 0 = 1 := by simp [χ]
lemma phase_zero : P.phase 0 = (-1 : ℝ)^F.d := by rw [phase, χ_zero, mul_one]

lemma phase_abs (z : P.Physical) : |P.phase z| = 1 := by
  rw [phase, abs_mul, abs_pow, P.χ_abs]
  simp

lemma phase_sq (z : P.Physical) : P.phase z * P.phase z = 1 :=
  by rw [← sq, ← sq_abs, P.phase_abs, one_pow]

lemma positive_zero : P.positive 0 = 1 := by rw [positive, χ_zero, product_zero, one_mul]

lemma positive_nonneg (z : P.Physical) : 0 ≤ P.positive z := by
  unfold positive χ product φ
  rw [← prod_mul_distrib]
  refine prod_nonneg fun i _ => ?_
  rw [← prod_mul_distrib]
  exact prod_nonneg fun j _ => Kernel.coeff_sign P.hN P.bounds.H_pos (z i j)

lemma signs_abs (i : P.Col) : |P.signs i| = 1 := by simp [signs,parity]
lemma markerSign_abs (i : Fin m × P.Input r) : |P.markerSign i| = 1 := by
  simp [markerSign, abs_prod, signs_abs]

lemma axisMarker_apply (i : P.Array) (j : P.Dims) :
    axisMarker i j = Pi.single (i j).1 (position (i j).2) := by
  let f (h : DecidableEq P.K) : P.Arms :=
    @Pi.single P.K (fun _ => P.Z) _ h (i j).1 (position (i j).2)
  exact congrArg f (Subsingleton.elim (fun a b => Classical.propDecidable (a = b)) inferInstance)

lemma χ_marker (i : P.Array) :
    P.χ (axisMarker i) = (-1:ℝ)^F.d * (∏ j, P.signs (i j)) := by
  unfold χ
  have he (j : P.Dims) : ∏ k, (-1:ℝ)^((axisMarker i j k).valMinAbs) = (-1:ℝ)*P.signs (i j) := by
    rw [prod_eq_single (i j).1]
    · rw [P.axisMarker_apply, Pi.single_eq_same, position_val, digit_sign, neg_one_mul]
      rfl
    · intro k _ h
      simp [P.axisMarker_apply, Pi.single_eq_of_ne h]
    · simp
  simp only [he, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]

lemma support (z : P.Physical) (hz : P.product z ≠ 0) (i : P.Dims) (k : P.K) :
    (z i k).valMinAbs.natAbs ≤ 2 * radius P.n P.a := by
  have he : P.κ (z i k) ≠ 0 := fun h =>
    hz (prod_eq_zero (mem_univ i) (prod_eq_zero (mem_univ k) h))
  exact (Kernel.coeff_support P.hN P.bounds.H_pos _ he).trans (P.bounds.radius.trans
    (by omega))

lemma χ_add (x : P.Array) (z : P.Physical) (hz : P.product z ≠ 0) :
    P.χ (axisMarker x + z) = P.χ (axisMarker x) * P.χ z := by
  unfold χ
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun k _ => ?_
  rw [Pi.add_apply, Pi.add_apply, val_add_small (axisMarker_small x i k) (P.support z hz i k),
    zpow_add₀ (by norm_num : (-1:ℝ) ≠ 0)]

lemma signed (x : P.Array) (z : P.Physical) :
    (∏ j, P.signs (x j)) * P.positive (z - axisMarker x) =
      P.phase z * P.product (z - axisMarker x) := by
  rw [positive, ← mul_assoc, phase]
  by_cases hz : P.product (z-axisMarker x) = 0
  · rw [hz, mul_zero, mul_zero]
  have he := P.χ_add x (z-axisMarker x) hz
  rw [add_sub_cancel, P.χ_marker] at he
  rw [he, ← mul_assoc, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]

lemma physical_apply (x : P.Array → ℝ) (z : P.Physical) :
    P.physical x z = ∑ i, P.product (z - axisMarker i) * x i := by
  rw [physical, tensor_apply]
  refine sum_congr rfl fun i _ => ?_
  simp only [product, Pi.sub_apply, Q_single, P.axisMarker_apply]

lemma product_tail (δ : ℝ) (hδ : 0 ≤ δ)
    (hu : (1+(2*ε)^s)^F.d-1 ≤ δ^s) :
    countNorm s (fun z : P.Physical => if z = 0 then 0 else P.positive z) ≤ δ := by
  have hs := zero_lt_one.trans P.hs
  have h₁ := Bank.norm_off_zero hs P.positive P.positive_zero
  have he : countNorm s P.positive = countNorm s P.φ ^ F.d := by
    have hh : countNorm s P.positive = countNorm s P.product := by
      unfold countNorm
      simp only [positive, Real.norm_eq_abs, abs_mul, P.χ_abs, one_mul]
    rw [hh]
    unfold product
    simpa only [prod_const, card_univ, Fintype.card_fin] using
      countNorm_tensor (I := fun _ : P.Dims => P.Arms) s (fun _ => P.φ)
  rw [he, ← Real.rpow_natCast_mul (countNorm_nonneg _ _), mul_comm, Real.rpow_mul_natCast
    (countNorm_nonneg _ _)] at h₁
  have h₂ := Bank.norm_off_zero hs P.φ P.φ_zero
  have h₃ : (fun z : P.Arms => if z = 0 then 0 else P.φ z) = P.φ - Pi.single 0 1 := by
    funext z
    by_cases hz : z = 0 <;> simp [hz, P.φ_zero]
  rw [h₃] at h₂
  rw [h₂] at h₁
  rw [← Real.rpow_le_rpow_iff (countNorm_nonneg _ _) hδ hs]
  have h₄ := pow_le_pow_left₀ (add_nonneg zero_le_one (Real.rpow_nonneg (countNorm_nonneg _ _) _))
    (add_le_add_right (Real.rpow_le_rpow (countNorm_nonneg _ _) (P.φ_small le_rfl) hs.le) 1) F.d
  rw [h₁] at h₄
  linarith only [h₄,hu]

def pick (i : P.Col) : Op P.Col Unit := LinearMap.funLeft ℝ ℝ (fun _ => i)

lemma pick_mag (hp : Valid F s p) (j : P.Col) (T : Finset P.Dims) (i : P.Dims)
    (x : P.Grid → ℝ) :
    countNorm p (P.pick j (P.synth T i x)) ≤ 2 * countNorm p (P.mag p T i x) := by
  have hp0 := F.W.pos hp.covers
  rw [countNorm_unit_type hp0]
  change |P.synth T i x j| ≤ _
  by_cases hi : i ∈ T
  · rw [synth, ite_eq_left hi, LinearMap.comp_apply]
    change |P.unpad x j.1 * profile j.2| ≤ _
    rw [abs_mul, abs_of_nonneg (profile_range j.2).1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (profile_range j.2).2).trans
      ((point_le_countNorm hp0 (P.unpad x) j.1).trans (P.unpad_mag hp hi x))
  rw [synth, ite_eq_right hi, mag, ite_eq_right hi, LinearMap.id_apply]
  exact ((point_le_countNorm hp0 (P.restrictSites x) j).trans (P.restrict_norm hp0 x)).trans
    (le_mul_of_one_le_left (countNorm_nonneg _ _) (by norm_num))

lemma pick_tensor (i : P.Array) (x : P.Array → ℝ) (u : P.Dims → Unit) :
    tensor (fun j => P.pick (i j)) x u = x i := by
  rw [tensor_apply, sum_eq_single i]
  · have he (j : P.Dims) : P.pick (i j) (Pi.single (i j) 1) (u j) = 1 :=
      Pi.single_eq_same _ _
    simp only [he, prod_const_one, one_mul]
  · intro j _ hj
    obtain ⟨k,hk⟩ := Function.ne_iff.mp hj
    exact mul_eq_zero_of_left (prod_eq_zero (mem_univ k) (Pi.single_eq_of_ne hk.symm _)) _
  · simp

lemma coordinate (hp : Valid F s p) (σ : Fin r → ℝ) (H : ℝ) (x : P.Input r → ℝ) (i : P.Input r) :
    |x i| ≤ numFaces F * 2^F.d * P.W σ p H x := by
  have he := P.entire hp σ H (fun j => P.pick (i.1 j)) (fun _ => 2)
    (fun _ => by norm_num) (fun T j v _ => P.pick_mag hp _ T j v) x
  rw [prod_const, card_univ, Fintype.card_fin] at he
  have h := (point_le_countNorm (F.W.pos hp.covers) _ ((fun _ => ()),i.2)).trans he
  rw [left_apply, P.pick_tensor, Real.norm_eq_abs] at h
  exact h

end Setup
end SCSUpdate.Lattice
