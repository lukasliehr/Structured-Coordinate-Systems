module

public import Lean_Code.Update.LatticeGrid

@[expose] public section

/-! # Counting norm duality for real arrays -/

noncomputable section
namespace SCSUpdate.Lattice
open Finset
variable {ι κ : Type} [Fintype ι] [Fintype κ] {p q C : ℝ}

lemma countNorm_one (p : ℝ) : countNorm p (fun _ : ι => (1 : ℝ)) = (Fintype.card ι : ℝ) ^ p⁻¹ := by
  simp [countNorm]

lemma countNorm_unit [DecidableEq ι] (hp : 0 < p) (j : ι) :
    countNorm p (Pi.single j (1 : ℝ)) = 1 := by
  unfold countNorm
  rw [sum_eq_single j]
  · simp
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi, Real.zero_rpow hp.ne']
  · simp

lemma point_le_countNorm {E : Type} [NormedAddCommGroup E] (hp : 0 < p)
    (x : ι → E) (i : ι) : ‖x i‖ ≤ countNorm p x := by
  rw [← Real.rpow_le_rpow_iff (norm_nonneg _) (countNorm_nonneg _ _) hp, countNorm_rpow hp]
  exact single_le_sum (f := fun i => ‖x i‖ ^ p) (fun _ _ => by positivity) (mem_univ i)

lemma holder (h : p.HolderConjugate q) (x y : ι → ℝ) :
    ∑ i, x i * y i ≤ countNorm p x * countNorm q y := by
  simpa only [one_div, countNorm, Real.norm_eq_abs] using Real.inner_le_Lp_mul_Lq univ x y h

lemma abs_sum_le_countNorm (h : p.HolderConjugate q) (x : ι → ℝ) :
    |∑ i, x i| ≤ (Fintype.card ι : ℝ) ^ q⁻¹ * countNorm p x := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa [countNorm, Real.norm_eq_abs] using holder h.symm (fun _ => 1) (fun i => |x i|)

lemma countNorm_le_pair (h : p.HolderConjugate q) (hC : 0 ≤ C) (x : ι → ℝ)
    (hy : ∀ y : ι → ℝ, ∑ i, x i * y i ≤ C * countNorm q y) :
    countNorm p x ≤ C := by
  let y (i : ι) := |x i| ^ (p-2) * x i
  have he (i : ι) : x i * y i = ‖x i‖ ^ p := by
    unfold y
    rcases eq_or_ne (x i) 0 with hz | hz
    · simp [hz, Real.zero_rpow h.pos.ne']
    rw [mul_left_comm, ← sq, ← sq_abs, Real.norm_eq_abs, ← Real.rpow_natCast,
      ← Real.rpow_add (abs_pos.mpr hz)]
    norm_num
  have hf (i : ι) : ‖y i‖ ^ q = ‖x i‖ ^ p := by
    have hu : ‖y i‖ = |x i| ^ (p-1) := by
      unfold y
      rcases eq_or_ne (x i) 0 with hz | hz
      · simp [hz, Real.zero_rpow h.sub_one_ne_zero]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        ← Real.rpow_add_one (abs_ne_zero.mpr hz), show p-2+1=p-1 by ring]
    rw [hu, ← Real.rpow_mul (abs_nonneg _), h.sub_one_mul_conj, Real.norm_eq_abs]
  have hm := hy y
  simp only [he, countNorm, hf] at hm
  let S := ∑ i, ‖x i‖ ^ p
  have hn : 0 ≤ S := sum_nonneg fun _ _ => by positivity
  change S ^ p⁻¹ ≤ C
  rcases hn.eq_or_lt with hz | hz
  · rw [← hz, Real.zero_rpow h.inv_pos.ne']
    exact hC
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hz q⁻¹)
  rw [← Real.rpow_add hz, h.inv_add_inv_eq_one, Real.rpow_one]
  exact hm

variable [DecidableEq ι]

/-- Transpose relative to counting measure. -/
def transpose (T : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)) : (κ → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun x i := ∑ j, x j * T (Pi.single i 1) j
  map_add' x y := by funext i; simp [add_mul, sum_add_distrib]
  map_smul' a x := by funext i; simp [mul_sum, mul_assoc]

lemma transpose_pair (T : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)) (x : κ → ℝ) (y : ι → ℝ) :
    ∑ i, transpose T x i * y i = ∑ j, x j * T y j := by
  have he : T y = ∑ i, y i • T (Pi.single i 1) := by
    simp_rw [← map_smul]
    rw [← map_sum]
    congr 1
    funext j
    simp [Finset.sum_apply, Pi.single_apply, mul_ite]
  change ∑ i, (∑ j, x j * T (Pi.single i 1) j) * y i = _
  simp only [he, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring

lemma eq_of_pair {x y : ι → ℝ} (h : ∀ z : ι → ℝ, ∑ i, x i * z i = ∑ i, y i * z i) : x = y := by
  funext i
  simpa [Pi.single_apply, mul_ite] using h (Pi.single i 1)

lemma transpose_bound (hpq : p.HolderConjugate q) (hC : 0 ≤ C)
    (T : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)) (h : ∀ y, countNorm q (T y) ≤ C * countNorm q y)
    (x : κ → ℝ) : countNorm p (transpose T x) ≤ C * countNorm p x := by
  apply countNorm_le_pair hpq (mul_nonneg hC (countNorm_nonneg _ _))
  intro y
  rw [transpose_pair]
  exact (holder hpq _ _).trans ((mul_le_mul_of_nonneg_left (h y)
    (countNorm_nonneg _ _)).trans_eq (by ring))

end SCSUpdate.Lattice
