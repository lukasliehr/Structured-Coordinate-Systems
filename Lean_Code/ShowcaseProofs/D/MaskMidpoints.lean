module

public import Lean_Code.ShowcaseProofs.D.MaskSampling
public import Lean_Code.ShowcaseProofs.D.MaskCosine
public import Lean_Code.ShowcaseProofs.D.MaskNormalization

@[expose] public section

/-! The midpoint samples of the cutoff cosine and the error relative to
the ordinary integer samples (Showcase-D, lem:acxi(c)). -/

noncomputable section

open Finset AddMonoidAlgebra
open scoped ENNReal

namespace ShowcaseProofs.D

/-- Shift a nonzero integer toward zero by half a unit. -/
def midpointPosition (k : ℤ) : ℝ :=
  if 0 < k then (k : ℝ) - 1 / 2 else if k < 0 then (k : ℝ) + 1 / 2 else 0

@[simp] theorem midpointPosition_zero : midpointPosition 0 = 0 := by simp [midpointPosition]

theorem abs_midpointPosition_le (k : ℤ) : |midpointPosition k| ≤ |(k : ℝ)| := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have hkr : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    rw [midpointPosition, ite_eq_right hk.not_gt, ite_eq_left hk,
      abs_of_nonpos (by linarith : (k : ℝ) + 1 / 2 ≤ 0),
      abs_of_nonpos (by linarith : (k : ℝ) ≤ 0)]
    linarith
  · simp
  · have hkr : 1 ≤ (k : ℝ) := by exact_mod_cast hk
    rw [midpointPosition, ite_eq_left hk, abs_of_nonneg (by linarith : 0 ≤ (k : ℝ) - 1 / 2),
      abs_of_nonneg (by linarith : 0 ≤ (k : ℝ))]
    linarith

theorem abs_sub_midpointPosition_le (k : ℤ) : |(k : ℝ) - midpointPosition k| ≤ 1 / 2 := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · rw [midpointPosition, ite_eq_right hk.not_gt, ite_eq_left hk, show (k : ℝ) - ((k : ℝ) + 1 / 2) =
      -(1 / 2) by ring]
    norm_num
  · norm_num
  · rw [midpointPosition, ite_eq_left hk, sub_sub_cancel]
    norm_num

/-- The manuscript's position set with the zero coordinate skipped. -/
def signedPosition (m : ℕ) (i : Fin (2 * m)) : ℤ :=
  if i.val < m then (i.val : ℤ) - (m : ℤ) else (i.val : ℤ) - (m : ℤ) + 1

theorem midpointPosition_signedPosition (m : ℕ) (i : Fin (2 * m)) :
    midpointPosition (signedPosition m i) = (i.val : ℝ) - (m : ℝ) + 1 / 2 := by
  unfold signedPosition
  split <;> rename_i h
  · have hneg : (i.val : ℤ) - (m : ℤ) < 0 := by omega
    rw [midpointPosition, ite_eq_right hneg.not_gt, ite_eq_left hneg, Int.cast_sub]
    change ((i.val : ℤ) : ℝ) - ((m : ℤ) : ℝ) + 1 / 2 = _
    norm_cast
  · have hpos : 0 < (i.val : ℤ) - (m : ℤ) + 1 := by omega
    rw [midpointPosition, ite_eq_left hpos]
    push_cast
    ring

/-- Record a discrete function restricted to the manuscript's centered interval. -/
def onIntegerInterval (m : ℕ) (F : ℤ → ℝ) : AddMonoidAlgebra ℝ ℤ :=
  ∑ j ∈ Icc (-(m : ℤ)) (m : ℤ), single j (F j)

theorem onIntegerInterval_coeff (m : ℕ) (F : ℤ → ℝ) (j : ℤ) :
    (onIntegerInterval m F).coeff j = if j ∈ Icc (-(m : ℤ)) (m : ℤ) then F j else 0 := by
  unfold onIntegerInterval
  simp only [coeff_sum, coeff_single, Finsupp.finsetSum_apply, Finsupp.single_apply]
  simp [eq_comm]

theorem onIntegerInterval_support (m : ℕ) (F : ℤ → ℝ) :
    (onIntegerInterval m F).coeff.support ⊆ Icc (-(m : ℤ)) (m : ℤ) := by
  intro j hj
  exact by_contra fun hn => (Finsupp.mem_support_iff.mp hj) (by rw [onIntegerInterval_coeff, ite_eq_right hn])

def flatCosineMask (m s : ℕ) : AddMonoidAlgebra ℝ ℤ :=
  onIntegerInterval m (fun j => truncatedCosinePower s ((j : ℝ) / m))

def midpointCosineMask (m s : ℕ) : AddMonoidAlgebra ℝ ℤ :=
  onIntegerInterval m (fun j => truncatedCosinePower s (midpointPosition j / m))

def cosineSampleError (m s : ℕ) : AddMonoidAlgebra ℝ ℤ :=
  onIntegerInterval m (fun j => truncatedCosinePower s ((j : ℝ) / m) -
    truncatedCosinePower s (midpointPosition j / m))

theorem cosineSampleError_eq (m s : ℕ) :
    cosineSampleError m s = flatCosineMask m s - midpointCosineMask m s := by
  apply AddMonoidAlgebra.ext
  ext j
  simp only [cosineSampleError, flatCosineMask, midpointCosineMask, onIntegerInterval_coeff,
    coeff_sub, Finsupp.sub_apply]
  split <;> simp_all

theorem flatCosineMask_coeff {m : ℕ} (hm : 0 < m) (s : ℕ) (j : ℤ) :
    (flatCosineMask m s).coeff j = truncatedCosinePower s ((j : ℝ) / m) := by
  rw [flatCosineMask, onIntegerInterval_coeff]
  by_cases hj : j ∈ Icc (-(m : ℤ)) (m : ℤ)
  · exact ite_eq_left hj
  · have hmr : 0 < (m : ℝ) := by exact_mod_cast hm
    have hx : (j : ℝ) / (m : ℝ) ∉ Set.Icc (-1 : ℝ) 1 := by
      intro hx
      have hlow : -((m : ℝ)) ≤ (j : ℝ) := by
        have h := (le_div_iff₀ hmr).mp hx.1
        linarith
      have hhigh : (j : ℝ) ≤ (m : ℝ) := by
        have h := (div_le_iff₀ hmr).mp hx.2
        linarith
      exact hj (mem_Icc.mpr ⟨by exact_mod_cast hlow, by exact_mod_cast hhigh⟩)
    rw [ite_eq_right hj, truncatedCosinePower, Set.indicator_of_notMem hx]

theorem abs_cosineSampleError_coeff_le {m s : ℕ} (hm : 0 < m) (hs : 0 < s) (k : ℤ) :
    |(cosineSampleError m s).coeff k| ≤ ((2 * s : ℕ) : ℝ) * (Real.pi / 2) ^ 2 /
      (2 * (m : ℝ)) := by
  let D := ((2 * s : ℕ) : ℝ) * (Real.pi / 2) ^ 2
  have hD : 0 ≤ D := by positivity
  have hmr : 0 < (m : ℝ) := by exact_mod_cast hm
  rw [cosineSampleError, onIntegerInterval_coeff]
  by_cases hk : k ∈ Icc (-(m : ℤ)) (m : ℤ)
  · rw [ite_eq_left hk, ← Real.norm_eq_abs]
    have hy : |midpointPosition k / (m : ℝ)| ≤ |(k : ℝ) / (m : ℝ)| := by
      rw [abs_div, abs_div]
      exact div_le_div_of_nonneg_right (abs_midpointPosition_le k) (abs_nonneg _)
    have hx : |(k : ℝ) / (m : ℝ)| ≤ 1 := by
      rw [abs_div, abs_of_pos hmr, div_le_one hmr, abs_le]
      exact ⟨by exact_mod_cast (mem_Icc.mp hk).1, by exact_mod_cast (mem_Icc.mp hk).2⟩
    have hd : ‖(k : ℝ) / (m : ℝ) - midpointPosition k / (m : ℝ)‖ ≤ 1 / (2 * (m : ℝ)) := by
      rw [← sub_div, Real.norm_eq_abs, abs_div, abs_of_pos hmr, ← div_div]
      exact div_le_div_of_nonneg_right (abs_sub_midpointPosition_le k) hmr.le
    refine (norm_truncatedCosinePower_sub_le hs hy).trans ?_
    calc
      D * |(k : ℝ) / (m : ℝ)| * ‖(k : ℝ) / (m : ℝ) - midpointPosition k / (m : ℝ)‖
        ≤ D * 1 * (1 / (2 * (m : ℝ))) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left hx hD) hd (norm_nonneg _) (by positivity)
      _ = _ := by simp [D, div_eq_mul_inv]
  · rw [ite_eq_right hk, abs_zero]
    positivity

end ShowcaseProofs.D
