module

public import Lean_Code.ShowcaseProofs.D.MaskReproduction
public import Lean_Code.ShowcaseProofs.D.CosineGrid

@[expose] public section

/-! Sign, parity, and the scalar denominator of the stage reproduction vector. -/

noncomputable section
open Finset AddMonoidAlgebra

namespace ShowcaseProofs.D

theorem midpointPosition_neg (k : ℤ) :
    midpointPosition (-k) = -midpointPosition k := by
  rcases lt_trichotomy k 0 with h | rfl | h
  · have hneg : 0 < -k := by omega
    rw [midpointPosition, ite_eq_left hneg, midpointPosition, ite_eq_right h.not_gt, ite_eq_left h, Int.cast_neg]
    ring
  · simp
  · have hneg : -k < 0 := by omega
    rw [midpointPosition, ite_eq_right hneg.not_gt, ite_eq_left hneg,
      midpointPosition, ite_eq_left h, Int.cast_neg]
    ring

theorem abs_midpointPosition_signedPosition_lt (m : ℕ) (i : Fin (2 * m)) :
    |midpointPosition (signedPosition m i)| < (m : ℝ) := by
  rw [midpointPosition_signedPosition, abs_lt]
  have hi₀ : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
  have hi : ((i.val + 1 : ℕ) : ℝ) ≤ 2 * m := by exact_mod_cast i.isLt
  push_cast at hi
  constructor <;> linarith

theorem signedPosition_mem_interval (m : ℕ) (i : Fin (2*m)) :
    signedPosition m i ∈ Icc (-(m : ℤ)) (m : ℤ) := by
  rw [mem_Icc]
  have hi := i.isLt
  unfold signedPosition
  split <;> omega

theorem signedPosition_ne_zero (m : ℕ) (i : Fin (2*m)) :
    signedPosition m i ≠ 0 := by
  unfold signedPosition
  split <;> omega

def stageMidpointCoefficient (m s : ℕ) (α : ℝ) (i : Fin (2*m)) : ℝ :=
  -α * Real.cos (Real.pi * midpointPosition (signedPosition m i) / (2 * m)) ^ (2*s)

theorem stageMidpointCoefficient_rev (m s : ℕ) (α : ℝ) (i : Fin (2*m)) :
    stageMidpointCoefficient m s α i.rev = stageMidpointCoefficient m s α i := by
  have hrev : midpointPosition (signedPosition m i.rev) =
      -midpointPosition (signedPosition m i) := by
    rw [midpointPosition_signedPosition, midpointPosition_signedPosition, Fin.val_rev,
      Nat.cast_sub (Nat.succ_le_of_lt i.isLt)]
    push_cast
    ring
  rw [stageMidpointCoefficient, stageMidpointCoefficient, hrev, mul_neg, neg_div, Real.cos_neg]

theorem stageMidpointCoefficient_bounds {m s : ℕ} {α : ℝ} (hα : 0 < α) (i : Fin (2*m)) :
    -α ≤ stageMidpointCoefficient m s α i ∧ stageMidpointCoefficient m s α i < 0 := by
  have hm : 0 < (m : ℝ) := by
    exact_mod_cast (show 0 < m by have := i.isLt; omega)
  have hm₂ : 0 < 2 * (m : ℝ) := mul_pos (by norm_num) hm
  let t := Real.pi * midpointPosition (signedPosition m i) / (2 * m)
  have ht : |t| < Real.pi / 2 := by
    dsimp [t]
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hm₂]
    apply (div_lt_iff₀ hm₂).mpr
    have he : Real.pi / 2 * (2 * (m : ℝ)) = Real.pi * m := by ring
    rw [he]
    exact mul_lt_mul_of_pos_left (abs_midpointPosition_signedPosition_lt m i) Real.pi_pos
  have hcos : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo (abs_lt.mp ht)
  have hpow : 0 < Real.cos t ^ (2*s) := pow_pos hcos _
  have hle : Real.cos t ^ (2*s) ≤ 1 := pow_le_one₀ hcos.le (Real.cos_le_one _)
  change -α ≤ -α * Real.cos t ^ (2*s) ∧ -α * Real.cos t ^ (2*s) < 0
  exact ⟨by nlinarith, mul_neg_of_neg_of_pos (neg_neg_of_pos hα) hpow⟩

theorem stageMidpointCoefficient_eq_mask {m s : ℕ} (α : ℝ) (i : Fin (2*m)) :
    stageMidpointCoefficient m s α i =
      α * (midpointReproduction m s).coeff (signedPosition m i) := by
  have hm : 0 < (m : ℝ) := by
    exact_mod_cast (show 0 < m by have := i.isLt; omega)
  rw [midpointReproduction, coeff_sub, Finsupp.sub_apply, AddMonoidAlgebra.one_def,
    coeff_single, Finsupp.single_eq_of_ne (signedPosition_ne_zero m i), zero_sub,
    midpointCosineMask, onIntegerInterval_coeff, ite_eq_left (signedPosition_mem_interval m i)]
  have hx : |midpointPosition (signedPosition m i) / (m : ℝ)| ≤ 1 := by
    rw [abs_div, abs_of_pos hm, div_le_one₀ hm]
    exact (abs_midpointPosition_signedPosition_lt m i).le
  have hmem : midpointPosition (signedPosition m i) / (m : ℝ) ∈ Set.Icc (-1 : ℝ) 1 :=
    abs_le.mp hx
  rw [truncatedCosinePower, Set.indicator_of_mem hmem, cosinePower,
    stageMidpointCoefficient, mul_neg, neg_mul, ← mul_div_assoc, div_div, mul_comm (m : ℝ)]

/-- The reproduction vector belongs to the span of the real midpoint cosine modes. -/
theorem stageMidpointCoefficient_mem_cosineSpan (m s : ℕ) (α : ℝ) :
    stageMidpointCoefficient m s α ∈ Submodule.span ℝ
      (Set.range fun u : Fin (s + 1) => fun i : Fin (2 * m) =>
        Real.cos (2 * (u.val : ℝ) * (Real.pi * midpointPosition (signedPosition m i) / (2 * m)))) := by
  let t (i : Fin (2 * m)) := Real.pi * midpointPosition (signedPosition m i) / (2 * m)
  let mode (u : ℤ) (i : Fin (2 * m)) := Real.cos (2 * (u : ℝ) * t i)
  let V := Submodule.span ℝ (Set.range fun u : Fin (s + 1) => mode (u.val : ℤ))
  change stageMidpointCoefficient m s α ∈ V
  have hexp : stageMidpointCoefficient m s α =
      (-α / (4 : ℝ)^s) • ∑ j ∈ range (2 * s + 1),
        ((2 * s).choose j : ℝ) • mode ((s : ℤ) - j) := by
    funext i
    have h := congrArg Complex.re (cosine_even_pow_expansion (t i) s)
    have harg (u : ℤ) : 2 * Complex.I * (u : ℂ) * (t i : ℂ) =
        ((2 * (u : ℝ) * t i : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    have hfour : (4 : ℂ)^s = ((4 : ℝ)^s : ℝ) := by norm_cast
    simp_rw [harg, ← Complex.ofReal_pow, Complex.ofReal_re, hfour, Complex.div_ofReal_re,
      Complex.re_sum, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul,
      sub_zero, Complex.exp_ofReal_mul_I_re] at h
    change -α * Real.cos (t i) ^ (2 * s) = _
    rw [h]
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, mode]
    ring
  rw [hexp]
  refine V.smul_mem _ (V.sum_mem fun j hj => V.smul_mem _ ?_)
  let u : ℤ := (s : ℤ) - j
  have hu : u.natAbs < s + 1 := by
    have hj' := Finset.mem_range.mp hj
    dsimp [u]
    omega
  have hmode : mode u = mode (u.natAbs : ℤ) := by
    rcases Int.natAbs_eq u with he | he
    · exact congrArg mode he
    · funext i
      change Real.cos (2 * (u : ℝ) * t i) = _
      conv_lhs => rw [he, Int.cast_neg, mul_neg, neg_mul, Real.cos_neg]
  change mode u ∈ V
  rw [hmode]
  exact Submodule.subset_span ⟨⟨u.natAbs, hu⟩, rfl⟩

theorem sum_stageMidpointCoefficient {m s : ℕ} (hm : 0 < m) (hms : 2*s < 2*m) (α : ℝ) :
    ∑ i : Fin (2*m), stageMidpointCoefficient m s α i =
      -α * ((2*m : ℕ) : ℝ) * ((2*s).choose s : ℝ) / (4 : ℝ)^s := by
  let _ : NeZero (2*m) := ⟨by omega⟩
  let e := (ZMod.finEquiv (2*m)).toEquiv
  have hv' (N : ℕ) [NeZero N] (i : Fin N) : (ZMod.finEquiv N i).val = i.val := by
    cases N with
    | zero => exact Fin.elim0 i
    | succ k => rfl
  have hv (i : Fin (2*m)) : (e i).val = i.val := hv' (2*m) i
  have h := sum_shiftedGrid_cosinePower (N := 2*m) s hms (-(m : ℝ) + 1 / 2)
  rw [← e.sum_comp] at h
  simp_rw [hv, Nat.cast_mul, Nat.cast_ofNat] at h
  simp_rw [stageMidpointCoefficient, midpointPosition_signedPosition, sub_eq_add_neg, add_assoc,
    ← mul_sum, h]
  push_cast
  ring

end ShowcaseProofs.D
