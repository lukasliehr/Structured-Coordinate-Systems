module

public import Lean_Code.ShowcaseProofs.D.CosinePowerExpansion
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

/-! Reproducing cosine powers on translated grids (Showcase-D, lem:acxi(b)). -/

noncomputable section

open Finset AddChar

namespace ShowcaseProofs.D

variable {N : ℕ} [NeZero N]

/-- The unit complex scalar introduced by translating the cycle grid. -/
def gridPhase (N : ℕ) (u : ℤ) (a : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * u * a / N)

theorem shiftedGrid_character (u : ℤ) (a : ℝ) (z : ZMod N) :
    Complex.exp (2 * Complex.I * (u : ℂ) *
      ((Real.pi * ((z.val : ℝ) + a) / (N : ℝ) : ℝ) : ℂ)) =
      gridPhase N u a * ZMod.stdAddChar ((u : ZMod N) * z) := by
  have he : ((u * (z.val : ℤ) : ℤ) : ZMod N) = (u : ZMod N) * z := by
    simp
  rw [← he, ZMod.stdAddChar_coe, gridPhase, ← Complex.exp_add]
  push_cast
  congr 1
  ring

theorem shiftedGrid_cosinePower_expansion (s : ℕ) (a : ℝ) (z : ZMod N) :
    (Real.cos (Real.pi * ((z.val : ℝ) + a) / N) : ℂ) ^ (2 * s) =
      (∑ j ∈ range (2 * s + 1), ((2 * s).choose j : ℂ) *
        gridPhase N ((s : ℤ) - j) a * ZMod.stdAddChar ((((s : ℤ) - j : ℤ) : ZMod N) * z)) /
        (4 : ℂ) ^ s := by
  rw [cosine_even_pow_expansion]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [shiftedGrid_character, mul_assoc]

theorem sum_stdAddChar_mul (u : ZMod N) :
    ∑ z : ZMod N, ZMod.stdAddChar (u * z) = if u = 0 then (N : ℂ) else 0 := by
  by_cases hu : u = 0
  · simp [hu, ZMod.card]
  · rw [ite_eq_right hu]
    exact sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N hu)

theorem sum_shiftedGrid_cosinePower (s : ℕ) (hNs : 2 * s < N) (a : ℝ) :
    ∑ z : ZMod N, Real.cos (Real.pi * ((z.val : ℝ) + a) / N) ^ (2 * s) =
      (N : ℝ) * ((2 * s).choose s : ℝ) / (4 : ℝ) ^ s := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_natCast, Complex.ofReal_ofNat]
  simp_rw [shiftedGrid_cosinePower_expansion]
  rw [← sum_div, sum_comm]
  simp_rw [← mul_sum, sum_stdAddChar_mul]
  have hzero (j : ℕ) (hj : j ∈ range (2 * s + 1)) :
      (((s : ℤ) - j : ℤ) : ZMod N) = 0 ↔ j = s := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · intro hd
      have hj' := mem_range.mp hj
      have hz : (s : ℤ) - j = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
      omega
    · intro h
      subst j
      simp
  have hs : s ∈ range (2 * s + 1) := mem_range.mpr (by omega)
  rw [sum_eq_single_of_mem s hs]
  · simp [gridPhase, mul_comm]
  · intro j hj hjs
    rw [ite_eq_right (fun h => hjs ((hzero j hj).mp h)), mul_zero]

end ShowcaseProofs.D
