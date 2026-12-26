module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Complex.Norm

@[expose] public section

/-! Finite counting norms and the norm recovered from their conjugate pairings. -/

noncomputable section
open Finset
open scoped ComplexConjugate

namespace ShowcaseProofs.D

def finiteArrayNorm {ι : Type*} (J : Finset ι) (p : ℝ) (a : ι → ℂ) : ℝ :=
  (∑ j ∈ J, ‖a j‖ ^ p) ^ p⁻¹

theorem finiteArrayNorm_nonneg {ι : Type*} (J : Finset ι) (p : ℝ) (a : ι → ℂ) :
    0 ≤ finiteArrayNorm J p a :=
  Real.rpow_nonneg (sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) _

theorem finiteArrayNorm_le_of_pairings {ι : Type*} (J : Finset ι) {p q : ℝ}
    (hpq : p.HolderConjugate q) (a : ι → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ b : ι → ℂ, ‖∑ j ∈ J, a j * conj (b j)‖ ≤ B * finiteArrayNorm J q b) :
    finiteArrayNorm J p a ≤ B := by
  let b (j : ι) := (‖a j‖ ^ (p - 2) : ℝ) • a j
  let Z := ∑ j ∈ J, ‖a j‖ ^ p
  have hZ : 0 ≤ Z := sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _
  have hn (j : ι) : ‖b j‖ = ‖a j‖ ^ (p - 1) := by
    by_cases hj : a j = 0
    · simp [b, hj, Real.zero_rpow hpq.sub_one_ne_zero]
    · change ‖(‖a j‖ ^ (p - 2) : ℝ) • a j‖ = _
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        ← Real.rpow_add_one (norm_ne_zero_iff.mpr hj), show p - 2 + 1 = p - 1 by ring]
  have hp (j : ι) : ‖b j‖ ^ q = ‖a j‖ ^ p := by
    rw [hn, ← Real.rpow_mul (norm_nonneg _), hpq.sub_one_mul_conj]
  have he (j : ι) : a j * conj (b j) = (↑(‖a j‖ ^ p) : ℂ) := by
    by_cases hj : a j = 0
    · simp [b, hj, Real.zero_rpow hpq.pos.ne']
    · rw [show b j = (↑(‖a j‖ ^ (p - 2)) : ℂ) * a j by rfl,
        map_mul, Complex.conj_ofReal, mul_left_comm, mul_comm (a j),
        ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul,
        ← Real.rpow_natCast, ← Real.rpow_add (norm_pos_iff.mpr hj)]
      norm_num
  have hb := h b
  have hq : finiteArrayNorm J q b = Z ^ q⁻¹ := by simp only [finiteArrayNorm, hp, Z]
  simp_rw [he, ← Complex.ofReal_sum, Complex.norm_real, hq] at hb
  change |Z| ≤ B * Z ^ q⁻¹ at hb
  rw [abs_of_nonneg hZ] at hb
  change Z ^ p⁻¹ ≤ B
  by_cases hz : Z = 0
  · simp [hz, Real.zero_rpow hpq.inv_pos.ne', hB]
  · have hz' : 0 < Z := hZ.lt_of_ne (Ne.symm hz)
    apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hz' q⁻¹)
    rw [← Real.rpow_add hz', hpq.inv_add_inv_eq_one, Real.rpow_one]
    exact hb

end ShowcaseProofs.D
