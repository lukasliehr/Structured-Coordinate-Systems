module

public import Lean_Code.ShowcaseProofs.D.CyclicLogBounds
public import Lean_Code.ShowcaseProofs.D.WeightedChainRule

@[expose] public section

/-! Smoothness and uniform weighted derivatives of the phase in ft:cycsym. -/

noncomputable section
open Finset

namespace ShowcaseProofs.D

private theorem iteratedDeriv_constLinear_comp {n : ℕ} (L : ℂ →L[ℝ] ℝ)
    {f : ℝ → ℂ} (hf : ContDiff ℝ n f) :
    iteratedDeriv n (L ∘ f) = L ∘ iteratedDeriv n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hd := (contDiff_nat_iff_iteratedDeriv.mp hf).2 n (Nat.lt_succ_self n)
    rw [iteratedDeriv_succ, ih (hf.of_le (by exact_mod_cast Nat.le_succ n)),
      iteratedDeriv_succ]
    funext x
    exact (L.hasFDerivAt.comp_hasDerivAt x (hd x).hasDerivAt).deriv

/-- A norm-one real linear projection preserves the weighted bounds of the
complex logarithm. This applies to both its real and imaginary parts. -/
theorem weighted_iteratedDeriv_cyclicLog_linear_le (n : ℕ) (L : ℂ →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) [NeZero N], 2 ≤ N → ∀ v : ℝ, |v| ≤ 3 / 4 →
      |v| ^ (n + 1) * ‖iteratedDeriv (n + 1) (L ∘ cyclicSymbolLog N) v‖ ≤ C := by
  obtain ⟨C, hC₀, hC⟩ := weighted_iteratedDeriv_cyclicLog_le n
  refine ⟨C, hC₀, ?_⟩
  intro N _ hN v hv
  rw [iteratedDeriv_constLinear_comp L (contDiff_cyclicSymbolLog N _)]
  refine (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (abs_nonneg _) _)).trans (hC N hN v hv)
  exact (L.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hL)

/-- The compensating phase exp(−i θ arg ζ). -/
def cyclicPhase (N : ℕ) (θ : ℝ) (v : ℝ) : ℂ :=
  Complex.exp ((-θ : ℝ) * Complex.I * (cyclicSymbolLog N v).im)

theorem weighted_iteratedDeriv_cyclicPhase_le (n : ℕ) (θ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) [NeZero N], 2 ≤ N → ∀ v : ℝ, |v| ≤ 3 / 4 →
      |v| ^ n * ‖iteratedDeriv n (cyclicPhase N θ) v‖ ≤ C := by
  have hIm : ‖Complex.imCLM‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
    simpa only [Complex.imCLM_apply, Real.norm_eq_abs, one_mul] using Complex.abs_im_le_norm u
  choose B h₀ hB using fun j => weighted_iteratedDeriv_cyclicLog_linear_le j Complex.imCLM hIm
  let A (j : ℕ) := |θ| ^ j
  let C := ∑ c : OrderedFinpartition n, A c.length * ∏ j, B (c.partSize j - 1)
  have hC : 0 ≤ C :=
    sum_nonneg fun c _ => mul_nonneg (pow_nonneg (abs_nonneg _) _)
      (prod_nonneg fun j _ => h₀ _)
  refine ⟨C, hC, ?_⟩
  intro N _ hN v hv
  let f := Complex.imCLM ∘ cyclicSymbolLog N
  let z : ℂ := (-θ : ℝ) * Complex.I
  let g := fun u : ℝ => Complex.exp (z * (u : ℂ))
  have hf : ContDiff ℝ n f := Complex.imCLM.contDiff.comp (contDiff_cyclicSymbolLog N n)
  have hg : ContDiff ℝ n g := by
    have ho : ContDiff ℝ n (fun u : ℝ => (u : ℂ)) := Complex.ofRealCLM.contDiff
    dsimp only [g]
    fun_prop
  have hA (i : ℕ) (_ : i ≤ n) : ‖iteratedDeriv i g (f v)‖ ≤ A i := by
    dsimp only [g, A]
    rw [iteratedDeriv_complex_exp_mul_real, norm_mul, norm_pow]
    have he : ‖Complex.exp (z * (f v : ℂ))‖ = 1 := by
      rw [show z * (f v : ℂ) = ((-θ * f v : ℝ) : ℂ) * Complex.I by push_cast [z]; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [he, mul_one]
    simp [z, Complex.norm_real, Real.norm_eq_abs]
  have hh (i : ℕ) (hi : 0 < i) (_ : i ≤ n) :
      |v| ^ i * ‖iteratedDeriv i f v‖ ≤ B (i - 1) := by
    have he : i - 1 + 1 = i := by omega
    simpa only [he] using hB (i - 1) N hN v hv
  exact weighted_iteratedDeriv_comp_bound n (abs_nonneg _) hf.contDiffAt hg.contDiffAt
    A (fun j => B (j - 1)) hA hh

end ShowcaseProofs.D
