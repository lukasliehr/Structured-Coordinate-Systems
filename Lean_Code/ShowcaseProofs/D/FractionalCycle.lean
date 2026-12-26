module

public import Mathlib

@[expose] public section

/-! Binomial coefficients for fractional differences (Showcase-D, lem:binomial). -/

noncomputable section

open Filter Polynomial
open scoped Topology

namespace ShowcaseProofs.D

/-- `(-1)^n choose(θ,n)` in ascending Pochhammer form. -/
def diffCoeff (θ : ℝ) (n : ℕ) : ℝ := Ring.multichoose (-θ) n

def inverseDiffCoeff (θ : ℝ) (n : ℕ) : ℝ := Ring.multichoose θ n

private theorem multichoose_succ (a : ℝ) (n : ℕ) :
    Ring.multichoose a (n + 1) = Ring.multichoose a n * ((n : ℝ) + a) / (n + 1) := by
  have h : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have h' : (n : ℝ) + 1 ≠ 0 := by positivity
  have hrec := Ring.factorial_nsmul_multichoose_eq_ascPochhammer a (n + 1)
  rw [ascPochhammer_succ_right, smeval_mul, smeval_add, smeval_X, smeval_natCast,
    ← Ring.factorial_nsmul_multichoose_eq_ascPochhammer] at hrec
  simp only [nsmul_eq_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_one,
    pow_zero] at hrec
  apply (eq_div_iff h').mpr
  apply mul_left_cancel₀ h
  linear_combination hrec

@[simp] theorem diffCoeff_zero (θ : ℝ) : diffCoeff θ 0 = 1 :=
  Ring.multichoose_zero_right _

@[simp] theorem inverseDiffCoeff_zero (θ : ℝ) : inverseDiffCoeff θ 0 = 1 :=
  Ring.multichoose_zero_right _

theorem diffCoeff_succ (θ : ℝ) (n : ℕ) :
    diffCoeff θ (n + 1) = diffCoeff θ n * ((n : ℝ) - θ) / (n + 1) := by
  simpa [diffCoeff, sub_eq_add_neg] using multichoose_succ (-θ) n

theorem inverseDiffCoeff_succ (θ : ℝ) (n : ℕ) :
    inverseDiffCoeff θ (n + 1) = inverseDiffCoeff θ n * ((n : ℝ) + θ) / (n + 1) :=
  multichoose_succ θ n

theorem inverseDiffCoeff_pos {θ : ℝ} (hθ : 0 < θ) (n : ℕ) :
    0 < inverseDiffCoeff θ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [inverseDiffCoeff_succ]; positivity

def diffPartial (θ : ℝ) (n : ℕ) : ℝ :=
  ∏ i ∈ Finset.range n, (1 - θ / ((i : ℝ) + 1))

@[simp] theorem diffPartial_zero (θ : ℝ) : diffPartial θ 0 = 1 := by
  simp [diffPartial]

theorem diffPartial_succ (θ : ℝ) (n : ℕ) :
    diffPartial θ (n + 1) = diffPartial θ n * (1 - θ / ((n : ℝ) + 1)) := by
  simp [diffPartial, Finset.prod_range_succ]

theorem diffCoeff_succ_eq_partial (θ : ℝ) (n : ℕ) :
    diffCoeff θ (n + 1) = - θ / ((n : ℝ) + 1) * diffPartial θ n := by
  induction n with
  | zero => simp [diffCoeff_succ]
  | succ n ih =>
    rw [diffCoeff_succ, ih, diffPartial_succ, Nat.cast_succ]
    have h1 : 0 < (n : ℝ) + 1 := by positivity
    have h2 : 0 < (n : ℝ) + 1 + 1 := by positivity
    field_simp

theorem sum_diffCoeff (θ : ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), diffCoeff θ i = diffPartial θ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, diffCoeff_succ_eq_partial, diffPartial_succ]
    ring

theorem diffPartial_pos {θ : ℝ} (hθ : θ < 1) (n : ℕ) : 0 < diffPartial θ n := by
  apply Finset.prod_pos
  intro i _
  have hi : 0 < (i : ℝ) + 1 := by positivity
  rw [sub_pos, div_lt_iff₀ hi]
  linarith [Nat.cast_nonneg (α := ℝ) i]

theorem diffCoeff_succ_neg {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1) (n : ℕ) :
    diffCoeff θ (n + 1) < 0 := by
  rw [diffCoeff_succ_eq_partial]
  exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (neg_neg_of_pos hθ) (by positivity))
    (diffPartial_pos hθ' n)

theorem inverseDiffCoeff_eq_partial (θ : ℝ) (n : ℕ) :
    inverseDiffCoeff θ n = diffPartial (1 - θ) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [inverseDiffCoeff_succ, ih, diffPartial_succ]
    have h : 0 < (n : ℝ) + 1 := by positivity
    field_simp
    ring


private theorem log_nat_add_one_le_harmonic (n : ℕ) :
    Real.log ((n : ℝ) + 1) ≤ ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    have hp : 0 < (n : ℝ) + 1 := by positivity
    have hq : 0 < (n : ℝ) + 1 + 1 := by positivity
    have hb := Real.log_le_sub_one_of_pos (div_pos hq hp)
    rw [Real.log_div hq.ne' hp.ne'] at hb
    have he : ((n : ℝ) + 1 + 1) / ((n : ℝ) + 1) - 1 = 1 / ((n : ℝ) + 1) := by
      field_simp
      ring
    rw [he] at hb
    linarith

theorem diffPartial_le_rpow {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ < 1) (n : ℕ) :
    diffPartial θ n ≤ ((n : ℝ) + 1) ^ (-θ) := by
  have hp (i : ℕ) : 0 < 1 - θ / ((i : ℝ) + 1) := by
    rw [sub_pos, div_lt_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) i]
  have hlog : Real.log (diffPartial θ n) ≤ Real.log (((n : ℝ) + 1) ^ (-θ)) := by
    rw [diffPartial, Real.log_prod (fun i _ => (hp i).ne'), Real.log_rpow (by positivity)]
    calc
      _ ≤ ∑ i ∈ Finset.range n, (-θ) * (1 / ((i : ℝ) + 1)) := by
        apply Finset.sum_le_sum
        intro i _
        have hi := Real.log_le_sub_one_of_pos (hp i)
        calc
          _ ≤ (1 - θ / ((i : ℝ) + 1)) - 1 := hi
          _ = _ := by ring
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonpos_left (log_nat_add_one_le_harmonic n) (neg_nonpos.mpr hθ)
  exact (Real.strictMonoOn_log.le_iff_le (Set.mem_Ioi.mpr (diffPartial_pos hθ' n))
    (Set.mem_Ioi.mpr (by positivity))).mp hlog

theorem diffPartial_le_one {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ < 1) (n : ℕ) :
    diffPartial θ n ≤ 1 :=
  (diffPartial_le_rpow hθ hθ' n).trans
    (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) n]) (neg_nonpos.mpr hθ))

theorem inverseDiffCoeff_le_rpow {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1) (n : ℕ) :
    inverseDiffCoeff θ n ≤ ((n : ℝ) + 1) ^ (θ - 1) := by
  rw [inverseDiffCoeff_eq_partial, show θ - 1 = -(1 - θ) by ring]
  exact diffPartial_le_rpow (by linarith) (by linarith) n

/-- Partial Cauchy product at a fixed total degree. -/
theorem partialDiffKernel (θ : ℝ) {n : ℕ} (hn : 0 < n) (k : ℕ) (hk : k < n) :
    ∑ i ∈ Finset.range (k + 1), diffCoeff θ i * inverseDiffCoeff θ (n - i) =
      diffPartial θ k * ((n - k : ℕ) : ℝ) * inverseDiffCoeff θ (n - k) / n := by
  induction k with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, diffCoeff_zero, one_mul, Nat.sub_zero, diffPartial_zero]
    field_simp
  | succ k ih =>
    have hkn : k < n := by omega
    have hnk : n - k = (n - (k + 1)) + 1 := by omega
    have hr := inverseDiffCoeff_succ θ (n - (k + 1))
    have hcast : ((n - k : ℕ) : ℝ) = ((n - (k + 1) : ℕ) : ℝ) + 1 := by
      exact_mod_cast hnk
    have hreal : ((n - (k + 1) : ℕ) : ℝ) + ((k : ℝ) + 1) = n := by
      exact_mod_cast (show n - (k + 1) + (k + 1) = n by omega)
    rw [Finset.sum_range_succ, ih hkn, diffCoeff_succ_eq_partial, diffPartial_succ]
    rw [hcast, show inverseDiffCoeff θ (n - k) = _ from hnk ▸ hr]
    have h1 : 0 < (k : ℝ) + 1 := by positivity
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h2 : 0 < ((n - (k + 1) : ℕ) : ℝ) + 1 := by positivity
    field_simp
    rw [← hreal]
    ring

theorem diffCoeff_inverse_convolution (θ : ℝ) (n : ℕ) (hn : 0 < n) :
    ∑ i ∈ Finset.range (n + 1), diffCoeff θ i * inverseDiffCoeff θ (n - i) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hk : k < k + 1 := by omega
  rw [Finset.sum_range_succ, partialDiffKernel θ hn k hk, diffCoeff_succ_eq_partial]
  simp only [show k.succ - k = 1 by omega, Nat.sub_self, inverseDiffCoeff_zero, mul_one,
    Nat.cast_succ]
  have hg : inverseDiffCoeff θ 1 = θ := Ring.multichoose_one_right _
  rw [hg]
  ring


theorem diffCoeff_abs_le_rpow {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1) (k : ℕ) :
    |diffCoeff θ (k + 1)| ≤ θ * ((k : ℝ) + 1) ^ (-1 - θ) := by
  rw [abs_of_neg (diffCoeff_succ_neg hθ hθ' k), diffCoeff_succ_eq_partial]
  let a : ℝ := (k : ℝ) + 1
  have ha : 0 < a := by dsimp [a]; positivity
  change -(-θ / a * diffPartial θ k) ≤ θ * a ^ (-1 - θ)
  calc
    _ = θ / a * diffPartial θ k := by ring
    _ ≤ (θ / a) * a ^ (-θ) :=
      mul_le_mul_of_nonneg_left (diffPartial_le_rpow hθ.le hθ' k) (div_nonneg hθ.le ha.le)
    _ = _ := by rw [show -1 - θ = -1 + (-θ) by ring, Real.rpow_add ha, Real.rpow_neg_one]; ring

/-- The positive pointwise coefficient kernel estimated by the Hardy matrix. -/
theorem partialDiffKernel_bounds {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1) (k h : ℕ) :
    let a := ∑ i ∈ Finset.range (k + 1), diffCoeff θ i * inverseDiffCoeff θ (k + 1 + h - i)
    0 < a ∧ a ≤ ((k : ℝ) + 1) ^ (-θ) * ((h : ℝ) + 1) ^ θ / (k + 1 + h) := by
  dsimp only
  rw [partialDiffKernel θ (by omega) _ (by omega),
    show k + 1 + h - k = h + 1 by omega]
  push_cast
  have hkpos : 0 < diffPartial θ k := diffPartial_pos hθ' k
  have hgpos : 0 < inverseDiffCoeff θ (h + 1) := inverseDiffCoeff_pos hθ _
  have hh : 0 < (h : ℝ) + 1 := by positivity
  have hb : ((h : ℝ) + 1) * inverseDiffCoeff θ (h + 1) ≤ ((h : ℝ) + 1) ^ θ := by
    calc
      _ ≤ ((h : ℝ) + 1) * (((h : ℝ) + 1) + 1) ^ (θ - 1) :=
        mul_le_mul_of_nonneg_left (by simpa using inverseDiffCoeff_le_rpow hθ hθ' (h + 1)) hh.le
      _ ≤ ((h : ℝ) + 1) * ((h : ℝ) + 1) ^ (θ - 1) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hh (by linarith) (by linarith)) hh.le
      _ = _ := by
        calc
          _ = ((h : ℝ) + 1) ^ (1 : ℝ) * ((h : ℝ) + 1) ^ (θ - 1) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add hh, show (1 : ℝ) + (θ - 1) = θ by ring]
  refine ⟨by positivity, ?_⟩
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [mul_assoc]
  exact mul_le_mul (diffPartial_le_rpow hθ.le hθ' k) hb
    (mul_nonneg hh.le hgpos.le) (by positivity)

theorem hasSum_abs_diffCoeff_succ {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1) :
    HasSum (fun n => |diffCoeff θ (n + 1)|) 1 := by
  have hpart : Tendsto (diffPartial θ) atTop (𝓝 0) := by
    have hr : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ (-θ)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hθ).comp
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    exact squeeze_zero (fun n => (diffPartial_pos hθ' n).le)
      (diffPartial_le_rpow hθ.le hθ') hr
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ => abs_nonneg _)]
  have htel (n : ℕ) : ∑ i ∈ Finset.range n, |diffCoeff θ (i + 1)| = 1 - diffPartial θ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, abs_of_neg (diffCoeff_succ_neg hθ hθ' n),
        diffCoeff_succ_eq_partial, diffPartial_succ]
      ring
  simp_rw [htel]
  simpa only [sub_zero] using tendsto_const_nhds.sub hpart

theorem hasSum_abs_diffCoeff {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1) :
    HasSum (fun n => |diffCoeff θ n|) 2 := by
  have h := hasSum_abs_diffCoeff_succ hθ hθ'
  apply (hasSum_nat_add_iff' (f := fun n => |diffCoeff θ n|) (g := 2) 1).mp
  rw [show (2 : ℝ) - ∑ i ∈ Finset.range 1, |diffCoeff θ i| = 1 by norm_num]
  exact h

/-- The common complex power-series identity for both fractional kernels. -/
theorem hasSum_multichoose_complex (a : ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n => (↑(Ring.multichoose a n : ℝ) : ℂ) * z ^ n) (1 / (1 - z) ^ (a : ℂ)) := by
  have hmem : z ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right, ENNReal.ofReal_lt_one]
    exact hz
  have h := (Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero (a : ℂ)).hasSum hmem
  simp only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] at h
  have he (n : ℕ) : (↑(Ring.multichoose a n : ℝ) : ℂ) = Ring.choose ((a : ℂ) + n - 1) n := by
    exact (Ring.map_multichoose Complex.ofRealHom a n).trans (Ring.multichoose_eq _ _)
  simpa only [he] using h

end ShowcaseProofs.D
