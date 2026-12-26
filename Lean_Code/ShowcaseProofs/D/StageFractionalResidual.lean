module

public import Lean_Code.ShowcaseProofs.D.StageFractionalCosine
public import Lean_Code.ShowcaseProofs.D.StageMidpointCoefficients

@[expose] public section

/-! The scalar and residual estimates after applying the cycle difference (Lemma DK). -/

noncomputable section
open Finset
open scoped ENNReal

namespace ShowcaseProofs.D

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {N : ℕ} [NeZero N]

def cosineMeanFactor (s : ℕ) : ℝ := ((2*s).choose s : ℝ) / (4:ℝ)^s

theorem cosineMeanFactor_pos (s : ℕ) : 0 < cosineMeanFactor s := by
  unfold cosineMeanFactor
  exact div_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (by positivity)

theorem sum_stageCosineVector (s : ℕ) (a α : ℝ) (hNs : 2*s < N) :
    ∑ i, stageCosineVector (N := N) (p := p) s a α i = -α * N * cosineMeanFactor s := by
  change (∑ i : ZMod N, -α * Real.cos (Real.pi * ((i.val : ℝ) + a) / N) ^ (2*s)) = _
  rw [← mul_sum, sum_shiftedGrid_cosinePower s hNs a]
  unfold cosineMeanFactor
  ring

/-- The denominator estimate in DK works for every vector of the stated mean size. -/
theorem weighted_positionScalar_le_fractionalDifference {q θ d : ℝ}
    (hpq : p.toReal.HolderConjugate q) (hθ : 0 < θ) (hθ' : θ < 1) (hd : 0 < d)
    (c b : FiniteLp (ZMod N) ℝ p) (hc : d * N ≤ |∑ i, c i|) :
    (N : ℝ)^(1/p.toReal-θ) * |positionScalar c b| ≤
      (2^θ / d) * ‖fractionalDifference N hpq.pos θ b‖ := by
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hb := abs_sum_le_fractionalDifference hpq hθ hθ' b
  change _ * |(∑ i, b i) / (∑ i, c i)| ≤ _
  rw [abs_div]
  calc
    _ ≤ (N : ℝ)^(1/p.toReal-θ) * (((2*N : ℝ)^θ * (N:ℝ)^(1/q) *
        ‖fractionalDifference N hpq.pos θ b‖) / (d * N)) := by
      exact mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) hb (mul_pos hd hN) hc) (by positivity)
    _ = _ := by
      have he : (1/p.toReal-θ) + θ + 1/q = 1 := by
        have hh := hpq.inv_add_inv_eq_one
        simpa only [one_div, sub_add_cancel] using hh
      have hpow : (N:ℝ)^(1/p.toReal-θ) * (N:ℝ)^θ * (N:ℝ)^(1/q) = N := by
        rw [← Real.rpow_add hN, ← Real.rpow_add hN, he, Real.rpow_one]
      rw [Real.mul_rpow (by norm_num) hN.le]
      field_simp
      linear_combination ‖fractionalDifference N hpq.pos θ b‖ * hpow

/-- All four bounds in DK, with constants uniform in the cycle length and grid shift. -/
theorem stageFractionalResidualBounds {q θ : ℝ} (hpq : p.toReal.HolderConjugate q)
    (hθ : 0 < θ) (hθ' : θ < 1) (s : ℕ) (hNs : 2*s < N) (a α : ℝ)
    (hα : 1 / 2 ≤ α) (hα' : α ≤ 2) :
    let c := stageCosineVector (N := N) (p := p) s a α
    let D := fractionalDifference N hpq.pos θ
    let v := (N : ℝ)^(1/p.toReal-θ)
    let A := 2 * (1 + 2*Real.pi*s)^θ
    let B := 2^θ / (cosineMeanFactor s / 2)
    ‖D c‖ ≤ A*v ∧ ∀ b, v * |positionScalar c b| ≤ B * ‖D b‖ ∧
      ‖D (positionScalar c b • c)‖ ≤ A*B*‖D b‖ ∧
      ‖D (positionResidual c b)‖ ≤ (1+A*B)*‖D b‖ := by
  dsimp only
  let c := stageCosineVector (N := N) (p := p) s a α
  let D := fractionalDifference N hpq.pos θ
  let v := (N : ℝ)^(1/p.toReal-θ)
  let A := 2 * (1 + 2*Real.pi*s)^θ
  let B := 2^θ / (cosineMeanFactor s / 2)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hd := cosineMeanFactor_pos s
  have hc₀ : cosineMeanFactor s / 2 * N ≤ |∑ i, c i| := by
    change _ ≤ |∑ i, stageCosineVector (p := p) s a α i|
    rw [sum_stageCosineVector s a α hNs, abs_mul, abs_mul, abs_neg, abs_of_nonneg (by linarith : 0 ≤ α),
      abs_of_nonneg (Nat.cast_nonneg N), abs_of_pos hd]
    nlinarith [mul_nonneg (sub_nonneg.mpr hα) (mul_nonneg (Nat.cast_nonneg N) hd.le)]
  have hDc : ‖D c‖ ≤ A*v := by
    refine (norm_fractionalDifference_stageCosineVector hpq.pos hθ hθ' s a α).trans ?_
    rw [abs_of_nonneg (by linarith : 0 ≤ α)]
    dsimp [A,v]
    rw [mul_assoc 2 ((1 + 2 * Real.pi * s)^θ)]
    exact mul_le_mul_of_nonneg_right hα' (by positivity)
  refine ⟨hDc, fun b => ?_⟩
  have hb : v * |positionScalar c b| ≤ B * ‖D b‖ :=
    weighted_positionScalar_le_fractionalDifference hpq hθ hθ' (by positivity) c b hc₀
  have hs : ‖D (positionScalar c b • c)‖ ≤ A * B * ‖D b‖ := by
    rw [map_smul, norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ |positionScalar c b| * (A*v) := mul_le_mul_of_nonneg_left hDc (abs_nonneg _)
      _ = A * (v * |positionScalar c b|) := by ring
      _ ≤ A * (B * ‖D b‖) := mul_le_mul_of_nonneg_left hb hA
      _ = _ := (mul_assoc ..).symm
  refine ⟨hb, hs, ?_⟩
  rw [positionResidual_apply, map_sub]
  calc
    _ ≤ ‖D b‖ + ‖D (positionScalar c b • c)‖ := norm_sub_le _ _
    _ ≤ ‖D b‖ + A*B*‖D b‖ := add_le_add_right hs _
    _ = (1+A*B)*‖D b‖ := by ring

end ShowcaseProofs.D
