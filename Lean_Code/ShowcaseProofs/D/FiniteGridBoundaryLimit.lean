module

public import Lean_Code.ShowcaseProofs.D.FiniteGridTransferError
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section

/-! Divide the finite bound by the number of interior periods and let the kernel tail vanish. -/

noncomputable section
open Finset Filter
open scoped Topology

namespace ShowcaseProofs.D

private theorem finiteArrayNorm_le_add_uniform {ι : Type*} (S : Finset ι)
    {p : ℝ} (hp : 1 ≤ p) (f g : ι → ℂ) {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ i ∈ S, ‖f i - g i‖ ≤ d) :
    finiteArrayNorm S p f ≤ finiteArrayNorm S p g + (S.card : ℝ) ^ p⁻¹ * d := by
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have he (i : ι) (hi : i ∈ S) : ‖f i‖ ≤ ‖g i‖ + d := by
    calc
      ‖f i‖ = ‖g i + (f i - g i)‖ := by rw [add_comm, sub_add_cancel]
      _ ≤ ‖g i‖ + ‖f i - g i‖ := norm_add_le _ _
      _ ≤ _ := add_le_add_right (h i hi) _
  have hpow (e : ℝ) (he : 0 ≤ e) : (e ^ p) ^ p⁻¹ = e := by
    rw [← Real.rpow_mul he, mul_inv_cancel₀ hp₀.ne', Real.rpow_one]
  unfold finiteArrayNorm
  calc
    _ ≤ (∑ i ∈ S, (‖g i‖ + d) ^ p) ^ p⁻¹ := by
      exact Real.rpow_le_rpow (sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
        (sum_le_sum fun i hi => Real.rpow_le_rpow (norm_nonneg _) (he i hi) hp₀.le)
        (inv_nonneg.mpr hp₀.le)
    _ ≤ (∑ i ∈ S, ‖g i‖ ^ p) ^ p⁻¹ + (∑ _i ∈ S, d ^ p) ^ p⁻¹ := by
      simpa only [one_div] using Real.Lp_add_le_of_nonneg S (f := fun i => ‖g i‖)
        (g := fun _ => d) hp (fun _ _ => norm_nonneg _) (fun _ _ => hd)
    _ = _ := by rw [sum_const, nsmul_eq_mul, Real.mul_rpow (Nat.cast_nonneg _) (by positivity), hpow d hd]

private theorem finiteArrayNorm_finiteGridTiles {k L n : ℕ} [NeZero L] (a : ℤ)
    (p : ℝ) (y : (Fin k → ZMod L) → ℂ) :
    finiteArrayNorm (finiteGridTiles k L n a) p (y ∘ finiteGridResidue L) =
      ((n : ℝ) ^ k) ^ p⁻¹ * finiteArrayNorm univ p y := by
  unfold finiteArrayNorm
  change (∑ x ∈ finiteGridTiles k L n a, (fun v => ‖y v‖ ^ p) (finiteGridResidue L x)) ^ p⁻¹ = _
  rw [sum_finiteGridTiles a (fun v => ‖y v‖ ^ p), nsmul_eq_mul, Nat.cast_pow,
    Real.mul_rpow (by positivity) (sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)]

private theorem card_finiteGridTiles (k L n : ℕ) [NeZero L] (a : ℤ) :
    ((finiteGridTiles k L n a).card : ℝ) = (n : ℝ) ^ k * ((Fintype.card (Fin k → ZMod L) : ℕ) : ℝ) := by
  simp [finiteGridTiles, mul_pow]

private theorem finiteGridCycleBound_of_tail {k L : ℕ} [NeZero L] {p : ℝ} (hp : 1 < p)
    {K : (Fin k → ℤ) → ℂ} (hK : Summable (fun j => ‖K j‖)) {C : ℝ}
    (hbound : ∀ J S : Finset (Fin k → ℤ), ∀ a : (Fin k → ℤ) → ℂ,
      finiteArrayNorm S p (fun l => ∑ j ∈ J, a j * K (l - j)) ≤ C * finiteArrayNorm J p a)
    (D : Finset (Fin k → ℤ)) (y : (Fin k → ZMod L) → ℂ) :
    finiteArrayNorm univ p (finiteGridCycleConvolve K y) ≤ C * finiteArrayNorm univ p y +
      (Fintype.card (Fin k → ZMod L) : ℝ) ^ p⁻¹ *
        ((∑ z, ‖y z‖) * (∑' j : {j // j ∉ D}, ‖K j‖)) := by
  let d := ∑ j ∈ D, ∑ i, (j i).natAbs
  have hd (j : Fin k → ℤ) (hj : j ∈ D) (i : Fin k) : |j i| ≤ (d : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast (show (j i).natAbs ≤ d from
      (single_le_sum (f := fun i => (j i).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
        (single_le_sum (f := fun y => ∑ i, (y i).natAbs) (fun _ _ => Nat.zero_le _) hj))
  let Y := finiteArrayNorm univ p y
  let F := finiteArrayNorm univ p (finiteGridCycleConvolve K y)
  let E := (∑ z, ‖y z‖) * (∑' j : {j // j ∉ D}, ‖K j‖)
  let A := (Fintype.card (Fin k → ZMod L) : ℝ) ^ p⁻¹
  have hE : 0 ≤ E := mul_nonneg (sum_nonneg fun _ _ => norm_nonneg _)
    (tsum_nonneg fun _ => norm_nonneg _)
  have hineq (n : ℕ) (hn : 0 < n) :
      F ≤ C * (((1 + (2 * d : ℝ) / n) ^ k) ^ p⁻¹) * Y + A * E := by
    let J := finiteGridTiles k L (n + 2 * d) (-(d : ℤ))
    let S := finiteGridTiles k L n 0
    let a := y ∘ finiteGridResidue L
    let out (l : Fin k → ℤ) := ∑ j ∈ J, a j * K (l - j)
    have he := finiteArrayNorm_le_add_uniform S hp.le
      ((finiteGridCycleConvolve K y) ∘ finiteGridResidue L) out hE
      (fun l hl => norm_finiteGridTruncation_error hK y J D l
        (fun j hj => finiteGridTiles_interior hl (hd j hj)))
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    let N := ((n : ℝ) ^ k) ^ p⁻¹
    have hN : 0 < N := by dsimp [N]; positivity
    have hb := add_le_add_left (hbound J S a) ((S.card : ℝ) ^ p⁻¹ * E)
    have H := he.trans hb
    have hJ := finiteArrayNorm_finiteGridTiles (-(d : ℤ)) p y (n := n + 2 * d)
    have hS := finiteArrayNorm_finiteGridTiles 0 p (finiteGridCycleConvolve K y) (n := n)
    change finiteArrayNorm S p ((finiteGridCycleConvolve K y) ∘ finiteGridResidue L) ≤
      C * finiteArrayNorm J p a + (S.card : ℝ) ^ p⁻¹ * E at H
    rw [hS, hJ, card_finiteGridTiles, Real.mul_rpow (by positivity) (Nat.cast_nonneg _)] at H
    have hratio : (((n + 2 * d : ℕ) : ℝ) ^ k) ^ p⁻¹ =
        N * (((1 + (2 * d : ℝ) / n) ^ k) ^ p⁻¹) := by
      have hfac : ((n + 2 * d : ℕ) : ℝ) = (n : ℝ) * (1 + (2 * d : ℝ) / n) := by
        push_cast
        field_simp
      rw [hfac, mul_pow, Real.mul_rpow (by positivity) (by positivity)]
    rw [hratio] at H
    apply le_of_mul_le_mul_left _ hN
    convert H using 1 <;> first | rfl | ring
  have hlim : Tendsto (fun n : ℕ => ((1 + (2 * d : ℝ) / n) ^ k) ^ p⁻¹) atTop (𝓝 1) := by
    simpa using (((tendsto_const_div_atTop_nhds_zero_nat (2 * d : ℝ)).const_add 1).pow k).rpow_const
      (p := p⁻¹) (Or.inl (by norm_num))
  apply ge_of_tendsto (x := (atTop : Filter ℕ)) (f := fun n : ℕ => C * (((1 + (2 * d : ℝ) / n) ^ k) ^ p⁻¹) * Y + A * E)
  · simpa only [mul_one] using ((hlim.const_mul C).mul_const Y).add_const (A * E)
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact hineq n hn

theorem finiteGridCycleBound_of_lattice {k L : ℕ} [NeZero L] {p : ℝ} (hp : 1 < p)
    {K : (Fin k → ℤ) → ℂ} (hK : Summable (fun j => ‖K j‖)) {C : ℝ}
    (hbound : ∀ J S : Finset (Fin k → ℤ), ∀ a : (Fin k → ℤ) → ℂ,
      finiteArrayNorm S p (fun l => ∑ j ∈ J, a j * K (l - j)) ≤ C * finiteArrayNorm J p a)
    (y : (Fin k → ZMod L) → ℂ) :
    finiteArrayNorm univ p (finiteGridCycleConvolve K y) ≤ C * finiteArrayNorm univ p y := by
  classical
  have htail : Tendsto (fun D : Finset (Fin k → ℤ) => ∑' j : {j // j ∉ D}, ‖K j‖) atTop (𝓝 0) := by
    have hs : Tendsto (fun D : Finset (Fin k → ℤ) => ∑ j ∈ D, ‖K j‖) atTop (𝓝 (∑' j, ‖K j‖)) :=
      hK.hasSum
    have hsub (D : Finset (Fin k → ℤ)) :
        (∑' j, ‖K j‖) - ∑ j ∈ D, ‖K j‖ = ∑' j : {j // j ∉ D}, ‖K j‖ :=
      sub_eq_iff_eq_add'.mpr (hK.sum_add_tsum_compl (s := D)).symm
    simpa only [hsub, sub_self] using (tendsto_const_nhds (x := ∑' j, ‖K j‖)).sub hs
  apply ge_of_tendsto (x := (atTop : Filter (Finset (Fin k → ℤ))))
  · simpa only [mul_zero, add_zero] using (((htail.const_mul (∑ z, ‖y z‖)).const_mul
      ((Fintype.card (Fin k → ZMod L) : ℝ) ^ p⁻¹)).const_add (C * finiteArrayNorm univ p y))
  · exact Eventually.of_forall fun D => finiteGridCycleBound_of_tail hp hK hbound D y

end ShowcaseProofs.D
