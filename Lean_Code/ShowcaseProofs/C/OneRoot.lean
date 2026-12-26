module

public import Lean_Code.ShowcaseProofs.C.SignedStages
public import Lean_Code.PositiveTranslates.Forest.Blocks

@[expose] public section

/-! Coordinates for all visits to a single root of the signed construction. -/

noncomputable section

open Filter Finset MeasureTheory
open scoped ENNReal Topology
open StructuredBases.PositiveTranslates.Forest

namespace ShowcaseProofs

variable {p : ℝ≥0∞} {r : ℝ} {N : ℕ → ℕ}

/-- The scalar left after complete rows have been synthesized. -/
def rowOmega (ρ : ℂ) (ξ : ℂ) (m : ℕ → ℂ) : ℕ → ℂ
  | 0 => ξ
  | n + 1 => ρ * (rowOmega ρ ξ m n - m n)

/-- The coordinates in a row, including the correction along its normalized average. -/
def rowCoord (r : ℝ) (ρ ξ : ℂ) (y : (n : ℕ) → Fin (N n) → ℂ) (n : ℕ) :
    Fin (N n) → ℂ :=
  y n + ((rowOmega ρ ξ (fun l => blockMean r (y l)) n - blockMean r (y n)) / 2) •
    blockUnit r (N n)

theorem rowOmega_eq_sub_sum (ρ ξ : ℂ) (m : ℕ → ℂ) (n : ℕ) :
    rowOmega ρ ξ m n = ρ ^ n * ξ - ∑ l ∈ range n, ρ ^ (n - l) * m l := by
  induction n with
  | zero => simp [rowOmega]
  | succ n ih =>
    rw [rowOmega, ih, sub_sub, mul_sub, mul_add, ← mul_assoc, ← pow_succ',
      sum_range_succ, Nat.add_sub_cancel_left, pow_one, mul_sum]
    congr 2
    apply sum_congr rfl
    intro l hl
    rw [← mul_assoc, ← pow_succ']
    congr 2
    have h := mem_range.mp hl
    omega

theorem rowCoord_mean (hr : 0 < r) (hN : 0 < N n) (ρ ξ : ℂ)
    (y : (n : ℕ) → Fin (N n) → ℂ) :
    blockMean r (rowCoord r ρ ξ y n) =
      blockMean r (y n) +
        (rowOmega ρ ξ (fun l => blockMean r (y l)) n - blockMean r (y n)) / 2 := by
  simp only [rowCoord, map_add, map_smul, blockMean_blockUnit hr hN, smul_eq_mul, mul_one]

section Synthesis

variable [Fact (1 ≤ p)]
  (e : (n : ℕ) → Fin (N n) → LebesgueLp ℂ p) (f : LebesgueLp ℂ p) (β : ℝ)

/-- Synthesis on a single row of private vectors. -/
def rowSynthesis (n : ℕ) : (Fin (N n) → ℂ) →ₗ[ℂ] LebesgueLp ℂ p :=
  Fintype.linearCombination ℂ (e n)

/-- The vectors in the complete row before rescaling by the packet norm. -/
def signedRowAtom (r : ℝ) (n : ℕ) (i : Fin (N n)) : LebesgueLp ℂ p :=
  e n i + (dualScale r (N n) : ℂ) •
    residual β f (fun l => rowSynthesis e l (blockUnit r (N l))) n

omit [Fact (1 ≤ p)] in
theorem sum_signedRowAtom (n : ℕ) (z : Fin (N n) → ℂ) :
    (∑ i, z i • signedRowAtom e f β r n i) =
      rowSynthesis e n z +
        blockMean r z • residual β f (fun l => rowSynthesis e l (blockUnit r (N l))) n := by
  simp only [signedRowAtom, smul_add, smul_smul, sum_add_distrib]
  rw [rowSynthesis, Fintype.linearCombination_apply, blockMean_apply, ← sum_smul, mul_sum]
  congr 2
  exact sum_congr rfl (fun _ _ => mul_comm _ _)

omit [Fact (1 ≤ p)] in
theorem completeRow (hr : 0 < r) (hN : ∀ n, 0 < N n)
    (ρ ξ : ℂ) (hβρ : ρ * (β : ℂ) = 1 / 2)
    (y : (n : ℕ) → Fin (N n) → ℂ) (n : ℕ) :
    (∑ l ∈ range n, ∑ i, rowCoord r ρ ξ y l i • signedRowAtom e f β r l i) =
      ξ • f + (∑ l ∈ range n, rowSynthesis e l (y l)) -
        rowOmega ρ ξ (fun l => blockMean r (y l)) n •
          residual β f (fun l => rowSynthesis e l (blockUnit r (N l))) n := by
  let u (l : ℕ) := rowSynthesis e l (blockUnit r (N l))
  let h (l : ℕ) := residual β f u l
  let ω (l : ℕ) := rowOmega ρ ξ (fun l => blockMean r (y l)) l
  change _ = ξ • f + (∑ l ∈ range n, rowSynthesis e l (y l)) - ω n • h n
  have hnext (l : ℕ) : h (l + 1) = (β : ℂ) • (h l - u l) :=
    RCLike.real_smul_eq_coe_smul _ _
  have hrow (l : ℕ) :
      (∑ i, rowCoord r ρ ξ y l i • signedRowAtom e f β r l i) + ω (l + 1) • h (l + 1) =
        rowSynthesis e l (y l) + ω l • h l := by
    let m := blockMean r (y l)
    let v := ω l - m
    have heq : (ρ * v) * (β : ℂ) = v / 2 := by
      rw [mul_right_comm, hβρ]
      ring
    rw [sum_signedRowAtom, rowCoord_mean hr (hN l), hnext]
    change rowSynthesis e l (y l + (v / 2) • blockUnit r (N l)) +
        (m + v / 2) • h l + (ρ * v) • ((β : ℂ) • (h l - u l)) =
      rowSynthesis e l (y l) + ω l • h l
    rw [map_add, map_smul, smul_smul, heq, smul_sub, add_smul]
    change rowSynthesis e l (y l) + (v / 2) • u l + (m • h l + (v / 2) • h l) +
        ((v / 2) • h l - (v / 2) • u l) = _
    rw [show ω l = m + v by dsimp [v]; ring, add_smul]
    module
  induction n with
  | zero =>
      simp only [sum_range_zero, add_zero]
      exact (sub_self (ξ • f)).symm
  | succ n ih =>
      rw [sum_range_succ, sum_range_succ, ih, eq_sub_iff_add_eq.mpr (hrow n)]
      abel



omit [Fact (1 ≤ p)] in
theorem interruptedRow (hr : 0 < r) (hN : ∀ n, 0 < N n)
    (ρ ξ : ℂ) (hβρ : ρ * (β : ℂ) = 1 / 2)
    (y : (n : ℕ) → Fin (N n) → ℂ) (n k : ℕ) :
    (∑ l ∈ range n, ∑ i, rowCoord r ρ ξ y l i • signedRowAtom e f β r l i) +
        ∑ i, trunc k (rowCoord r ρ ξ y n) i • signedRowAtom e f β r n i =
      ξ • f + (∑ l ∈ range n, rowSynthesis e l (y l)) +
        rowSynthesis e n (trunc k (rowCoord r ρ ξ y n)) -
        (rowOmega ρ ξ (fun l => blockMean r (y l)) n -
          blockMean r (trunc k (rowCoord r ρ ξ y n))) •
            residual β f (fun l => rowSynthesis e l (blockUnit r (N l))) n := by
  rw [completeRow e f β hr hN ρ ξ hβρ, sum_signedRowAtom, sub_smul]
  abel

theorem signedRowAtom_closedSpan (hr : 0 < r) (hN : ∀ n, 0 < N n)
    (ρ : ℂ) (hρ : ‖ρ‖ < 1) (hβρ : ρ * (β : ℂ) = 1 / 2)
    (hnorm : ∀ n, ‖residual β f (fun l => rowSynthesis e l (blockUnit r (N l))) n‖ ≤ 1) :
    let W := (Submodule.span ℂ (Set.range
      (fun z : Σ n, Fin (N n) => signedRowAtom e f β r z.1 z.2))).topologicalClosure
    f ∈ W ∧ ∀ n i, e n i ∈ W := by
  dsimp only
  let W := Submodule.span ℂ (Set.range
    (fun z : Σ n, Fin (N n) => signedRowAtom e f β r z.1 z.2))
  let u (n : ℕ) := rowSynthesis e n (blockUnit r (N n))
  let h (n : ℕ) := residual β f u n
  let S (n : ℕ) := ∑ i, blockUnit r (N n) i • signedRowAtom e f β r n i
  have hS (n : ℕ) : S n = u n + h n := by
    dsimp only [S]
    rw [sum_signedRowAtom, blockMean_blockUnit hr (hN n), one_smul]
  have hstep (n : ℕ) : h n = (1 / 2 : ℂ) • S n + ρ • h (n + 1) := by
    have hnext : h (n + 1) = (β : ℂ) • (h n - u n) := RCLike.real_smul_eq_coe_smul _ _
    rw [hS, hnext, smul_smul, hβρ, smul_add, smul_sub]
    module
  have happ (n m : ℕ) :
      h n = (∑ l ∈ range m, (ρ ^ l * (1 / 2)) • S (n + l)) + ρ ^ m • h (n + m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, pow_succ, ← smul_smul, ← smul_smul, add_assoc, ← smul_add]
      rw [show n + (m + 1) = n + m + 1 by omega, ← hstep (n + m)]
      exact ih
  have hW (n : ℕ) : h n ∈ W.topologicalClosure := by
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
    let approx (m : ℕ) := ∑ l ∈ range m, (ρ ^ l * (1 / 2)) • S (n + l)
    have happrox : Tendsto approx atTop (𝓝 (h n)) := by
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg ρ) hρ
      apply squeeze_zero (fun _ => norm_nonneg _) _ hpow
      intro m
      have heq : approx m - h n = -(ρ ^ m • h (n + m)) := by
        have hm : h n = approx m + ρ ^ m • h (n + m) := happ n m
        rw [hm]
        abel
      rw [heq, norm_neg, norm_smul, norm_pow]
      exact (mul_le_mul_of_nonneg_left (hnorm _) (pow_nonneg (norm_nonneg _) _)).trans_eq (mul_one _)
    apply mem_closure_of_tendsto happrox
    apply Eventually.of_forall
    intro m
    apply W.sum_mem
    intro l _
    apply W.smul_mem
    apply W.sum_mem
    intro i _
    exact W.smul_mem _ (Submodule.subset_span ⟨⟨n + l, i⟩, rfl⟩)
  refine ⟨hW 0, fun n i => ?_⟩
  have hv : signedRowAtom e f β r n i ∈ W.topologicalClosure :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨⟨n, i⟩, rfl⟩)
  have hs := W.topologicalClosure.sub_mem hv (W.topologicalClosure.smul_mem
    (dualScale r (N n) : ℂ) (hW n))
  change e n i ∈ W.topologicalClosure
  simpa only [signedRowAtom, h, u, add_sub_cancel_right] using hs

end Synthesis


section ScalarBounds

variable {ι : Type*}

/-- The finite ℓᵣ seminorm of a coefficient family on a given set. -/
private def finiteCoeffNorm (r : ℝ) (s : Finset ι) (a : ι → ℂ) : ℝ :=
  (∑ i ∈ s, ‖a i‖ ^ r) ^ (1 / r)

private theorem finiteCoeffNorm_nonneg (r : ℝ) (s : Finset ι) (a : ι → ℂ) :
    0 ≤ finiteCoeffNorm r s a := by
  unfold finiteCoeffNorm
  positivity

private theorem finiteCoeffNorm_bound (r : ℝ) (hr : 0 < r) (s : Finset ι)
    (a : ι → ℂ) (b : ι → ℝ) (hb : ∀ i ∈ s, ‖a i‖ ≤ b i) :
    finiteCoeffNorm r s a ≤ (∑ i ∈ s, b i ^ r) ^ (1 / r) := by
  apply Real.rpow_le_rpow (sum_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)) _
    (one_div_nonneg.mpr hr.le)
  exact sum_le_sum (fun i hi => Real.rpow_le_rpow (norm_nonneg _) (hb i hi) hr.le)

private theorem finiteCoeffNorm_add (r : ℝ) (hr : 1 ≤ r) (s : Finset ι) (a b : ι → ℂ) :
    finiteCoeffNorm r s (a + b) ≤ finiteCoeffNorm r s a + finiteCoeffNorm r s b := by
  exact (finiteCoeffNorm_bound r (zero_lt_one.trans_le hr) s _ (fun i => ‖a i‖ + ‖b i‖)
    (fun i _ => norm_add_le _ _)).trans (Real.Lp_add_le_of_nonneg s (p := r) hr
      (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _))

private theorem finiteCoeffNorm_sub (r : ℝ) (hr : 1 ≤ r) (s : Finset ι) (a b : ι → ℂ) :
    finiteCoeffNorm r s (a - b) ≤ finiteCoeffNorm r s a + finiteCoeffNorm r s b := by
  simpa only [sub_eq_add_neg, finiteCoeffNorm, Pi.neg_apply, norm_neg] using
    finiteCoeffNorm_add r hr s a (-b)

private theorem finiteCoeffNorm_mul (r : ℝ) (hr : 0 < r) (s : Finset ι) (c : ℂ) (a : ι → ℂ) :
    finiteCoeffNorm r s (fun i => c * a i) = ‖c‖ * finiteCoeffNorm r s a := by
  simp only [finiteCoeffNorm, norm_mul, Real.mul_rpow (norm_nonneg c) (norm_nonneg _), ← mul_sum]
  rw [Real.mul_rpow (Real.rpow_nonneg (norm_nonneg c) _)
    (sum_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)),
    ← Real.rpow_mul (norm_nonneg c), mul_one_div_cancel hr.ne', Real.rpow_one]

private theorem rowOmega_add (ρ ξ ξ' : ℂ) (m m' : ℕ → ℂ) (n : ℕ) :
    rowOmega ρ (ξ + ξ') (m + m') n = rowOmega ρ ξ m n + rowOmega ρ ξ' m' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [rowOmega, Pi.add_apply, ih]
    ring

private theorem norm_rowOmega_zero_input (ρ ξ : ℂ) (n : ℕ) :
    rowOmega ρ ξ 0 n = ρ ^ n * ξ := by
  simp [rowOmega_eq_sub_sum]

private theorem finiteCoeffNorm_rowOmega_zero_initial (hr : 1 ≤ r)
    (ρ : ℂ) (hρ : ‖ρ‖ < 1) (m : ℕ → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hm : ∀ n, finiteCoeffNorm r (range n) m ≤ B) (n : ℕ) :
    finiteCoeffNorm r (range n) (rowOmega ρ 0 m) ≤ ‖ρ‖ / (1 - ‖ρ‖) * B := by
  have hr0 := zero_lt_one.trans_le hr
  have hden := sub_pos.mpr hρ
  induction n with
  | zero =>
    simp only [range_zero, finiteCoeffNorm, sum_empty, Real.zero_rpow (ne_of_gt (by positivity : 0 < 1 / r))]
    positivity
  | succ n ih =>
    have hleft : finiteCoeffNorm r (range (n + 1)) (rowOmega ρ 0 m) =
        ‖ρ‖ * finiteCoeffNorm r (range n) (rowOmega ρ 0 m - m) := by
      rw [← finiteCoeffNorm_mul r hr0]
      simp only [finiteCoeffNorm, sum_range_succ', rowOmega, norm_zero,
        Real.zero_rpow hr0.ne', add_zero, Pi.sub_apply]
    rw [hleft]
    calc
      _ ≤ ‖ρ‖ * (finiteCoeffNorm r (range n) (rowOmega ρ 0 m) + finiteCoeffNorm r (range n) m) :=
        mul_le_mul_of_nonneg_left (finiteCoeffNorm_sub r hr _ _ _) (norm_nonneg _)
      _ ≤ ‖ρ‖ * (‖ρ‖ / (1 - ‖ρ‖) * B + B) :=
        mul_le_mul_of_nonneg_left (add_le_add ih (hm n)) (norm_nonneg _)
      _ = _ := by field_simp; ring

private theorem finiteCoeffNorm_rowOmega_zero_input (hr : 0 < r)
    (ρ ξ : ℂ) (hρ : ‖ρ‖ ^ r < 1) (n : ℕ) :
    finiteCoeffNorm r (range n) (rowOmega ρ ξ 0) ≤ (1 / (1 - ‖ρ‖ ^ r)) ^ (1 / r) * ‖ξ‖ := by
  have hρ0 : 0 ≤ ‖ρ‖ ^ r := Real.rpow_nonneg (norm_nonneg _) _
  have hs : (∑ i ∈ range n, (‖ρ‖ ^ r) ^ i) ≤ 1 / (1 - ‖ρ‖ ^ r) := by
    rw [one_div, ← tsum_geometric_of_lt_one hρ0 hρ]
    exact (summable_geometric_of_lt_one hρ0 hρ).sum_le_tsum _ (fun i _ => pow_nonneg hρ0 i)
  have he : (∑ i ∈ range n, ‖rowOmega ρ ξ 0 i‖ ^ r) =
      (∑ i ∈ range n, (‖ρ‖ ^ r) ^ i) * ‖ξ‖ ^ r := by
    rw [sum_mul]
    apply sum_congr rfl
    intro i _
    rw [norm_rowOmega_zero_input, norm_mul, norm_pow,
      Real.mul_rpow (by positivity) (norm_nonneg _), ← Real.rpow_natCast_mul (norm_nonneg _),
      mul_comm (i : ℝ), Real.rpow_mul_natCast (norm_nonneg _)]
  rw [finiteCoeffNorm, he,
    Real.mul_rpow (sum_nonneg (fun i _ => pow_nonneg hρ0 i)) (Real.rpow_nonneg (norm_nonneg _) _),
    ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hr.ne', Real.rpow_one]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (sum_nonneg (fun i _ => pow_nonneg hρ0 i)) hs (one_div_nonneg.mpr hr.le))
    (norm_nonneg _)

/-- Finite convolution bound for the residual coefficient. -/
theorem rowOmega_bound (hr : 1 ≤ r) (ρ ξ : ℂ) (hρ : ‖ρ‖ < 1) (hρr : ‖ρ‖ ^ r < 1)
    (m : ℕ → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hm : ∀ n, (∑ i ∈ range n, ‖m i‖ ^ r) ^ (1 / r) ≤ B) (n : ℕ) :
    (∑ i ∈ range n, ‖rowOmega ρ ξ m i‖ ^ r) ^ (1 / r) ≤
      (1 / (1 - ‖ρ‖ ^ r)) ^ (1 / r) * ‖ξ‖ + ‖ρ‖ / (1 - ‖ρ‖) * B := by
  have he : rowOmega ρ ξ m = rowOmega ρ ξ 0 + rowOmega ρ 0 m := by
    funext i
    simpa only [Pi.add_apply, add_zero, zero_add] using rowOmega_add ρ ξ 0 0 m i
  change finiteCoeffNorm r (range n) _ ≤ _
  rw [he]
  exact (finiteCoeffNorm_add r hr _ _ _).trans
    (add_le_add (finiteCoeffNorm_rowOmega_zero_input (zero_lt_one.trans_le hr) ρ ξ hρr n)
      (finiteCoeffNorm_rowOmega_zero_initial hr ρ hρ m hB hm n))

end ScalarBounds


/-- Evaluation on the scalar data of a test atom. The preceding rows cancel, the
own row gives a singleton, and all subsequent scalar residuals vanish. -/
theorem rowCoord_atom (hr : 0 < r) (hN : ∀ n, 0 < N n) (β ρ : ℂ)
    (hβρ : ρ * β = 1 / 2) (l : ℕ) (k : Fin (N l)) (y : (n : ℕ) → Fin (N n) → ℂ)
    (hearly : ∀ n < l, y n = (-(dualScale r (N l) : ℂ) * β ^ (l - n)) • blockUnit r (N n))
    (hself : y l = Pi.single k 1) (hlate : ∀ n > l, y n = 0)
    (n : ℕ) (i : Fin (N n)) :
    rowCoord r ρ ((dualScale r (N l) : ℂ) * β ^ l) y n i =
      if h : n = l then if Fin.cast (congrArg N h) i = k then 1 else 0 else 0 := by
  classical
  let s : ℂ := dualScale r (N l)
  let m (j : ℕ) := blockMean r (y j)
  let ω (j : ℕ) := rowOmega ρ (s * β ^ l) m j
  have hw (j : ℕ) (hj : j ≤ l) : ω j = s * β ^ (l - j) := by
    induction j with
    | zero => simp [ω, rowOmega]
    | succ j ih =>
      have hlt : j < l := by omega
      have hm : m j = -s * β ^ (l - j) := by
        dsimp [m, s]
        rw [hearly j hlt, map_smul, blockMean_blockUnit hr (hN j), smul_eq_mul, mul_one]
      change ρ * (ω j - m j) = _
      rw [ih hlt.le, hm, show l - j = (l - (j + 1)) + 1 by omega, pow_succ]
      calc
        _ = 2 * (ρ * β) * (s * β ^ (l - (j + 1))) := by ring
        _ = _ := by rw [hβρ]; ring
  have hml : m l = s := by
    dsimp [m, s]
    rw [hself, blockMean_apply]
    simp [Pi.single_apply]
  have hzero (j : ℕ) (hj : l < j) : ω j = 0 := by
    induction j with
    | zero => omega
    | succ j ih =>
      change ρ * (ω j - m j) = 0
      by_cases hjl : j = l
      · subst j
        rw [hw l le_rfl, Nat.sub_self, pow_zero, mul_one, hml, sub_self, mul_zero]
      · have hlt : l < j := by omega
        rw [ih hlt, show m j = 0 by simp only [m, hlate j hlt, map_zero], sub_zero, mul_zero]
  change (y n + ((ω n - m n) / 2) • blockUnit r (N n)) i = _
  rcases lt_trichotomy n l with h | h | h
  · rw [dite_eq_right h.ne, hw n h.le]
    have hm : m n = -s * β ^ (l - n) := by
      dsimp [m, s]
      rw [hearly n h, map_smul, blockMean_blockUnit hr (hN n), smul_eq_mul, mul_one]
    rw [hm, hearly n h]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    dsimp [s]
    ring
  · subst n
    rw [dite_eq_left rfl, hw l le_rfl, hml, Nat.sub_self, pow_zero, mul_one, sub_self,
      zero_div, zero_smul, add_zero, hself, Fin.cast_eq_self]
    simp [Pi.single_apply]
  · rw [dite_eq_right h.ne', hzero n h, show m n = 0 by simp only [m, hlate n h, map_zero],
      hlate n h, sub_self, zero_div, zero_smul, add_zero]
    rfl


/-- The same one-root coordinates used in the row identities satisfy an ℓᵣ lower
estimate for the reference atoms, provided the scalar residual has its geometric bounds. -/
theorem row_coeff_bound (hr : 1 ≤ r) (hN : ∀ n, 0 < N n)
    (ρ ξ : ℂ) (hρ : ‖ρ‖ < 1) (hρr : ‖ρ‖ ^ r < 1)
    (hroot : (1 / (1 - ‖ρ‖ ^ r)) ^ (1 / r) ≤ 2) (hgeom : ‖ρ‖ / (1 - ‖ρ‖) ≤ 3)
    (y : (n : ℕ) → Fin (N n) → ℂ) {Y : ℝ} (hY : 0 ≤ Y)
    (hy : ∀ n, (∑ j ∈ range n, ∑ i, ‖y j i‖ ^ r) ^ (1 / r) ≤ Y)
    (n : ℕ) :
    (∑ j ∈ range n, ∑ i, ‖rowCoord r ρ ξ y j i‖ ^ r) ^ (1 / r) ≤ ‖ξ‖ + 3 * Y := by
  let b (j : ℕ) := finiteCoeffNorm r univ (y j)
  let m (j : ℕ) := blockMean r (y j)
  let ω := rowOmega ρ ξ m
  have hr0 := zero_lt_one.trans_le hr
  have hbr (j : ℕ) : b j ^ r = ∑ i, ‖y j i‖ ^ r := by
    dsimp [b, finiteCoeffNorm]
    rw [← Real.rpow_mul (sum_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)),
      one_div_mul_cancel hr0.ne', Real.rpow_one]
  have hm (j : ℕ) : ‖m j‖ ≤ b j := by
    apply (Real.rpow_le_rpow_iff (norm_nonneg _) (finiteCoeffNorm_nonneg _ _ _) hr0).mp
    rw [hbr]
    exact norm_blockMean_rpow_le hr (hN j) (y j)
  have hmY (k : ℕ) : (∑ j ∈ range k, ‖m j‖ ^ r) ^ (1 / r) ≤ Y := by
    change finiteCoeffNorm r (range k) m ≤ Y
    apply (finiteCoeffNorm_bound r hr0 (range k) m b (fun j _ => hm j)).trans
    simpa only [hbr] using hy k
  have hω : (∑ j ∈ range n, ‖ω j‖ ^ r) ^ (1 / r) ≤ 2 * ‖ξ‖ + 3 * Y :=
    (rowOmega_bound hr ρ ξ hρ hρr m hY hmY n).trans
      (add_le_add (mul_le_mul_of_nonneg_right hroot (norm_nonneg _))
        (mul_le_mul_of_nonneg_right hgeom hY))
  have hz (j : ℕ) : finiteCoeffNorm r univ (rowCoord r ρ ξ y j) ≤ (3 / 2) * b j + (1 / 2) * ‖ω j‖ := by
    let c : ℂ := (ω j - m j) / 2
    have hc : ‖c‖ ≤ (‖ω j‖ + b j) / 2 := by
      dsimp [c]
      rw [norm_div, RCLike.norm_two]
      exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans
        (add_le_add le_rfl (hm j))) (by norm_num)
    have hu : finiteCoeffNorm r univ (c • blockUnit r (N j)) = ‖c‖ := by
      change finiteCoeffNorm r univ (fun i => c * blockUnit r (N j) i) = _
      rw [finiteCoeffNorm_mul r hr0, finiteCoeffNorm, sum_norm_blockUnit_rpow hr0 (hN j),
        Real.one_rpow, mul_one]
    change finiteCoeffNorm r univ (y j + c • blockUnit r (N j)) ≤ _
    apply (finiteCoeffNorm_add r hr _ _ _).trans
    rw [hu]
    change b j + ‖c‖ ≤ _
    linarith
  have hzr (j : ℕ) : finiteCoeffNorm r univ (rowCoord r ρ ξ y j) ^ r =
      ∑ i, ‖rowCoord r ρ ξ y j i‖ ^ r := by
    unfold finiteCoeffNorm
    rw [← Real.rpow_mul (sum_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)),
      one_div_mul_cancel hr0.ne', Real.rpow_one]
  have hb0 (j : ℕ) : 0 ≤ b j := finiteCoeffNorm_nonneg _ _ _
  have houter := sum_le_sum (s := range n) (fun j _ =>
    Real.rpow_le_rpow (finiteCoeffNorm_nonneg _ _ _) (hz j) hr0.le)
  simp only [hzr] at houter
  have hcoeff := Real.rpow_le_rpow
    (sum_nonneg (fun j _ => sum_nonneg (fun i _ => Real.rpow_nonneg (norm_nonneg _) _))) houter
    (one_div_nonneg.mpr hr0.le)
  apply hcoeff.trans
  apply (Real.Lp_add_le_of_nonneg (range n) hr
    (fun j _ => mul_nonneg (by norm_num) (hb0 j))
    (fun j _ => mul_nonneg (by norm_num) (norm_nonneg (ω j)))).trans
  have hscale (c : ℝ) (hc : 0 ≤ c) (a : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j) :
      (∑ j ∈ range n, (c * a j) ^ r) ^ (1 / r) =
        c * (∑ j ∈ range n, a j ^ r) ^ (1 / r) := by
    simp_rw [Real.mul_rpow hc (ha _), ← mul_sum]
    rw [Real.mul_rpow (Real.rpow_nonneg hc _) (sum_nonneg (fun j _ => Real.rpow_nonneg (ha j) _)),
      ← Real.rpow_mul hc, mul_one_div_cancel hr0.ne', Real.rpow_one]
  rw [hscale _ (by norm_num) b hb0, hscale _ (by norm_num) (fun j => ‖ω j‖) (fun _ => norm_nonneg _)]
  simp only [hbr]
  have hy' := hy n
  linarith


/-- For the dual factor of the signed recursion, Hölder bounds the coordinate-driven
residual at a single visit by the norm of its input. -/
theorem norm_rowOmega_zero_initial_le {q : ℝ} (hrq : r.HolderConjugate q)
    (ρ : ℂ) (hρq : ‖ρ‖ ^ q ≤ 1 / 2) (m : ℕ → ℂ) {B : ℝ}
    (hm : ∀ n, (∑ i ∈ range n, ‖m i‖ ^ r) ^ (1 / r) ≤ B) (n : ℕ) :
    ‖rowOmega ρ 0 m n‖ ≤ B := by
  let u (i : ℕ) := ‖ρ ^ (n - i)‖
  have hu (i : ℕ) : u i ^ q = (‖ρ‖ ^ q) ^ (n - i) := by
    dsimp [u]
    rw [norm_pow, ← Real.rpow_natCast_mul (norm_nonneg _), mul_comm (_ : ℝ) q,
      Real.rpow_mul_natCast (norm_nonneg _)]
  have hgeom : ∑ i ∈ range n, (1 / 2 : ℝ) ^ (i + 1) ≤ 1 := by
    calc
      _ = (1 / 2 : ℝ) * ∑ i ∈ range n, (1 / 2 : ℝ) ^ i := by
        rw [mul_sum]
        simp only [pow_succ']
      _ ≤ (1 / 2 : ℝ) * 2 := by
        have h := summable_geometric_two.sum_le_tsum (range n) (fun i _ => by positivity)
        rw [tsum_geometric_two] at h
        exact mul_le_mul_of_nonneg_left h (by norm_num)
      _ = 1 := by norm_num
  have hsum : ∑ i ∈ range n, u i ^ q ≤ 1 := by
    calc
      _ ≤ ∑ i ∈ range n, (1 / 2 : ℝ) ^ (n - i) := by
        apply sum_le_sum
        intro i _
        rw [hu]
        exact pow_le_pow_left₀ (Real.rpow_nonneg (norm_nonneg _) _) hρq _
      _ = ∑ i ∈ range n, (1 / 2 : ℝ) ^ (i + 1) := by
        rw [← sum_range_reflect (fun i => (1 / 2 : ℝ) ^ (i + 1))]
        apply sum_congr rfl
        intro i hi
        congr 1
        have h := Finset.mem_range.mp hi
        omega
      _ ≤ 1 := hgeom
  have hroot : (∑ i ∈ range n, u i ^ q) ^ (1 / q) ≤ 1 := by
    calc
      _ ≤ (1 : ℝ) ^ (1 / q) := Real.rpow_le_rpow
        (sum_nonneg (fun i _ => Real.rpow_nonneg (norm_nonneg _) _))
        hsum (one_div_nonneg.mpr hrq.right_pos.le)
      _ = 1 := Real.one_rpow _
  rw [rowOmega_eq_sub_sum, mul_zero, zero_sub, norm_neg]
  calc
    _ ≤ ∑ i ∈ range n, u i * ‖m i‖ := by
      simpa only [norm_mul] using norm_sum_le (range n) (fun i => ρ ^ (n - i) * m i)
    _ ≤ (∑ i ∈ range n, u i ^ q) ^ (1 / q) * (∑ i ∈ range n, ‖m i‖ ^ r) ^ (1 / r) :=
      Real.inner_le_Lp_mul_Lq_of_nonneg (range n) hrq.symm
        (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _)
    _ ≤ 1 * B := mul_le_mul hroot (hm n) (by positivity) zero_le_one
    _ = B := one_mul _

theorem signedRecursion_factors (hr : 2 ≤ r) :
    let β := primalScale r 2
    let ρ : ℂ := dualScale r 2
    let q := Real.conjExponent r
    ρ * (β : ℂ) = 1 / 2 ∧ ‖ρ‖ < 1 ∧ ‖ρ‖ ^ q = 1 / 2 ∧ ‖ρ‖ ^ r ≤ 1 / 2 ∧
      (1 / (1 - ‖ρ‖ ^ r)) ^ (1 / r) ≤ 2 ∧ ‖ρ‖ / (1 - ‖ρ‖) ≤ 3 := by
  let β := primalScale r 2
  let ρR := dualScale r 2
  let ρ : ℂ := ρR
  let q := Real.conjExponent r
  have hr0 : 0 < r := by linarith
  have hr1 : 1 < r := by linarith
  have hρpos : 0 < ρR := dualScale_pos _ (by decide)
  have hnρ : ‖ρ‖ = ρR := by
    dsimp [ρ]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρpos]
  have hβρ : ρ * (β : ℂ) = 1 / 2 := by
    have hh := card_mul_primalScale_mul_dualScale hr0 (n := 2) (by decide)
    change 2 * β * ρR = 1 at hh
    have he : ρR * β = 1 / 2 := by linarith
    have heC := congrArg Complex.ofReal he
    simpa only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using heC
  have hρq : ‖ρ‖ ^ q = 1 / 2 := by
    rw [hnρ]
    dsimp only [ρR, dualScale]
    rw [← Real.rpow_mul (by norm_num)]
    have he : (-(r - 1) / r) * q = -1 := by
      change (-(r - 1) / r) * (r / (r - 1)) = -1
      field_simp [hr0.ne', (sub_pos.mpr hr1).ne']
    rw [he, Real.rpow_neg_one, one_div]
    norm_num
  have hρr : ‖ρ‖ ^ r ≤ 1 / 2 := by
    rw [hnρ]
    dsimp only [ρR, dualScale]
    rw [← Real.rpow_mul (by norm_num),
      div_mul_cancel₀ _ hr0.ne', show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by
        rw [Real.rpow_neg_one]; norm_num]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith
  have hρ3 : ‖ρ‖ ≤ 3 / 4 := by
    have he : (‖ρ‖ : ℝ) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [hnρ]
      dsimp only [ρR, dualScale]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      rw [div_le_iff₀ hr0]
      linarith
    refine he.trans ?_
    apply (Real.rpow_le_rpow_iff (by positivity) (by norm_num) (show 0 < (2 : ℝ) by norm_num)).mp
    rw [← Real.rpow_mul (by norm_num), show -(1 / 2 : ℝ) * 2 = -1 by norm_num, Real.rpow_neg_one,
      Real.rpow_two]
    norm_num
  have hρ1 : ‖ρ‖ < 1 := hρ3.trans_lt (by norm_num)
  refine ⟨hβρ, hρ1, hρq, hρr, ?_, ?_⟩
  · calc
      _ ≤ (2 : ℝ) ^ (1 / r) := by
        have hden : 0 < 1 - ‖ρ‖ ^ r := by linarith
        apply Real.rpow_le_rpow (div_nonneg zero_le_one hden.le) _ (by positivity)
        rw [div_le_iff₀ hden]
        linarith
      _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num)
        ((div_le_one hr0).mpr (by linarith))
      _ = _ := Real.rpow_one _
  · rw [div_le_iff₀ (sub_pos.mpr hρ1)]
    linarith


section Cut

variable [Fact (1 ≤ p)]
  (e : (n : ℕ) → Fin (N n) → LebesgueLp ℂ p) (f : LebesgueLp ℂ p) (β : ℝ)

def rowZeta (r : ℝ) (n : ℕ) : LebesgueLp ℂ p :=
  residual β f (fun l => rowSynthesis e l (blockUnit r (N l))) n - β ^ n • f

def rowCutTheta (r : ℝ) (ρ ξ : ℂ) (y : (n : ℕ) → Fin (N n) → ℂ) (n k : ℕ) : ℂ :=
  rowOmega ρ ξ (fun l => blockMean r (y l)) n - blockMean r (trunc k (rowCoord r ρ ξ y n))

def rowCutRoot (β r : ℝ) (ρ ξ : ℂ) (y : (n : ℕ) → Fin (N n) → ℂ) (n k : ℕ) : ℂ :=
  ξ - rowCutTheta r ρ ξ y n k * (β : ℂ) ^ n

def rowCutPart (r : ℝ) (ρ ξ : ℂ) (y : (n : ℕ) → Fin (N n) → ℂ) (n k : ℕ) :
    LebesgueLp ℂ p :=
  (∑ l ∈ range n, rowSynthesis e l (y l)) + rowSynthesis e n (trunc k (rowCoord r ρ ξ y n)) -
    rowCutTheta r ρ ξ y n k • rowZeta e f β r n

omit [Fact (1 ≤ p)] in
theorem interruptedRow_root_part (hr : 0 < r) (hN : ∀ n, 0 < N n)
    (ρ ξ : ℂ) (hβρ : ρ * (β : ℂ) = 1 / 2)
    (y : (n : ℕ) → Fin (N n) → ℂ) (n k : ℕ) :
    (∑ l ∈ range n, ∑ i, rowCoord r ρ ξ y l i • signedRowAtom e f β r l i) +
        ∑ i, trunc k (rowCoord r ρ ξ y n) i • signedRowAtom e f β r n i =
      rowCutRoot β r ρ ξ y n k • f + rowCutPart e f β r ρ ξ y n k := by
  rw [interruptedRow e f β hr hN ρ ξ hβρ]
  let θ := rowCutTheta r ρ ξ y n k
  let h := residual β f (fun l => rowSynthesis e l (blockUnit r (N l))) n
  let A := ∑ l ∈ range n, rowSynthesis e l (y l)
  let B := rowSynthesis e n (trunc k (rowCoord r ρ ξ y n))
  change ξ • f + A + B - θ • h = (ξ - θ * (β : ℂ) ^ n) • f + (A + B - θ • (h - β ^ n • f))
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.ofReal_pow]
  module

private theorem finiteCoeffNorm_trunc (hr : 0 < r) (n k : ℕ) (z : Fin (N n) → ℂ) :
    finiteCoeffNorm r univ (trunc k z) ≤ finiteCoeffNorm r univ z :=
  finiteCoeffNorm_bound r hr _ _ _ (fun i _ => norm_trunc_apply_le k z i)

private theorem finiteCoeffNorm_blockUnit (hr : 0 < r) (hN : 0 < N n) :
    finiteCoeffNorm r univ (blockUnit r (N n)) = 1 := by
  simp only [finiteCoeffNorm, sum_norm_blockUnit_rpow hr hN, Real.one_rpow]

private theorem norm_blockMean_le_finiteCoeffNorm (hr : 1 ≤ r) (hN : 0 < N n)
    (z : Fin (N n) → ℂ) : ‖blockMean r z‖ ≤ finiteCoeffNorm r univ z := by
  have hr0 := zero_lt_one.trans_le hr
  apply (Real.rpow_le_rpow_iff (norm_nonneg _) (finiteCoeffNorm_nonneg _ _ _) hr0).mp
  rw [finiteCoeffNorm, ← Real.rpow_mul (sum_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)),
    one_div_mul_cancel hr0.ne', Real.rpow_one]
  exact norm_blockMean_rpow_le hr hN z

/-- The coordinate-driven part of a cut has a small root coefficient and a bounded
coordinate remainder. Both are for the same cut and same one-root functionals. -/
theorem interruptedRow_coordinate_bounds
    {q : ℝ} (hrq : r.HolderConjugate q) (hN : ∀ n, 0 < N n)
    (hβ : 0 ≤ β) (ρ : ℂ) (hρq : ‖ρ‖ ^ q ≤ 1 / 2)
    (y : (n : ℕ) → Fin (N n) → ℂ) {Y : ℝ} (hY : 0 ≤ Y)
    (hy : ∀ n, (∑ l ∈ range n, ∑ i, ‖y l i‖ ^ r) ^ (1 / r) ≤ Y)
    (hsyn : ∀ n z, ‖rowSynthesis e n z‖ = (∑ i, ‖z i‖ ^ r) ^ (1 / r))
    (hprefix : ∀ n, ‖∑ l ∈ range n, rowSynthesis e l (y l)‖ ≤ Y)
    (hzeta : ∀ n, ‖rowZeta e f β r n‖ ≤ 1) (n k : ℕ) :
    ‖rowCutRoot β r ρ 0 y n k‖ ≤ 3 * β ^ n * Y ∧
      ‖rowCutPart e f β r ρ 0 y n k‖ ≤ 6 * Y := by
  let m (l : ℕ) := blockMean r (y l)
  let ω := rowOmega ρ 0 m
  let θ := rowCutTheta r ρ 0 y n k
  let v := ω n - m n
  let z (l : ℕ) := rowCoord r ρ 0 y l
  have hr := hrq.left_pos
  have hr1 := hrq.lt.le
  have hmY (l : ℕ) : (∑ j ∈ range l, ‖m j‖ ^ r) ^ (1 / r) ≤ Y := by
    apply le_trans _ (hy l)
    apply Real.rpow_le_rpow (sum_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)) _
      (one_div_nonneg.mpr hr.le)
    exact sum_le_sum (fun j _ => norm_blockMean_rpow_le hr1 (hN j) (y j))
  have hω : ‖ω n‖ ≤ Y := norm_rowOmega_zero_initial_le hrq ρ hρq m hmY n
  have hb : finiteCoeffNorm r univ (y n) ≤ Y := by
    change (∑ i, ‖y n i‖ ^ r) ^ (1 / r) ≤ _
    refine (Real.rpow_le_rpow (sum_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)) ?_
      (one_div_nonneg.mpr hr.le)).trans (hy (n + 1))
    rw [sum_range_succ]
    exact le_add_of_nonneg_left (sum_nonneg (fun j _ =>
      sum_nonneg (fun i _ => Real.rpow_nonneg (norm_nonneg (y j i)) r)))
  have hm : ‖m n‖ ≤ Y := (norm_blockMean_le_finiteCoeffNorm hr1 (hN n) _).trans hb
  have hv : ‖v‖ ≤ 2 * Y := by
    have h := (norm_sub_le (ω n) (m n)).trans (add_le_add hω hm)
    linarith
  have hv2 : ‖v / 2‖ ≤ Y := by
    rw [norm_div, RCLike.norm_two, div_le_iff₀ (by norm_num)]
    linarith
  have hcorr : finiteCoeffNorm r univ ((v / 2) • blockUnit r (N n)) = ‖v / 2‖ := by
    change finiteCoeffNorm r univ (fun i => (v / 2) * blockUnit r (N n) i) = _
    rw [finiteCoeffNorm_mul r hr, finiteCoeffNorm_blockUnit hr (hN n), mul_one]
  have hz : finiteCoeffNorm r univ (z n) ≤ 2 * Y := by
    change finiteCoeffNorm r univ (y n + (v / 2) • blockUnit r (N n)) ≤ _
    refine (finiteCoeffNorm_add r hr1 _ _ _).trans ?_
    rw [hcorr]
    linarith
  have hcut : finiteCoeffNorm r univ (trunc k (z n)) ≤ 2 * Y :=
    (finiteCoeffNorm_trunc hr n k (z n)).trans hz
  have hθ : ‖θ‖ ≤ 3 * Y := by
    change ‖ω n - blockMean r (trunc k (z n))‖ ≤ _
    have hm' := (norm_blockMean_le_finiteCoeffNorm hr1 (hN n) _).trans hcut
    linarith [norm_sub_le (ω n) (blockMean r (trunc k (z n)))]
  constructor
  · change ‖(0 : ℂ) - θ * (β : ℂ) ^ n‖ ≤ _
    rw [zero_sub, norm_neg, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hβ]
    exact (mul_le_mul_of_nonneg_right hθ (pow_nonneg hβ _)).trans_eq (by ring)
  · have hcoord : ‖rowSynthesis e n (trunc k (z n))‖ ≤ 2 * Y := by
      rw [hsyn]
      exact hcut
    have hres : ‖θ • rowZeta e f β r n‖ ≤ 3 * Y := by
      rw [norm_smul]
      exact (mul_le_mul hθ (hzeta n) (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
    change ‖(∑ l ∈ range n, rowSynthesis e l (y l)) + rowSynthesis e n (trunc k (z n)) -
      θ • rowZeta e f β r n‖ ≤ _
    apply (norm_sub_le _ _).trans
    linarith [norm_add_le (∑ l ∈ range n, rowSynthesis e l (y l))
      (rowSynthesis e n (trunc k (z n))), hprefix n]

/-- The root-driven part of a cut has the scheduled monotone weight and a bounded
coordinate remainder. -/
theorem interruptedRow_root_bounds (hr : 0 < r) (hN : ∀ n, 0 < N n)
    (ρ ξ : ℂ) (hρ : ‖ρ‖ ≤ 1) (hβρ : ρ * (β : ℂ) = 1 / 2)
    (hsyn : ∀ n z, ‖rowSynthesis e n z‖ = (∑ i, ‖z i‖ ^ r) ^ (1 / r))
    (hzeta : ∀ n, ‖rowZeta e f β r n‖ ≤ 1) (n k : ℕ) :
    rowCutRoot (N := N) β r ρ ξ 0 n k =
      ((1 - (1 / 2 : ℝ) ^ n * (1 - truncFrac r (N n) k / 2) : ℝ) : ℂ) * ξ ∧
      ‖rowCutPart e f β r ρ ξ 0 n k‖ ≤ (3 / 2 : ℝ) * ‖ξ‖ := by
  let ω := ρ ^ n * ξ
  let u := truncFrac r (N n) k
  have hu0 : 0 ≤ u := truncFrac_nonneg r (hN n) k
  have hu1 : u ≤ 1 := truncFrac_le_one hr (hN n) k
  have hω : rowOmega ρ ξ (fun l => blockMean r ((0 : (n : ℕ) → Fin (N n) → ℂ) l)) n = ω := by
    simp [ω, rowOmega_eq_sub_sum]
  have hcoord : rowCoord r ρ ξ (0 : (n : ℕ) → Fin (N n) → ℂ) n =
      (ω / 2) • blockUnit r (N n) := by
    simp [rowCoord, rowOmega_eq_sub_sum, ω]
  have hθ : rowCutTheta (N := N) r ρ ξ (0 : (n : ℕ) → Fin (N n) → ℂ) n k =
      ω * (1 - (u : ℂ) / 2) := by
    rw [rowCutTheta, hω, hcoord, map_smul, map_smul, blockMean_trunc_blockUnit, smul_eq_mul]
    change ω - ω / 2 * (u : ℂ) = _
    ring
  have hωnorm : ‖ω‖ ≤ ‖ξ‖ := by
    dsimp [ω]
    rw [norm_mul, norm_pow]
    exact (mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hρ) (norm_nonneg _)).trans_eq
      (one_mul _)
  have hθnorm : ‖ω * (1 - (u : ℂ) / 2)‖ ≤ ‖ξ‖ := by
    rw [norm_mul, show (1 - (u : ℂ) / 2) = ((1 - u / 2 : ℝ) : ℂ) from by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    exact (mul_le_mul hωnorm (by linarith : 1 - u / 2 ≤ 1) (by linarith) (norm_nonneg _)).trans_eq
      (mul_one _)
  constructor
  · rw [rowCutRoot, hθ]
    have he : ω * (1 - (u : ℂ) / 2) * (β : ℂ) ^ n =
        (1 / 2 : ℂ) ^ n * (1 - (u : ℂ) / 2) * ξ := by
      dsimp [ω]
      rw [← hβρ, mul_pow]
      ring
    rw [he]
    push_cast
    ring
  · rw [rowCutPart, hθ, hcoord]
    simp only [Pi.zero_apply, map_zero, sum_const_zero, zero_add, map_smul]
    have hunit : ‖rowSynthesis e n (trunc k (blockUnit r (N n)))‖ ≤ 1 :=
      (show _ ≤ _ from by rw [hsyn]; exact finiteCoeffNorm_trunc hr n k _).trans_eq
        (finiteCoeffNorm_blockUnit hr (hN n))
    have hl : ‖(ω / 2) • rowSynthesis e n (trunc k (blockUnit r (N n)))‖ ≤ ‖ξ‖ / 2 := by
      rw [norm_smul, norm_div, RCLike.norm_two]
      exact (mul_le_mul (div_le_div_of_nonneg_right hωnorm (by norm_num)) hunit
        (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
    have hr' : ‖(ω * (1 - (u : ℂ) / 2)) • rowZeta e f β r n‖ ≤ ‖ξ‖ := by
      rw [norm_smul]
      exact (mul_le_mul hθnorm (hzeta n) (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_one _)
    linarith [norm_sub_le ((ω / 2) • rowSynthesis e n (trunc k (blockUnit r (N n))))
      ((ω * (1 - (u : ℂ) / 2)) • rowZeta e f β r n)]



omit [Fact (1 ≤ p)] in
/-- Both outputs of the interrupted row split linearly into the root and coordinate inputs. -/
theorem rowCut_split (ρ ξ : ℂ) (y : (n : ℕ) → Fin (N n) → ℂ) (n k : ℕ) :
    rowCutRoot β r ρ ξ y n k =
      rowCutRoot (N := N) β r ρ ξ 0 n k + rowCutRoot β r ρ 0 y n k ∧
    rowCutPart e f β r ρ ξ y n k =
      rowCutPart e f β r ρ ξ 0 n k + rowCutPart e f β r ρ 0 y n k := by
  let m (l : ℕ) := blockMean r (y l)
  have hω : rowOmega ρ ξ m n = rowOmega ρ ξ 0 n + rowOmega ρ 0 m n := by
    simpa only [add_zero, zero_add] using rowOmega_add ρ ξ 0 0 m n
  have hm0 : (fun l => blockMean r ((0 : (n : ℕ) → Fin (N n) → ℂ) l)) = 0 := by
    funext l
    simp
  have hcoord : rowCoord r ρ ξ y n =
      rowCoord r ρ ξ (0 : (n : ℕ) → Fin (N n) → ℂ) n + rowCoord r ρ 0 y n := by
    unfold rowCoord
    rw [hm0]
    simp only [Pi.zero_apply, map_zero]
    change y n + ((rowOmega ρ ξ m n - m n) / 2) • blockUnit r (N n) =
      0 + ((rowOmega ρ ξ 0 n - 0) / 2) • blockUnit r (N n) +
        (y n + ((rowOmega ρ 0 m n - m n) / 2) • blockUnit r (N n))
    rw [hω]
    module
  have htheta : rowCutTheta r ρ ξ y n k =
      rowCutTheta (N := N) r ρ ξ 0 n k + rowCutTheta r ρ 0 y n k := by
    unfold rowCutTheta
    rw [hm0, hcoord, map_add, map_add, hω]
    ring
  constructor
  · unfold rowCutRoot
    rw [htheta]
    ring
  · unfold rowCutPart
    rw [htheta, hcoord, map_add, map_add]
    simp only [Pi.zero_apply, map_zero, sum_const_zero, zero_add]
    module

end Cut

end ShowcaseProofs
