module

public import Lean_Code.ShowcaseProofs.Basic

@[expose] public section

/-! An abstract finite-block criterion for a quasi-greedy Schauder basis. -/

noncomputable section

open Filter Finset
open scoped Topology

namespace ShowcaseProofs

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- A uniform bound on coefficients of finite syntheses yields a bound on every finite
subsum of the coefficients of an arbitrary vector. -/
theorem coeff_finset_bound (b : SchauderBasis 𝕜 X) {r L : ℝ} (hr : 0 < r)
    (hfinite : ∀ s : Finset ℕ, ∀ c : ℕ → 𝕜,
      (∑ i ∈ s, ‖c i‖ ^ r) ^ (1 / r) ≤ L * ‖∑ i ∈ s, c i • b i‖)
    (x : X) (s : Finset ℕ) :
    (∑ i ∈ s, ‖b.coord i x‖ ^ r) ^ (1 / r) ≤ L * ‖x‖ := by
  have hs : ∀ᶠ n in atTop, s ⊆ range n := by
    obtain ⟨N, hN⟩ := s.bddAbove
    filter_upwards [eventually_ge_atTop (N + 1)] with n hn i hi
    exact mem_range.mpr (lt_of_le_of_lt (hN hi) (by omega))
  have hlim := StructuredBases.tendsto_expansion b x
  apply ge_of_tendsto (hlim.norm.const_mul L)
  filter_upwards [hs] with n hn
  exact (Real.rpow_le_rpow (sum_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _))
    (sum_le_sum_of_subset_of_nonneg hn (fun _ _ _ => Real.rpow_nonneg (norm_nonneg _) _))
    (by positivity)).trans (hfinite (range n) (fun i => b.coord i x))

/-- Consecutive blocks with private coordinate vectors and one common residual per block.
The disjoint power identity is recorded as a synthesis bound to allow other instances. -/
structure GreedyBlockData (b : SchauderBasis 𝕜 X) (r q : ℝ) where
  size : ℕ → ℕ
  size_zero : size 0 = 1
  size_double : ∀ t, 2 * size t ≤ size (t + 1)
  block : ℕ → ℕ
  ending : ℕ → ℕ
  early_iff : ∀ t i, i < ending t ↔ block i ≤ t
  card_le_size : ∀ t (s : Finset ℕ), (∀ i ∈ s, block i = t) → s.card ≤ size t
  privateVec : ℕ → X
  residual : ℕ → X
  privateScale : ℕ → 𝕜
  residualScale : ℕ → 𝕜
  atom : ∀ i, b i = privateScale (block i) • privateVec i + residualScale (block i) • residual (block i)
  norm_residual : ∀ t, ‖residual t‖ ≤ 1
  synth_private : ∀ (s : Finset ℕ) (a : ℕ → 𝕜),
    ‖∑ i ∈ s, a i • privateVec i‖ ≤ (∑ i ∈ s, ‖a i‖ ^ r) ^ (1 / r)

namespace GreedyBlockData

variable {b : SchauderBasis 𝕜 X} {r q : ℝ} (F : GreedyBlockData b r q)

theorem size_atLeast_succ (t : ℕ) : t + 1 ≤ F.size t := by
  induction t with
  | zero => rw [F.size_zero]
  | succ t ht => have := F.size_double t; omega

theorem size_pos (t : ℕ) : 0 < F.size t := by
  have := F.size_atLeast_succ t
  omega

theorem size_mono : Monotone F.size := by
  apply monotone_nat_of_le_succ
  intro t
  have := F.size_double t
  omega

private theorem exists_threshold_block {d : ℕ} (hd : 0 < d) :
    ∃ t, F.size t ≤ d ∧ d < F.size (t + 1) := by
  have hex : ∃ t, d < F.size t := ⟨d, F.size_atLeast_succ d⟩
  have hpos : 0 < Nat.find hex := by
    by_contra! hz
    have hh := Nat.find_spec hex
    rw [Nat.le_zero.mp hz, F.size_zero] at hh
    omega
  obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  refine ⟨t, le_of_not_gt (Nat.find_min hex ?_), ?_⟩
  · omega
  · rw [← Nat.succ_eq_add_one, ← ht]
    exact Nat.find_spec hex

private theorem block_length_power_sum (hr : 0 < r) (s : ℕ) :
    ∑ t ∈ range (s + 1), (F.size t : ℝ) ^ (1 / r) ≤
      (F.size s : ℝ) ^ (1 / r) / (1 - (1 / 2 : ℝ) ^ (1 / r)) := by
  let β := (1 / 2 : ℝ) ^ (1 / r)
  have hβ0 : 0 ≤ β := by positivity
  have hβ1 : β < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  have hden : 0 < 1 - β := sub_pos.mpr hβ1
  change _ ≤ _ / (1 - β)
  induction s with
  | zero =>
      change ∑ t ∈ range 1, (F.size t : ℝ) ^ (1 / r) ≤ _
      rw [sum_range_one]
      apply (le_div_iff₀ hden).mpr
      nlinarith [show 0 ≤ (F.size 0 : ℝ) ^ (1 / r) by positivity]
  | succ s ih =>
      have hsize : (F.size s : ℝ) ≤ (1 / 2) * F.size (s + 1) := by
        have h := F.size_double s
        have hR : 2 * (F.size s : ℝ) ≤ F.size (s + 1) := by exact_mod_cast h
        linarith
      have hpow := Real.rpow_le_rpow (by positivity) hsize (show 0 ≤ 1 / r by positivity)
      rw [Real.mul_rpow (by norm_num) (by positivity)] at hpow
      rw [sum_range_succ]
      apply (le_div_iff₀ hden).mpr
      have hih := (le_div_iff₀ hden).mp ih
      change (F.size s : ℝ) ^ (1 / r) ≤ β * (F.size (s + 1) : ℝ) ^ (1 / r) at hpow
      nlinarith

private theorem sum_rpow_cap (hr : 0 < r) (s : Finset ℕ) (c : ℕ → ℝ)
    {A : ℝ} (hA : 0 ≤ A) (hc : ∀ i ∈ s, 0 ≤ c i ∧ c i ≤ A) :
    (∑ i ∈ s, c i ^ r) ^ (1 / r) ≤ (s.card : ℝ) ^ (1 / r) * A := by
  have hn := sum_nonneg (fun i hi => Real.rpow_nonneg (hc i hi).1 r)
  have h := sum_le_sum (s := s) (fun i hi => Real.rpow_le_rpow (hc i hi).1 (hc i hi).2 hr.le)
  rw [sum_const, nsmul_eq_mul] at h
  apply (Real.rpow_le_rpow hn h (by positivity)).trans_eq
  rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hA _), ← Real.rpow_mul hA,
    mul_one_div_cancel hr.ne', Real.rpow_one]

private theorem block_residual_weight (hrq : r.HolderConjugate q) (n : ℝ) (hn : 0 < n) :
    n * (1 / n) ^ (1 / q) = n ^ (1 / r) := by
  rw [Real.div_rpow (by norm_num) hn.le, Real.one_rpow, one_div, ← Real.rpow_neg hn.le]
  nth_rw 1 [← Real.rpow_one n]
  rw [← Real.rpow_add hn]
  congr 1
  have h := hrq.inv_add_inv_eq_one
  simp only [one_div]
  linarith

private theorem norm_block_sum_le (hrq : r.HolderConjugate q) {M M' : ℝ}
    (hM : 0 ≤ M) (hM' : 0 ≤ M')
    (hpriv : ∀ t, ‖F.privateScale t‖ ≤ M)
    (hres : ∀ t, ‖F.residualScale t‖ ≤ M' * (1 / (F.size t : ℝ)) ^ (1 / q))
    (t : ℕ) (s : Finset ℕ) (hs : ∀ i ∈ s, F.block i = t)
    (a : ℕ → 𝕜) {α : ℝ} (hα : 0 ≤ α) (ha : ∀ i ∈ s, ‖a i‖ ≤ α) :
    ‖∑ i ∈ s, a i • b i‖ ≤ (M + M') * α * (F.size t : ℝ) ^ (1 / r) := by
  have hNt : 0 < (F.size t : ℝ) := by exact_mod_cast F.size_pos t
  have hcard : (s.card : ℝ) ≤ F.size t := by exact_mod_cast F.card_le_size t s hs
  have hdecomp :
      (∑ i ∈ s, a i • b i) =
        (∑ i ∈ s, (a i * F.privateScale t) • F.privateVec i) +
        (∑ i ∈ s, (a i * F.residualScale t) • F.residual t) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun i hi => by rw [F.atom, hs i hi, smul_add, smul_smul, smul_smul])
  have hp : ‖∑ i ∈ s, (a i * F.privateScale t) • F.privateVec i‖ ≤
      (F.size t : ℝ) ^ (1 / r) * (α * M) := by
    apply (F.synth_private s _).trans
    apply (sum_rpow_cap hrq.left_pos s _ (mul_nonneg hα hM) ?_).trans
    · exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (by positivity) hcard (one_div_nonneg.mpr hrq.left_pos.le)) (mul_nonneg hα hM)
    · intro i hi
      rw [norm_mul]
      exact ⟨by positivity, mul_le_mul (ha i hi) (hpriv t) (norm_nonneg _) hα⟩
  have hresW : 0 ≤ (1 / (F.size t : ℝ)) ^ (1 / q) := by positivity
  have hresT : ‖∑ i ∈ s, (a i * F.residualScale t) • F.residual t‖ ≤
      (F.size t : ℝ) ^ (1 / r) * (α * M') := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _ ∈ s, (α * M') * (1 / (F.size t : ℝ)) ^ (1 / q) := by
        apply sum_le_sum
        intro i hi
        rw [norm_smul, norm_mul]
        calc
          _ ≤ ‖a i‖ * ‖F.residualScale t‖ * 1 :=
            mul_le_mul_of_nonneg_left (F.norm_residual t) (by positivity)
          _ ≤ _ := by
            rw [mul_one, mul_assoc]
            exact mul_le_mul (ha i hi) (hres t) (norm_nonneg _) hα
      _ ≤ (F.size t : ℝ) * ((α * M') * (1 / (F.size t : ℝ)) ^ (1 / q)) := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = _ := by
        rw [mul_comm (α * M'), ← mul_assoc, block_residual_weight hrq _ hNt]
  rw [hdecomp]
  exact (norm_add_le _ _).trans ((add_le_add hp hresT).trans_eq (by ring))


private theorem norm_late_sum_le (hrq : r.HolderConjugate q) {M M' : ℝ}
    (hM : 0 ≤ M) (hM' : 0 ≤ M')
    (hpriv : ∀ t, ‖F.privateScale t‖ ≤ M)
    (hres : ∀ t, ‖F.residualScale t‖ ≤ M' * (1 / (F.size t : ℝ)) ^ (1 / q))
    (s : Finset ℕ) {d : ℕ} (hd : 0 < d) (hcard : s.card ≤ d)
    (hsize : ∀ i ∈ s, d ≤ F.size (F.block i)) (a : ℕ → 𝕜) {R : ℝ}
    (hR : 0 ≤ R) (ha : (∑ i ∈ s, ‖a i‖ ^ r) ^ (1 / r) ≤ R) :
    ‖∑ i ∈ s, a i • b i‖ ≤ (M + M') * R := by
  let w (i : ℕ) := (1 / (F.size (F.block i) : ℝ)) ^ (1 / q)
  have hw0 (i : ℕ) : 0 ≤ w i := by dsimp [w]; positivity
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hw (i : ℕ) (hi : i ∈ s) : w i ^ q ≤ 1 / (d : ℝ) := by
    dsimp [w]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hrq.right_pos.ne', Real.rpow_one]
    exact one_div_le_one_div_of_le hdR (by exact_mod_cast hsize i hi)
  have hwSum : ∑ i ∈ s, w i ^ q ≤ 1 := by
    calc
      _ ≤ ∑ _ ∈ s, 1 / (d : ℝ) := sum_le_sum hw
      _ = (s.card : ℝ) / d := by rw [sum_const, nsmul_eq_mul, mul_one_div]
      _ ≤ 1 := (div_le_one hdR).mpr (by exact_mod_cast hcard)
  have hwNorm : (∑ i ∈ s, w i ^ q) ^ (1 / q) ≤ 1 := by
    calc
      _ ≤ (1 : ℝ) ^ (1 / q) := Real.rpow_le_rpow
        (sum_nonneg (fun i _ => Real.rpow_nonneg (hw0 i) _)) hwSum
        (one_div_nonneg.mpr hrq.right_pos.le)
      _ = 1 := Real.one_rpow _
  have hdecomp :
      (∑ i ∈ s, a i • b i) =
        (∑ i ∈ s, (a i * F.privateScale (F.block i)) • F.privateVec i) +
        (∑ i ∈ s, (a i * F.residualScale (F.block i)) • F.residual (F.block i)) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun i _ => by rw [F.atom, smul_add, smul_smul, smul_smul])
  have hprivate : ‖∑ i ∈ s, (a i * F.privateScale (F.block i)) • F.privateVec i‖ ≤ M * R := by
    apply (F.synth_private s _).trans
    have hp : ∑ i ∈ s, ‖a i * F.privateScale (F.block i)‖ ^ r ≤
        M ^ r * ∑ i ∈ s, ‖a i‖ ^ r := by
      rw [mul_sum]
      apply sum_le_sum
      intro i _
      rw [norm_mul, mul_comm ‖a i‖, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _) (hpriv _) hrq.left_pos.le)
        (Real.rpow_nonneg (norm_nonneg _) _)
    refine (Real.rpow_le_rpow (sum_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _))
      hp (one_div_nonneg.mpr hrq.left_pos.le)).trans ?_
    rw [Real.mul_rpow (Real.rpow_nonneg hM _) (sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _),
      ← Real.rpow_mul hM, mul_one_div_cancel hrq.left_pos.ne', Real.rpow_one]
    exact mul_le_mul_of_nonneg_left ha hM
  have hcommon : ‖∑ i ∈ s, (a i * F.residualScale (F.block i)) • F.residual (F.block i)‖ ≤ M' * R := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ i ∈ s, M' * (‖a i‖ * w i) := by
        apply sum_le_sum
        intro i _
        rw [norm_smul, norm_mul]
        calc
          _ ≤ ‖a i‖ * ‖F.residualScale (F.block i)‖ * 1 :=
            mul_le_mul_of_nonneg_left (F.norm_residual _) (by positivity)
          _ ≤ ‖a i‖ * (M' * w i) := by
            rw [mul_one]
            exact mul_le_mul_of_nonneg_left (hres _) (norm_nonneg _)
          _ = _ := by ring
      _ ≤ M' * R := by
        rw [← mul_sum]
        apply mul_le_mul_of_nonneg_left _ hM'
        apply (Real.inner_le_Lp_mul_Lq_of_nonneg s hrq (fun i _ => norm_nonneg (a i))
          (fun i _ => hw0 i)).trans
        rw [← mul_one R]
        exact mul_le_mul ha hwNorm (Real.rpow_nonneg
          (sum_nonneg (fun i _ => Real.rpow_nonneg (hw0 i) _)) _) hR
  rw [hdecomp]
  exact (norm_add_le _ _).trans ((add_le_add hprivate hcommon).trans_eq (by ring))

private theorem norm_early_omissions_le (hrq : r.HolderConjugate q) {M M' : ℝ}
    (hM : 0 ≤ M) (hM' : 0 ≤ M')
    (hpriv : ∀ t, ‖F.privateScale t‖ ≤ M)
    (hres : ∀ t, ‖F.residualScale t‖ ≤ M' * (1 / (F.size t : ℝ)) ^ (1 / q))
    (s : ℕ) (U : Finset ℕ) (hU : ∀ i ∈ U, F.block i ≤ s)
    (a : ℕ → 𝕜) {α R : ℝ} (hα : 0 ≤ α)
    (ha : ∀ i ∈ U, ‖a i‖ ≤ α) (hcap : α * (F.size s : ℝ) ^ (1 / r) ≤ R) :
    ‖∑ i ∈ U, a i • b i‖ ≤ (M + M') * R / (1 - (1 / 2 : ℝ) ^ (1 / r)) := by
  have hr := hrq.left_pos
  have hβ1 : (1 / 2 : ℝ) ^ (1 / r) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  have hden := sub_pos.mpr hβ1
  rw [← sum_fiberwise_of_maps_to (t := range (s + 1)) (g := F.block)
    (fun i hi => mem_range.mpr (Nat.lt_succ_of_le (hU i hi))) (fun i => a i • b i)]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ t ∈ range (s + 1), (M + M') * α * (F.size t : ℝ) ^ (1 / r) := by
      apply sum_le_sum
      intro t _
      exact F.norm_block_sum_le hrq hM hM' hpriv hres t _
        (fun i hi => (mem_filter.mp hi).2) a hα (fun i hi => ha i (mem_filter.mp hi).1)
    _ ≤ ((M + M') * α) * ((F.size s : ℝ) ^ (1 / r) / (1 - (1 / 2 : ℝ) ^ (1 / r))) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (F.block_length_power_sum hr s) (by positivity)
    _ ≤ _ := by
      rw [← mul_div_assoc, mul_assoc]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcap (add_nonneg hM hM')) hden.le


/-- A single threshold block separates omissions in early blocks from selections in
late blocks. The proof allows ties, zero thresholds and the empty greedy set. -/
theorem isQuasiGreedy (hrq : r.HolderConjugate q) {K L M M' : ℝ}
    (hL : 0 ≤ L) (hM : 0 ≤ M) (hM' : 0 ≤ M')
    (hprefix : ∀ n, ‖b.proj n‖ ≤ K)
    (hpriv : ∀ t, ‖F.privateScale t‖ ≤ M)
    (hres : ∀ t, ‖F.residualScale t‖ ≤ M' * (1 / (F.size t : ℝ)) ^ (1 / q))
    (hcoeff : ∀ x : X, ∀ s : Finset ℕ, (∑ i ∈ s, ‖b.coord i x‖ ^ r) ^ (1 / r) ≤ L * ‖x‖) :
    IsQuasiGreedy b := by
  classical
  let C := K + (M + M') * L / (1 - (1 / 2 : ℝ) ^ (1 / r)) + (M + M') * L
  refine ⟨max 1 C, le_max_left _ _, fun x A hG => ?_⟩
  by_cases hA : A.Nonempty
  · obtain ⟨t, ht, ht'⟩ := F.exists_threshold_block hA.card_pos
    obtain ⟨k, hk, hkmin⟩ := exists_min_image A (fun i => ‖b.coord i x‖) hA
    let α := ‖b.coord k x‖
    let R := L * ‖x‖
    let E := range (F.ending t)
    let a (i : ℕ) := b.coord i x
    have hα : 0 ≤ α := norm_nonneg _
    have hR : 0 ≤ R := mul_nonneg hL (norm_nonneg _)
    have hr := hrq.left_pos
    have hαR : α * (F.size t : ℝ) ^ (1 / r) ≤ R := by
      have hcard : (F.size t : ℝ) ≤ A.card := by exact_mod_cast ht
      have hsize := Real.rpow_le_rpow (by positivity) hcard (one_div_nonneg.mpr hr.le)
      have hsum : (A.card : ℝ) * α ^ r ≤ ∑ i ∈ A, ‖a i‖ ^ r := by
        rw [← nsmul_eq_mul, ← sum_const]
        exact sum_le_sum (fun i hi => Real.rpow_le_rpow hα (hkmin i hi) hr.le)
      calc
        _ ≤ α * (A.card : ℝ) ^ (1 / r) := mul_le_mul_of_nonneg_left hsize hα
        _ = ((A.card : ℝ) * α ^ r) ^ (1 / r) := by
          rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hα _),
            ← Real.rpow_mul hα, mul_one_div_cancel hr.ne', Real.rpow_one, mul_comm]
        _ ≤ (∑ i ∈ A, ‖a i‖ ^ r) ^ (1 / r) :=
          Real.rpow_le_rpow (by positivity) hsum (one_div_nonneg.mpr hr.le)
        _ ≤ R := hcoeff x A
    have hearly : ‖∑ i ∈ E \ A, a i • b i‖ ≤ (M + M') * R / (1 - (1 / 2 : ℝ) ^ (1 / r)) :=
      F.norm_early_omissions_le hrq hM hM' hpriv hres t _
        (fun i hi => (F.early_iff t i).mp (mem_range.mp (mem_sdiff.mp hi).1))
        a hα (fun i hi => hG k hk i (mem_sdiff.mp hi).2) hαR
    have hlate : ‖∑ i ∈ A \ E, a i • b i‖ ≤ (M + M') * R :=
      F.norm_late_sum_le hrq hM hM' hpriv hres _ hA.card_pos
        (card_le_card sdiff_subset) (fun i hi => by
          have hh := (mem_sdiff.mp hi).2
          have hti : t + 1 ≤ F.block i := by
            by_contra! h
            apply hh
            exact mem_range.mpr ((F.early_iff t i).mpr (by omega))
          exact ht'.le.trans (F.size_mono hti)) a hR (hcoeff x _)
    have hform : (∑ i ∈ A, a i • b i) =
        (∑ i ∈ E, a i • b i) - (∑ i ∈ E \ A, a i • b i) + (∑ i ∈ A \ E, a i • b i) := by
      have h₁ := sum_inter_add_sum_sdiff A E (fun i => a i • b i)
      have h₂ := sum_inter_add_sum_sdiff E A (fun i => a i • b i)
      rw [inter_comm E A] at h₂
      rw [← h₁, ← h₂]
      abel
    have hpre : ‖∑ i ∈ E, a i • b i‖ ≤ K * ‖x‖ := by
      rw [show (∑ i ∈ E, a i • b i) = b.proj (F.ending t) x by
        rw [SchauderBasis.proj_apply]]
      exact ((b.proj (F.ending t)).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right (hprefix _) (norm_nonneg _))
    rw [GeneralSchauderBasis.proj_apply, show (∑ i ∈ A, b.coord i x • b i) =
      ∑ i ∈ A, a i • b i by rfl, hform]
    calc
      _ ≤ ‖∑ i ∈ E, a i • b i‖ + ‖∑ i ∈ E \ A, a i • b i‖ + ‖∑ i ∈ A \ E, a i • b i‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ K * ‖x‖ + (M + M') * R / (1 - (1 / 2 : ℝ) ^ (1 / r)) + (M + M') * R :=
        add_le_add (add_le_add hpre hearly) hlate
      _ = C * ‖x‖ := by
        dsimp [C, R]
        ring
      _ ≤ max 1 C * ‖x‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  · have h : A = ∅ := not_nonempty_iff_eq_empty.mp hA
    rw [h, GeneralSchauderBasis.proj_apply, sum_empty, norm_zero]
    exact mul_nonneg (zero_le_one.trans (le_max_left _ _)) (norm_nonneg _)

end GreedyBlockData

end ShowcaseProofs
