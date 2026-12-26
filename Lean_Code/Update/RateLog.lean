module

public import Lean_Code.Update.RateCut

@[expose] public section

/-!
# The logarithmic criterion

Bisect every dyadic block independently, then telescope the energies of
successive prefixes. The choice `s = 1/2` in the projection inequality
charges the square of the error at the boundaries between blocks.
-/

noncomputable section
open StructuredBases
namespace SCSUpdate.Rate
variable {𝕜 : Type} [RCLike 𝕜] {b : B 𝕜 2}

private def start (j : ℕ) := 2 ^ j - 1

private lemma start_succ (j : ℕ) : start (j+1) = start j + 2 ^ j := by
  have hp : 0 < 2 ^ j := by positivity
  unfold start
  rw [pow_succ]
  omega

private lemma start_mono : Monotone start :=
  fun _ _ h => Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide : 0 < 2) h) 1

private lemma globalize (f : ℕ → ℝ) {M : ℝ} {N : ℕ} (ht : ∀ i ≥ N, f i ≤ M) :
    ∃ B : ℝ, ∀ i, f i ≤ B := by
  refine ⟨max M (∑ i ∈ Finset.range N, |f i|), ?_⟩
  intro i
  rcases le_or_gt N i with h | h
  · exact (ht i h).trans (le_max_left _ _)
  · apply le_trans _ (le_max_right _ _)
    exact (le_abs_self _).trans (Finset.single_le_sum (fun j _ => abs_nonneg (f j))
      (Finset.mem_range.mpr h))

/-- Uniform inverse-depth bound on all cuts from the start of block `j`. -/
private lemma log_depth {M : ℝ} {N : ℕ}
    (ht : ∀ n ≥ N, (Real.log ((n : ℝ)+2))^2 * (‖b.proj (n+1)‖ - 1) ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j k : ℕ, start j ≤ k → (j : ℝ) * error (b.proj k) ≤ C := by
  obtain ⟨B, hB⟩ := globalize _ ht
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK : 0 ≤ K b + 1 := add_nonneg (K_nonneg b) zero_le_one
  refine ⟨Real.sqrt ((K b + 1) * B / (Real.log 2) ^ 2), Real.sqrt_nonneg _, ?_⟩
  intro j k hk
  apply Real.le_sqrt_of_sq_le
  apply (le_div_iff₀ (by positivity)).mpr
  cases k with
  | zero =>
    have hj : j = 0 := by
      unfold start at hk
      have := Nat.lt_two_pow_self (n := j)
      omega
    have hc := hB 0
    have hb : 0 ≤ B := le_trans
      (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (one_le_norm_proj b (Nat.succ_pos 0)))) hc
    simpa [hj] using mul_nonneg hK hb
  | succ i =>
    have hpow : (2 : ℝ) ^ j ≤ (i : ℝ) + 2 := by
      unfold start at hk
      exact_mod_cast (show 2 ^ j ≤ i + 2 by omega)
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlog
    calc
      _ = ((j : ℝ) * Real.log 2) ^ 2 * error (b.proj (i+1)) ^ 2 := by ring
      _ ≤ (Real.log ((i : ℝ) + 2)) ^ 2 * ((K b + 1) * (‖b.proj (i+1)‖ - 1)) :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) hlog 2)
          (error_sq_le b (Nat.succ_pos i)) (sq_nonneg _) (sq_nonneg _)
      _ = (K b + 1) * ((Real.log ((i : ℝ) + 2)) ^ 2 * (‖b.proj (i+1)‖ - 1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hB i) hK

private lemma boundary_summable {C : ℝ}
    (hC : ∀ j k : ℕ, start j ≤ k → (j : ℝ) * error (b.proj k) ≤ C) :
    Summable fun j : ℕ => error (b.proj (start j)) ^ 2 := by
  have hs := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left (C ^ 2)
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) ?_ hs
  intro j
  by_cases hj : j = 0
  · simp [hj, start, error, Real.sqrt_eq_zero_of_nonpos]
  have hp : (0 : ℝ) < j := by positivity
  have he := pow_le_pow_left₀ (mul_nonneg hp.le (error_nonneg _)) (hC j (start j) le_rfl) 2
  rw [mul_pow, mul_comm] at he
  rw [← mul_div_assoc, mul_one]
  exact (le_div_iff₀ (by positivity)).mpr he

private lemma bisect (d l : ℕ) {u : ℝ} (hu : ∀ k ≥ l, error (b.proj k) ≤ u) :
    Bound b (factor b * (d * u)) l (l + 2 ^ d) := by
  induction d generalizing l with
  | zero => simpa using bound_one b l
  | succ d ih =>
    have hl := ih l hu
    have hr := ih (l + 2 ^ d) (fun k hk => hu k ((Nat.le_add_right _ _).trans hk))
    have h := hl.combine hr (Nat.le_add_right _ _) (Nat.le_add_right _ _) (hu _ (Nat.le_add_right _ _))
    rw [pow_succ, Nat.cast_succ, show l + 2 ^ d * 2 = l + 2 ^ d + 2 ^ d by omega]
    convert h using 1
    ring

private lemma block_bound {C : ℝ} (hn : 0 ≤ C)
    (hC : ∀ j k : ℕ, start j ≤ k → (j : ℝ) * error (b.proj k) ≤ C) (j : ℕ) :
    Bound b (factor b * C) (start j) (start (j+1)) := by
  rw [start_succ]
  by_cases hj : j = 0
  · rw [hj, pow_zero]
    exact (bound_one b _).mono (mul_nonneg (factor_nonneg b) hn)
  have hp : (0 : ℝ) < j := by positivity
  have he (k : ℕ) (hk : start j ≤ k) : error (b.proj k) ≤ C / j :=
    (le_div_iff₀ hp).mpr (by rw [mul_comm]; exact hC j k hk)
  simpa only [mul_div_cancel₀ _ hp.ne'] using bisect j (start j) he

/-- Adjoining a block charges the current prefix norm against the next
prefix norm. Bound the error term using the projection of the final vector. -/
private lemma step (z : ℕ → 𝕜) (j R : ℕ) (hj : start j ≤ R) :
    ‖vec b z 0 (start j)‖ ^ 2 + ‖vec b z (start j) (start (j+1))‖ ^ 2 / 2 ≤
      ‖vec b z 0 (start (j+1))‖ ^ 2 +
        2 * error (b.proj (start j)) ^ 2 * (K b * ‖vec b z 0 R‖) ^ 2 := by
  have h := join (proj_left b z 0 (start j)) (proj_right b z (start j) (start (j+1)))
  rw [vec_split b z (Nat.zero_le _) (start_mono (Nat.le_succ j))] at h
  exact h.trans (add_le_add_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (norm_left_le b z (Nat.zero_le _) hj) 2) (by positivity)) _)

private lemma telescope {c : ℝ} (h : ∀ j, Bound b c (start j) (start (j+1)))
    (z : ℕ → 𝕜) (R j : ℕ) (hj : start j ≤ R) :
    energy b z 0 (start j) ≤ 2 * Real.exp c * (‖vec b z 0 (start j)‖ ^ 2 +
      2 * (∑ i ∈ Finset.range j, error (b.proj (start i)) ^ 2) * (K b * ‖vec b z 0 R‖) ^ 2) := by
  induction j with
  | zero => simp [start, vec, energy]
  | succ j ih =>
    have hj' := (start_mono (Nat.le_succ j)).trans hj
    have hs := mul_le_mul_of_nonneg_left (step (b := b) z j R hj') (Real.exp_pos c).le
    rw [← energy_split b z (Nat.zero_le _) (start_mono (Nat.le_succ j)), Finset.sum_range_succ]
    linarith only [hs, h j z, ih hj']

theorem lower_of_log (heq : ∀ i, ‖b i‖ = ‖b 0‖) {M : ℝ} {N : ℕ}
    (ht : ∀ n ≥ N, (Real.log ((n : ℝ)+2))^2 * (‖b.proj (n+1)‖ - 1) ≤ M) :
    LowerTwo b := by
  obtain ⟨C, hn, hC⟩ := log_depth ht
  have hs := boundary_summable hC
  let S := ∑' i, error (b.proj (start i)) ^ 2
  have hS : 0 ≤ S := tsum_nonneg fun _ => sq_nonneg _
  let c := factor b * C
  apply lower_of_energy heq (C := 2 * Real.exp c * (1 + 2 * S * K b ^ 2)) (by positivity)
  intro n
  refine ⟨start n, ?_, ?_⟩
  · unfold start
    have := Nat.lt_two_pow_self (n := n)
    omega
  intro z
  refine (telescope (block_bound hn hC) z (start n) n le_rfl).trans ?_
  have hsum : ∑ i ∈ Finset.range n, error (b.proj (start i)) ^ 2 ≤ S :=
    hs.sum_le_tsum _ (fun _ _ => sq_nonneg _)
  rw [mul_assoc (2 * Real.exp c), add_mul (1 : ℝ), one_mul, mul_pow, mul_assoc (2 * S)]
  gcongr

end SCSUpdate.Rate
