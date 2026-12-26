module

public import Lean_Code.Update.RateCut

@[expose] public section

/-!
# The summable-power criterion

On a window of width `2^j` at least one cut has excess to the power `t`
at most `S / 2^j`. Two applications of this observation allow us to double
the maximal controlled interval length, at a summable cost.
-/

noncomputable section
open StructuredBases
namespace SCSUpdate.Rate
variable {𝕜 : Type} [RCLike 𝕜] {b : B 𝕜 2}

private lemma window (f : ℕ → ℝ) (hf : Summable f) (hn : ∀ i, 0 ≤ f i) (j l : ℕ) :
    ∃ i ∈ Finset.Ico l (l + 2 ^ j), f i ≤ (∑' i, f i) * (1/2 : ℝ) ^ j := by
  let s := Finset.Ico l (l + 2 ^ j)
  have hs : s.Nonempty := ⟨l, Finset.mem_Ico.mpr ⟨le_rfl, Nat.lt_add_of_pos_right (by positivity)⟩⟩
  apply Finset.exists_le_of_sum_le hs
  refine (hf.sum_le_tsum s (fun i _ => hn i)).trans ?_
  unfold s
  rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico, Nat.add_sub_cancel_left, Nat.cast_pow,
    Nat.cast_ofNat, one_div, inv_pow, mul_comm ((2 : ℝ) ^ j), mul_assoc,
    inv_mul_cancel₀ (by positivity), mul_one]

private lemma geometric (S q : ℝ) (hS : 0 ≤ S) (hq : 0 < q) :
    Summable fun j : ℕ => (S * (1/2 : ℝ) ^ j) ^ q := by
  have ha : (0 : ℝ) ≤ 1/2 := by norm_num
  have hg := summable_geometric_of_lt_one (Real.rpow_nonneg ha q)
    (Real.rpow_lt_one ha (by norm_num) hq)
  refine (hg.mul_left (S ^ q)).congr fun j => ?_
  rw [Real.mul_rpow hS (pow_nonneg ha j), ← Real.rpow_natCast_mul ha,
    mul_comm (j : ℝ), Real.rpow_mul_natCast ha]

/-- Every window of this width contains an admissible cut. -/
private def Windows (b : B 𝕜 2) (m : ℕ) (u : ℝ) : Prop :=
  ∀ l, ∃ i ∈ Finset.Ico l (l + m), error (b.proj (i + 1)) ≤ u

private lemma good_windows {t : ℝ} (ht : 0 < t)
    (hs : Summable fun i : ℕ => (‖b.proj (i+1)‖ - 1) ^ t) :
    ∃ w : ℕ → ℝ, Summable w ∧ (∀ j, 0 ≤ w j) ∧ ∀ j, Windows b (2 ^ j) (w j) := by
  let f (i : ℕ) := (‖b.proj (i+1)‖ - 1) ^ t
  let S := ∑' i, f i
  have hf (i : ℕ) : 0 ≤ f i :=
    Real.rpow_nonneg (sub_nonneg.mpr (one_le_norm_proj b (Nat.succ_pos i))) _
  have hS : 0 ≤ S := tsum_nonneg hf
  have hK : 0 ≤ K b + 1 := add_nonneg (K_nonneg b) zero_le_one
  refine ⟨fun j => Real.sqrt (K b + 1) * (S * (1/2 : ℝ) ^ j) ^ (t⁻¹/2),
    (geometric S (t⁻¹/2) hS (by positivity)).mul_left _, fun j => by positivity, ?_⟩
  intro j l
  obtain ⟨i, hi, hle⟩ := window f hs hf j l
  refine ⟨i, hi, ?_⟩
  have he := Real.rpow_le_rpow (hf i) hle (inv_nonneg.mpr ht.le)
  unfold f at he
  rw [Real.rpow_rpow_inv (sub_nonneg.mpr (one_le_norm_proj b (Nat.succ_pos i))) ht.ne'] at he
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt hK, ← Real.rpow_mul_natCast (by positivity)]
  norm_num
  exact (error_sq_le b (Nat.succ_pos i)).trans (mul_le_mul_of_nonneg_left he hK)

private def UpTo (b : B 𝕜 2) (n : ℕ) (c : ℝ) : Prop :=
  ∀ l r, l ≤ r → r ≤ l + n → Bound b c l r

/-- If all intervals up to length `n` are controlled, allow length `n + m`
by splitting at a good cut among the last `m` cuts of the first `n`. -/
private lemma extend {n m : ℕ} {u c : ℝ} (h : UpTo b n c)
    (hm : 2 * m ≤ n + 1) (hu : 0 ≤ u) (hw : Windows b m u) :
    UpTo b (n + m) (c + factor b * u) := by
  intro l r hl hr
  by_cases hs : r ≤ l + n
  · exact (h l r hl hs).mono (le_add_of_nonneg_right (mul_nonneg (factor_nonneg b) hu))
  obtain ⟨i, hi, he⟩ := hw (l + n - m)
  obtain ⟨hi₀, hi₁⟩ := Finset.mem_Ico.mp hi
  exact (h l (i+1) (by omega) (by omega)).combine (h (i+1) r (by omega) (by omega))
    (by omega) (by omega) he

private lemma all_scales {w : ℕ → ℝ} (hn : ∀ j, 0 ≤ w j)
    (hw : ∀ j, Windows b (2 ^ j) (w j)) (j : ℕ) :
    UpTo b (2 ^ (j+1)) (factor b * (w 0 + 2 * ∑ i ∈ Finset.range j, w i)) := by
  induction j with
  | zero =>
    have h : UpTo b 1 0 := by
      intro l r hl hr
      rcases show r = l ∨ r = l + 1 by omega with rfl | rfl
      · exact bound_empty b _ _
      · exact bound_one b _
    simpa using extend h (by norm_num : 2 * 2 ^ 0 ≤ 1 + 1) (hn 0) (hw 0)
  | succ j ih =>
    have h₁ := extend ih (by rw [pow_succ]; omega : 2 * 2 ^ j ≤ 2 ^ (j+1) + 1) (hn j) (hw j)
    have h₂ := extend h₁ (by rw [pow_succ]; omega : 2 * 2 ^ j ≤ 2 ^ (j+1) + 2 ^ j + 1)
      (hn j) (hw j)
    rw [show 2 ^ (j+1+1) = 2 ^ (j+1) + 2 ^ j + 2 ^ j by ring, Finset.sum_range_succ]
    convert h₂ using 1
    ring

theorem lower_of_summable (heq : ∀ i, ‖b i‖ = ‖b 0‖) {t : ℝ} (ht : 0 < t)
    (hs : Summable fun i : ℕ => (‖b.proj (i+1)‖ - 1) ^ t) : LowerTwo b := by
  obtain ⟨w, hw, hn, hcuts⟩ := good_windows ht hs
  let c := factor b * (w 0 + 2 * ∑' i, w i)
  apply lower_of_energy heq (Real.exp_pos c).le
  intro n
  refine ⟨n, le_rfl, ?_⟩
  have hn' : n ≤ 0 + 2 ^ (n + 1) := by
    have := Nat.lt_two_pow_self (n := n+1)
    omega
  apply (all_scales hn hcuts n 0 n (Nat.zero_le _) hn').mono
  exact mul_le_mul_of_nonneg_left (add_le_add_right
    (mul_le_mul_of_nonneg_left (hw.sum_le_tsum _ (fun i _ => hn i)) (by norm_num)) _)
      (factor_nonneg b)

end SCSUpdate.Rate
