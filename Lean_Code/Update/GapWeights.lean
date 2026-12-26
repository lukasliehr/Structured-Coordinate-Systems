module

public import Lean_Code.Update.GapBlocks

@[expose] public section

/-!
# Summing against pointwise weights

If at most 2^k large weights remain, split them at the next threshold.
The growth R of the coefficient bound and the decay U⁻¹ of these thresholds
give a convergent geometric series as long as R < U and U^r ≤ 2.
-/
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter
open scoped ENNReal Topology
namespace SCSUpdate.Gap

theorem exponent_window {R : ℝ} (hR : 1 < R) (hR2 : R < 2) :
    ∃ U t : ℝ, R < U ∧ 1 < t ∧ ∀ r ≤ t, U ^ r ≤ 2 := by
  obtain ⟨U, hRU, hU2⟩ := exists_between hR2
  have hU := hR.trans hRU
  have hc : ContinuousAt (fun r : ℝ => U ^ r) 1 :=
    Real.continuousAt_const_rpow (zero_lt_one.trans hU).ne'
  have he : ∀ᶠ r in 𝓝[>] (1 : ℝ), U ^ r < 2 :=
    hc.continuousWithinAt.eventually (gt_mem_nhds (by simpa using hU2))
  obtain ⟨t, hlt, ht⟩ := (he.and self_mem_nhdsWithin).exists
  exact ⟨U, t, hRU, ht, fun r hr => (Real.rpow_le_rpow_of_exponent_le hU.le hr).trans hlt.le⟩

variable {w : ℕ → ℝ} {r U A : ℝ}

theorem count_large (hr : 0 < r) (hU : 0 < U) (hu : U ^ r ≤ 2) (hA : 0 < A)
    (hw : ∀ s : Finset ℕ, ∑ i ∈ s, w i ^ r ≤ A ^ r) (s : Finset ℕ) (n : ℕ) :
    (s.filter (fun i => A / U ^ n < w i)).card ≤ 2 ^ n := by
  let G := s.filter (fun i => A / U ^ n < w i)
  have he : (U ^ n) ^ r = (U ^ r) ^ n := by
    rw [← Real.rpow_natCast_mul hU.le, mul_comm, Real.rpow_mul_natCast hU.le]
  have hmul : (G.card : ℝ) * (A / U ^ n) ^ r ≤ A ^ r := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine (Finset.sum_le_sum ?_).trans (hw G)
    intro i hi
    exact Real.rpow_le_rpow (by positivity) (Finset.mem_filter.mp hi).2.le hr.le
  rw [Real.div_rpow hA.le (by positivity), he, ← mul_div_assoc,
    div_le_iff₀ (by positivity), mul_comm (A ^ r)] at hmul
  have hb : (G.card : ℝ) ≤ (2 : ℝ) ^ n :=
    (le_of_mul_le_mul_right hmul (Real.rpow_pos_of_pos hA _)).trans
      (pow_le_pow_left₀ (Real.rpow_nonneg hU.le r) hu _)
  exact_mod_cast hb

theorem weighted_finite {z : ℕ → ℝ} {R D : ℝ}
    (hr : 0 < r) (hU : 0 < U) (hu : U ^ r ≤ 2) (hA : 0 < A)
    (hw : ∀ s : Finset ℕ, ∑ i ∈ s, w i ^ r ≤ A ^ r)
    (hz : ∀ i, 0 ≤ z i)
    (hd : ∀ (n : ℕ) (s : Finset ℕ), s.card ≤ 2 ^ n → ∑ i ∈ s, z i ≤ D * R ^ n)
    (n : ℕ) (s : Finset ℕ) (hs : s.card ≤ 2 ^ n) :
    ∑ i ∈ s, z i * w i ≤ (D * A) * (1 + R * ∑ j ∈ Finset.range n, (R / U) ^ j) := by
  induction n generalizing s with
  | zero =>
    have hwi (i : ℕ) : w i ≤ A := by
      by_contra! h
      have hh := hw {i}
      rw [Finset.sum_singleton] at hh
      exact (Real.rpow_lt_rpow hA.le h hr).not_ge hh
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero, mul_one]
    calc
      _ ≤ ∑ i ∈ s, z i * A := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hwi i) (hz i)
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (by simpa using hd 0 s hs) hA.le
  | succ n ih =>
    let P := fun i => A / U ^ n < w i
    have hg := ih (s.filter P) (count_large hr hU hu hA hw s n)
    let T := s.filter fun i => ¬ P i
    have htail : ∑ i ∈ T, z i * w i ≤ D * R ^ (n + 1) * (A / U ^ n) := by
      calc
        _ ≤ ∑ i ∈ T, z i * (A / U ^ n) := Finset.sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_left (not_lt.mp (Finset.mem_filter.mp hi).2) (hz i)
        _ ≤ _ := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (hd _ _ ((Finset.card_filter_le _ _).trans hs))
            (by positivity)
    rw [← Finset.sum_filter_add_sum_filter_not s P]
    refine (add_le_add hg htail).trans_eq ?_
    rw [Finset.sum_range_succ, pow_succ, div_pow]
    ring

variable {𝕜 : Type} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
variable {b : B 𝕜 p} {C R : ℝ}

theorem DyadicBound.weighted (hd : DyadicBound b C R) (hC : 0 < C) (hR : 1 < R)
    (hRU : R < U) (hr : 1 < r) (hu : U ^ r ≤ 2) (hw₀ : ∀ i, 0 ≤ w i)
    (hw : Summable (fun i => w i ^ r)) :
    ∃ D : ℝ, 0 < D ∧ ∀ (x : L 𝕜 p) (s : Finset ℕ), ∑ i ∈ s, ‖b.coord i x‖ * w i ≤ D * ‖x‖ := by
  let A := max 1 (∑' i, w i ^ r)
  have hA1 : 1 ≤ A := le_max_left _ _
  have hA := zero_lt_one.trans_le hA1
  have hsum (s : Finset ℕ) : ∑ i ∈ s, w i ^ r ≤ A ^ r :=
    (hw.sum_le_tsum s (fun i _ => Real.rpow_nonneg (hw₀ i) _)).trans
      ((le_max_right _ _).trans (Real.self_le_rpow_of_one_le hA1 hr.le))
  have hR₀ := zero_lt_one.trans hR
  have hU := hR₀.trans hRU
  have hratio : R / U < 1 := (div_lt_one hU).mpr hRU
  have hgeom := hasSum_geometric_of_lt_one (div_pos hR₀ hU).le hratio
  refine ⟨C * A * (1 + R * (1 - R / U)⁻¹), by have := sub_pos.mpr hratio; positivity, ?_⟩
  intro x s
  let n := s.card
  have hs : s.card ≤ 2 ^ n := (Nat.lt_two_pow_self (n := n)).le
  have hdx (m : ℕ) (G : Finset ℕ) (hG : G.card ≤ 2 ^ m) :
      ∑ i ∈ G, ‖b.coord i x‖ ≤ C * ‖x‖ * R ^ m := (hd _ _ hG x).trans_eq (by ring)
  refine (weighted_finite (zero_lt_one.trans hr) hU hu hA hsum (fun i => norm_nonneg _)
      hdx n s hs).trans ?_
  have htail : ∑ j ∈ Finset.range n, (R / U) ^ j ≤ (1 - R / U)⁻¹ :=
    (hgeom.summable.sum_le_tsum _ (fun j _ => by positivity)).trans_eq hgeom.tsum_eq
  calc
    _ ≤ C * ‖x‖ * A * (1 + R * (1 - R / U)⁻¹) := by gcongr
    _ = _ := by ring

end SCSUpdate.Gap
