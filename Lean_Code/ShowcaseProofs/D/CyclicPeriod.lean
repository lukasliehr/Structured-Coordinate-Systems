module

public import Lean_Code.ShowcaseProofs.D.CyclicCut
public import Lean_Code.ShowcaseProofs.D.CyclicCutConvolution

@[expose] public section

/-! The bounded period sum describing a nonwrapping cyclic interval cutoff. -/

noncomputable section

open Finset

namespace ShowcaseProofs.D

/-- Nonwrapping interval using representatives 1 through N in the manuscript. -/
def cycleWindow (N : ℕ) [NeZero N] (a b : ℤ) : Finset (ZMod N) := by
  classical
  exact univ.filter fun x => a < (x.val : ℤ) + 1 ∧ (x.val : ℤ) + 1 ≤ b

theorem mem_cycleWindow_intCast {N : ℕ} [NeZero N] {a b u : ℤ}
    (ha : 0 ≤ a) (hb : b ≤ (N : ℤ)) :
    (↑(u - 1) : ZMod N) ∈ cycleWindow N a b ↔
      ∃ t : ℤ, a + t * (N : ℤ) < u ∧ u ≤ b + t * (N : ℤ) := by
  have hN : 0 < (N : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hdecomp := Int.emod_add_mul_ediv (u - 1) (N : ℤ)
  rw [cycleWindow, mem_filter]
  simp only [mem_univ, true_and, ZMod.val_intCast]
  constructor
  · intro hu
    refine ⟨(u - 1) / (N : ℤ), ?_, ?_⟩ <;>
      rw [mul_comm ((u - 1) / (N : ℤ))] <;> omega
  · rintro ⟨t, ht₁, ht₂⟩
    have hleft : 0 ≤ u - 1 - t * (N : ℤ) := by omega
    have hright : u - 1 - t * (N : ℤ) < (N : ℤ) := by omega
    have he : (u - 1) % (N : ℤ) = u - 1 - t * (N : ℤ) := by
      conv_lhs =>
        rw [show u - 1 = (u - 1 - t * (N : ℤ)) + t * (N : ℤ) by ring,
          Int.add_mul_emod_self_right, Int.emod_eq_of_lt hleft hright]
    constructor <;> omega

private theorem unique_window_period {N a b u t t' : ℤ}
    (hN : 0 < N) (ha : 0 ≤ a) (hb : b ≤ N)
    (ht : a + t * N < u ∧ u ≤ b + t * N)
    (ht' : a + t' * N < u ∧ u ≤ b + t' * N) : t = t' := by
  by_contra he
  rcases lt_or_gt_of_ne he with h | h
  · have hmul := mul_le_mul_of_nonneg_right (show t + 1 ≤ t' by omega) hN.le
    rw [add_mul, one_mul] at hmul
    omega
  · have hmul := mul_le_mul_of_nonneg_right (show t' + 1 ≤ t by omega) hN.le
    rw [add_mul, one_mul] at hmul
    omega

/-- In the coefficient of a total shift n, only periods -n through 0 can meet
an intermediate point from x−n through x. -/
theorem cycleWindow_indicator_periods {N : ℕ} [NeZero N] {a b x : ℤ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ (N : ℤ))
    (hx₁ : 1 ≤ x) (hxN : x ≤ (N : ℤ)) (n j : ℕ) (hjn : j ≤ n) :
    (if (↑(x - (j : ℤ) - 1) : ZMod N) ∈ cycleWindow N a b then (1 : ℝ) else 0) =
    ∑ t ∈ Icc (-(n : ℤ)) 0,
      ((if x - (j : ℤ) ≤ b + t * (N : ℤ) then (1 : ℝ) else 0) -
        (if x - (j : ℤ) ≤ a + t * (N : ℤ) then (1 : ℝ) else 0)) := by
  let u := x - (j : ℤ)
  have hN : 0 < (N : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have ht_bound (t : ℤ) (ht : a + t * (N : ℤ) < u ∧ u ≤ b + t * (N : ℤ)) :
      t ∈ Icc (-(n : ℤ)) 0 := by
    refine mem_Icc.mpr ⟨?_, ?_⟩
    · by_contra! h
      have hm := mul_le_mul_of_nonneg_right (show t + 1 ≤ -(n : ℤ) by omega) hN.le
      rw [add_mul, one_mul] at hm
      have hnN : (n : ℤ) ≤ (n : ℤ) * (N : ℤ) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (show 1 ≤ (N : ℤ) by omega)
          (show 0 ≤ (n : ℤ) by positivity)
      rw [neg_mul] at hm
      dsimp [u] at ht
      omega
    · by_contra! h
      have hm := mul_le_mul_of_nonneg_right (show 1 ≤ t by omega) hN.le
      simp only [one_mul] at hm
      dsimp [u] at ht
      omega
  have hpoint (t : ℤ) :
      (if u ≤ b + t * (N : ℤ) then (1 : ℝ) else 0) -
        (if u ≤ a + t * (N : ℤ) then (1 : ℝ) else 0) =
      if a + t * (N : ℤ) < u ∧ u ≤ b + t * (N : ℤ) then 1 else 0 := by
    have hab' : a + t * (N : ℤ) ≤ b + t * (N : ℤ) := by omega
    by_cases h₁ : u ≤ b + t * (N : ℤ)
    · by_cases h₂ : u ≤ a + t * (N : ℤ)
      · simp [h₁, h₂, not_lt_of_ge h₂]
      · have h₃ : a + t * (N : ℤ) < u := lt_of_not_ge h₂
        simp [h₁, h₂, h₃]
    · have h₂ : ¬ u ≤ a + t * (N : ℤ) := fun h => h₁ (h.trans hab')
      simp [h₁, h₂]
  change (if (↑(u - 1) : ZMod N) ∈ cycleWindow N a b then (1 : ℝ) else 0) =
    ∑ t ∈ Icc (-(n : ℤ)) 0, ((if u ≤ b + t * (N : ℤ) then 1 else 0) -
      (if u ≤ a + t * (N : ℤ) then 1 else 0))
  simp_rw [hpoint]
  by_cases hm : (↑(u - 1) : ZMod N) ∈ cycleWindow N a b
  · obtain ⟨t, ht⟩ := (mem_cycleWindow_intCast ha hb).mp hm
    rw [ite_eq_left hm, sum_eq_single_of_mem t (ht_bound t ht), ite_eq_left ht]
    intro t' _ hne
    exact ite_eq_right (fun ht' => hne (unique_window_period hN ha hb ht' ht))
  · rw [ite_eq_right hm]
    symm
    apply sum_eq_zero
    intro t _
    exact ite_eq_right (fun ht => hm ((mem_cycleWindow_intCast ha hb).mpr ⟨t, ht⟩))

/-- Express the coefficient in the cyclic convolution as a finite sum of
differences of half-line coefficients. -/
theorem cyclic_coefficient_periods {N : ℕ} [NeZero N] {a b x : ℤ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ (N : ℤ))
    (hx₁ : 1 ≤ x) (hxN : x ≤ (N : ℤ)) (θ ρ : ℝ) (n : ℕ) :
    ρ ^ n * (∑ j ∈ range (n + 1),
      if (↑(x - 1) : ZMod N) - (j : ZMod N) ∈ cycleWindow N a b then
        diffCoeff θ j * inverseDiffCoeff θ (n - j) else 0) =
      ∑ t ∈ Icc (-(n : ℤ)) 0,
        (halflineCoefficient θ ρ x (b + t * (N : ℤ)) n -
          halflineCoefficient θ ρ x (a + t * (N : ℤ)) n) := by
  unfold halflineCoefficient
  simp_rw [← mul_sub, ← sum_sub_distrib, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  have he : (↑(x - 1) : ZMod N) - (j : ZMod N) = (↑(x - (j : ℤ) - 1) : ZMod N) := by
    push_cast
    ring
  rw [he]
  let c := diffCoeff θ j * inverseDiffCoeff θ (n - j)
  have hi (P : Prop) [Decidable P] : (if P then c else 0) = (if P then (1 : ℝ) else 0) * c := by
    split <;> simp
  change ρ ^ n * (if (↑(x - (j : ℤ) - 1) : ZMod N) ∈ cycleWindow N a b then c else 0) = _
  rw [hi, cycleWindow_indicator_periods ha hab hb hx₁ hxN n j hj', sum_mul, mul_sum]
  apply sum_congr rfl
  intro t _
  rw [hi, hi, ← sub_mul]

end ShowcaseProofs.D
