module

public import Lean_Code.ShowcaseProofs.D.CyclicPeriod

@[expose] public section

/-! Hardy domination of each wraparound block (Showcase-D, prop:D, D5). -/

noncomputable section

open Finset
open scoped ENNReal

namespace ShowcaseProofs.D

variable {N : ℕ} [NeZero N]

/-- Representative in the interval from 1 to N. -/
def cycleRep (x : ZMod N) : ℤ := (x.val : ℤ) + 1

theorem cycleRep_one_le (x : ZMod N) : 1 ≤ cycleRep x := by
  unfold cycleRep
  omega

theorem cycleRep_le (x : ZMod N) : cycleRep x ≤ (N : ℤ) := by
  have h := x.val_lt
  unfold cycleRep
  omega

theorem cycleRep_injective : Function.Injective (cycleRep (N := N)) := by
  intro x y h
  apply ZMod.val_injective N
  unfold cycleRep at h
  omega

/-- The off-diagonal contribution to one half-line boundary in copy −t,
from columns in copy −m. -/
def cyclicBoundaryEntry (θ : ℝ) (b : ℤ) (m t : ℕ) (x y : ZMod N) : ℝ :=
  let X := cycleRep x
  let Y := cycleRep y - (m : ℤ) * (N : ℤ)
  let B := b - (t : ℤ) * (N : ℤ)
  if Y ≤ B ∧ B < X then halflineCoefficient θ (cycleDamping N) X B (X - Y).toNat else 0

theorem cyclicBoundaryEntry_eq_zero {θ : ℝ} {b : ℤ} (hb₀ : 0 ≤ b) (hbN : b ≤ (N : ℤ))
    {m t : ℕ} (ht : m < t) (x y : ZMod N) :
    cyclicBoundaryEntry θ b m t x y = 0 := by
  unfold cyclicBoundaryEntry
  apply ite_eq_right
  intro h
  have hN : 0 < (N : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hh := boundary_wrap_indices hN (cycleRep_le x) (cycleRep_one_le y) hb₀ hbN
    (show cycleRep y + (-(m : ℤ)) * (N : ℤ) ≤ b + (-(t : ℤ)) * (N : ℤ) by
      simpa only [neg_mul, ← sub_eq_add_neg] using h.1)
    (show b + (-(t : ℤ)) * (N : ℤ) < cycleRep x by
      simpa only [neg_mul, ← sub_eq_add_neg] using h.2)
  omega

set_option maxHeartbeats 650000 in
/-- Each wraparound block has norm at most the Hardy constant times its
exponential damping. The estimate is independent of the cycle length. -/
theorem cyclicBoundary_rpow_bound {p q θ : ℝ} (hpq : p.HolderConjugate q)
    (hθ : 0 < θ) (hθp : θ < 1 / p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) [NeZero N] (b : ℤ) (m t : ℕ) (v : ZMod N → ℝ),
      ∑ x, (∑ y, |cyclicBoundaryEntry θ b m t x y * v y|) ^ p ≤
        C * Real.exp (1 - (m : ℝ)) ^ p * ∑ y, |v y| ^ p := by
  have hθ' : θ < 1 := hθp.trans (by simpa using one_div_lt_one_div_of_lt zero_lt_one hpq.lt)
  obtain ⟨C, hC, hh⟩ := hardyKernel_domination hpq hθ hθp
  refine ⟨C, hC, ?_⟩
  intro N _ b m t v
  let B := b - (t : ℤ) * (N : ℤ)
  let Y (y : ZMod N) := cycleRep y - (m : ℤ) * (N : ℤ)
  let R : Finset (ZMod N) := univ.filter fun x => B < cycleRep x
  let S : Finset (ZMod N) := univ.filter fun y => Y y ≤ B
  have hR (x : R) : B < cycleRep (x : ZMod N) := (mem_filter.mp x.property).2
  have hS (y : S) : Y y ≤ B := (mem_filter.mp y.property).2
  let r : R ↪ ℕ :=
    ⟨fun x => (cycleRep (x : ZMod N) - B).toNat - 1, fun x x' he => by
      apply Subtype.ext
      apply cycleRep_injective
      have h₁ := hR x
      have h₂ := hR x'
      change (cycleRep (x : ZMod N) - B).toNat - 1 = (cycleRep (x' : ZMod N) - B).toNat - 1 at he
      omega⟩
  let c : S ↪ ℕ :=
    ⟨fun y => (B - Y y).toNat, fun y y' he => by
      apply Subtype.ext
      apply cycleRep_injective
      have h₁ := hS y
      have h₂ := hS y'
      change (B - Y y).toNat = (B - Y y').toNat at he
      dsimp only [Y] at *
      omega⟩
  have hentry (x : R) (y : S) :
      |cyclicBoundaryEntry θ b m t (x : ZMod N) (y : ZMod N)| ≤ Real.exp (1 - (m : ℝ)) * hardyKernel θ (r x) (c y) := by
    have hx := hR x
    have hy := hS y
    let n := (cycleRep (x : ZMod N) - Y y).toNat
    have hn : cycleRep (x : ZMod N) - (n : ℤ) = Y y := by dsimp [n]; omega
    have hc : n - (cycleRep (x : ZMod N) - B).toNat = c y := by
      change (cycleRep (x : ZMod N) - Y y).toNat - (cycleRep (x : ZMod N) - B).toNat = (B - Y y).toNat
      omega
    have he := halflineCoefficient_cross_bound hθ hθ' (cycleDamping_pos N).le hx (hn ▸ hy)
    change |(if Y y ≤ B ∧ B < cycleRep (x : ZMod N) then
      halflineCoefficient θ (cycleDamping N) (cycleRep (x : ZMod N)) B n else 0)| ≤ _
    rw [ite_eq_left ⟨hy, hx⟩]
    rw [hc] at he
    refine he.trans (mul_le_mul_of_nonneg_right ?_ ?_)
    · have hd := boundary_wrap_damping N (i := -(m : ℤ))
        (cycleRep_one_le (x : ZMod N)) (cycleRep_le (y : ZMod N))
      have heq : n = (cycleRep (x : ZMod N) - cycleRep (y : ZMod N) -
          (-(m : ℤ)) * (N : ℤ)).toNat := by
        dsimp [n, Y]
        congr 1
        ring
      rw [heq]
      simpa only [Int.cast_neg, Int.cast_natCast, sub_eq_add_neg] using hd
    · unfold hardyKernel
      positivity
  have hm := hh r c (fun x y => |cyclicBoundaryEntry θ b m t (x : ZMod N) (y : ZMod N)|)
    (fun y => |v (y : ZMod N)|) (Real.exp (1 - (m : ℝ))) (Real.exp_nonneg _)
    (fun x y => by simpa only [abs_abs] using hentry x y)
  simp only [abs_abs, ← abs_mul] at hm
  have habs (x : R) :
      0 ≤ ∑ y : S, |cyclicBoundaryEntry θ b m t (x : ZMod N) (y : ZMod N) * v y| :=
    sum_nonneg fun _ _ => abs_nonneg _
  simp only [abs_of_nonneg (habs _)] at hm
  have hcol (x : ZMod N) :
      (∑ y, |cyclicBoundaryEntry θ b m t x y * v y|) =
      ∑ y ∈ S, |cyclicBoundaryEntry θ b m t x y * v y| := by
    change (∑ y, _) = ∑ y ∈ univ.filter (fun y => Y y ≤ B), _
    rw [sum_filter]
    apply sum_congr rfl
    intro y _
    by_cases hy : Y y ≤ B
    · rw [ite_eq_left hy]
    · rw [ite_eq_right hy]
      simp [cyclicBoundaryEntry, Y, B, hy]
  have hrow (x : ZMod N) (hx : x ∉ R) :
      (∑ y ∈ S, |cyclicBoundaryEntry θ b m t x y * v y|) ^ p = 0 := by
    have hx' : ¬ B < cycleRep x := fun h => hx (mem_filter.mpr ⟨mem_univ _, h⟩)
    simp [cyclicBoundaryEntry, B, hx', Real.zero_rpow hpq.pos.ne']
  simp_rw [hcol]
  calc
    _ = ∑ x ∈ R, (∑ y ∈ S, |cyclicBoundaryEntry θ b m t x y * v y|) ^ p :=
      (sum_subset (subset_univ _) (fun x _ hx => hrow x hx)).symm
    _ ≤ C * Real.exp (1 - (m : ℝ)) ^ p * ∑ y ∈ S, |v y| ^ p := by
      have hsumR (f : ZMod N → ℝ) : ∑ x ∈ R, f x = ∑ x : R, f x :=
        sum_subtype R (fun _ => Iff.rfl) f
      have hsumS (f : ZMod N → ℝ) : ∑ y ∈ S, f y = ∑ y : S, f y :=
        sum_subtype S (fun _ => Iff.rfl) f
      simpa only [hsumR, hsumS] using hm
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => Real.rpow_nonneg (abs_nonneg _) _)
        (mul_nonneg hC (Real.rpow_nonneg (Real.exp_nonneg _) _))

end ShowcaseProofs.D
