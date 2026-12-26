module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Topology.Algebra.Indicator

@[expose] public section

/-! Smoothness across the edges of a truncated function whose boundary
derivatives vanish (Showcase-D, lem:acxi(c)). -/

noncomputable section

open Set Filter
open scoped Topology

namespace ShowcaseProofs.D

private theorem differentiable_indicator_of_frontier
    (S : Set ℝ) {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (h₀ : ∀ x ∈ frontier S, f x = 0) (h₁ : ∀ x ∈ frontier S, deriv f x = 0)
    (x : ℝ) :
    HasDerivAt (S.indicator f) (S.indicator (deriv f) x) x := by
  classical
  by_cases hx : x ∈ frontier S
  · have hval : S.indicator f x = 0 := by simp [indicator_apply, h₀ x hx]
    have hderiv : S.indicator (deriv f) x = 0 := by simp [indicator_apply, h₁ x hx]
    rw [hderiv]
    have hleft : HasDerivWithinAt (S.indicator f) 0 S x := by
      have h := (hf x).hasDerivAt.hasDerivWithinAt (s := S)
      rw [h₁ x hx] at h
      exact h.congr (fun y hy => indicator_of_mem hy _) (hval.trans (h₀ x hx).symm)
    have hright : HasDerivWithinAt (S.indicator f) 0 Sᶜ x :=
      (hasDerivAt_const x (0 : ℝ)).hasDerivWithinAt.congr
        (fun y hy => indicator_of_notMem hy _) hval
    exact (hleft.union hright).hasDerivAt (by rw [union_compl_self]; exact univ_mem)
  · have hi : x ∈ interior S ∪ interior Sᶜ := by
      simpa only [compl_frontier_eq_union_interior] using (show x ∈ (frontier S)ᶜ from hx)
    rcases hi with hi | hi
    · rw [indicator_of_mem (interior_subset hi)]
      refine (hf x).hasDerivAt.congr_of_eventuallyEq ?_
      filter_upwards [mem_interior_iff_mem_nhds.mp hi] with y hy
      exact indicator_of_mem hy _
    · rw [indicator_of_notMem (interior_subset hi)]
      refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [mem_interior_iff_mem_nhds.mp hi] with y hy
      exact indicator_of_notMem hy _

/-- The indicator commutes with derivatives up to n when the boundary jets
through order n are zero. -/
theorem iteratedDeriv_indicator_of_frontier {n : ℕ} (S : Set ℝ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ n f)
    (hzero : ∀ i ≤ n, ∀ x ∈ frontier S, iteratedDeriv i f x = 0) :
    ∀ i ≤ n, iteratedDeriv i (S.indicator f) = S.indicator (iteratedDeriv i f) := by
  have hd := (contDiff_nat_iff_iteratedDeriv.mp hf).2
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    rw [iteratedDeriv_succ, ih (Nat.le_of_succ_le hi), iteratedDeriv_succ]
    funext x
    apply HasDerivAt.deriv
    exact differentiable_indicator_of_frontier S (hd i (by omega))
      (hzero i (Nat.le_of_succ_le hi)) (by simpa only [iteratedDeriv_succ] using hzero (i + 1) hi) x

theorem contDiff_indicator_of_frontier {n : ℕ} (S : Set ℝ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ n f)
    (hzero : ∀ i ≤ n, ∀ x ∈ frontier S, iteratedDeriv i f x = 0) :
    ContDiff ℝ n (S.indicator f) := by
  obtain ⟨hc, hd⟩ := contDiff_nat_iff_iteratedDeriv.mp hf
  apply contDiff_nat_iff_iteratedDeriv.mpr
  constructor
  · intro i hi
    rw [iteratedDeriv_indicator_of_frontier S hf hzero i hi]
    exact (hc i hi).indicator (hzero i hi)
  · intro i hi x
    rw [iteratedDeriv_indicator_of_frontier S hf hzero i hi.le]
    exact (differentiable_indicator_of_frontier S (hd i hi) (hzero i hi.le)
      (by simpa only [iteratedDeriv_succ] using hzero (i + 1) (by omega)) x).differentiableAt

end ShowcaseProofs.D
