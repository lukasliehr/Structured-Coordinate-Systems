module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic

@[expose] public section

/-! A compactly supported smooth cutoff whose integer translates sum to one. -/

noncomputable section
open Filter Finset Set
open scoped Topology

namespace ShowcaseProofs.D

def finiteGridBaseCutoff : ContDiffBump (0 : ℝ) :=
  ⟨1 / 2, 2 / 3, by norm_num, by norm_num⟩

def finiteGridPeriodization (x : ℝ) : ℝ :=
  ∑' j : ℤ, finiteGridBaseCutoff (x + j)

private def finiteGridRelevantShifts (x : ℝ) : Finset ℤ :=
  Finset.Icc ⌊-x - 2⌋ ⌈-x + 2⌉

private theorem finiteGridBaseCutoff_vanish (x y : ℝ) (hxy : |y - x| < 1)
    (j : ℤ) (hj : j ∉ finiteGridRelevantShifts x) :
    finiteGridBaseCutoff (y + j) = 0 := by
  by_contra hn
  have hY : (y + (j : ℝ)) ∈ Metric.ball (0 : ℝ) finiteGridBaseCutoff.rOut := by
    rw [← finiteGridBaseCutoff.support_eq]
    exact hn
  have hA : |y + (j : ℝ)| < 2 / 3 := by
    simpa only [finiteGridBaseCutoff, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hY
  have hleft : (-x - 2 : ℝ) ≤ j := by linarith [(abs_lt.mp hxy).2, (abs_lt.mp hA).1]
  have hright : (j : ℝ) ≤ -x + 2 := by linarith [(abs_lt.mp hxy).1, (abs_lt.mp hA).2]
  exact hj (mem_Icc.mpr ⟨Int.cast_le.mp ((Int.floor_le _).trans hleft),
    Int.cast_le.mp (hright.trans (Int.le_ceil _))⟩)

theorem summable_finiteGridPeriodization (x : ℝ) :
    Summable (fun j : ℤ => finiteGridBaseCutoff (x + j)) :=
  (hasSum_sum_of_ne_finset_zero (s := finiteGridRelevantShifts x)
    (fun j hj => finiteGridBaseCutoff_vanish x x (by norm_num) j hj)).summable

theorem contDiff_finiteGridPeriodization :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) finiteGridPeriodization := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  have hlocal : finiteGridPeriodization =ᶠ[𝓝 x]
      fun y => ∑ j ∈ finiteGridRelevantShifts x, finiteGridBaseCutoff (y + j) := by
    filter_upwards [Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1)] with y hy
    exact tsum_eq_sum (fun j hj => finiteGridBaseCutoff_vanish x y
      (by simpa only [Metric.mem_ball, Real.dist_eq] using hy) j hj)
  have hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun y => ∑ j ∈ finiteGridRelevantShifts x, finiteGridBaseCutoff (y + j)) :=
    by simpa only [Finset.sum_apply] using
      (ContDiff.sum (s := finiteGridRelevantShifts x)
        (f := fun (j : ℤ) (y : ℝ) => finiteGridBaseCutoff (y + j))
        (fun _ _ => finiteGridBaseCutoff.contDiff.comp (contDiff_id.add contDiff_const)))
  exact hsm.contDiffAt.congr_of_eventuallyEq hlocal

theorem one_le_finiteGridPeriodization (x : ℝ) : 1 ≤ finiteGridPeriodization x := by
  let j : ℤ := -⌊x + 1 / 2⌋
  have hJ : |x + (j : ℝ)| ≤ 1 / 2 := by
    rw [abs_le]
    dsimp only [j]
    rw [Int.cast_neg]
    exact ⟨by linarith [Int.floor_le (x + 1 / 2)], by linarith [Int.lt_floor_add_one (x + 1 / 2)]⟩
  have hC : finiteGridBaseCutoff (x + j) = 1 := by
    apply finiteGridBaseCutoff.one_of_mem_closedBall
    simpa only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, finiteGridBaseCutoff] using hJ
  rw [← hC]
  exact (summable_finiteGridPeriodization x).le_tsum j fun _ _ => finiteGridBaseCutoff.nonneg

theorem finiteGridPeriodization_add_int (x : ℝ) (z : ℤ) :
    finiteGridPeriodization (x + z) = finiteGridPeriodization x := by
  unfold finiteGridPeriodization
  calc
    _ = ∑' j : ℤ, finiteGridBaseCutoff (x + ((Equiv.addLeft z) j : ℝ)) := by
      apply tsum_congr
      intro j
      change finiteGridBaseCutoff (x + (z : ℝ) + j) = finiteGridBaseCutoff (x + ((z + j : ℤ) : ℝ))
      simp only [Int.cast_add, add_assoc]
    _ = _ := (Equiv.addLeft z).tsum_eq (fun j : ℤ => (finiteGridBaseCutoff (x + (j : ℝ)) : ℝ))

def finiteGridPartition (x : ℝ) : ℝ := finiteGridBaseCutoff x / finiteGridPeriodization x

theorem contDiff_finiteGridPartition : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) finiteGridPartition :=
  finiteGridBaseCutoff.contDiff.div contDiff_finiteGridPeriodization
    (fun x => (lt_of_lt_of_le zero_lt_one (one_le_finiteGridPeriodization x)).ne')

theorem finiteGridPartition_eq_zero {x : ℝ} (hx : 2 / 3 ≤ |x|) :
    finiteGridPartition x = 0 := by
  have hc : finiteGridBaseCutoff x = 0 := by
    by_contra hn
    have hs : x ∈ Function.support finiteGridBaseCutoff := hn
    rw [finiteGridBaseCutoff.support_eq] at hs
    exact (not_lt_of_ge hx) (by simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs,
      finiteGridBaseCutoff] using hs)
  rw [finiteGridPartition, hc, zero_div]

theorem finiteGridPartition_nonneg (x : ℝ) : 0 ≤ finiteGridPartition x :=
  div_nonneg finiteGridBaseCutoff.nonneg (zero_le_one.trans (one_le_finiteGridPeriodization x))

theorem hasSum_finiteGridPartition (x : ℝ) :
    HasSum (fun j : ℤ => finiteGridPartition (x + j)) 1 := by
  have hs := (summable_finiteGridPeriodization x).hasSum.div_const (finiteGridPeriodization x)
  change HasSum _ (finiteGridPeriodization x / finiteGridPeriodization x) at hs
  rw [div_self (lt_of_lt_of_le zero_lt_one (one_le_finiteGridPeriodization x)).ne'] at hs
  simpa only [finiteGridPartition, finiteGridPeriodization_add_int] using hs

end ShowcaseProofs.D
