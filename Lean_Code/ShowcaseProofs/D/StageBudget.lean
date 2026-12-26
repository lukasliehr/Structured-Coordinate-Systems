module

public import Lean_Code.ShowcaseProofs.D.StageData

@[expose] public section

/-! The coefficient-weighted tolerances of the infinite construction. -/

noncomputable section

open Filter
open scoped BigOperators Topology

namespace ShowcaseProofs.D

/-- The budget uses zero-based stages, so the manuscript's first index is `j + 1`. -/
def stageTolerance (ε K : ℝ) (c : ℕ → ℝ) (j : ℕ) : ℝ :=
  (ε / (16 * K)) * (1 / 2 : ℝ) ^ j / (1 + ∑ i ∈ Finset.range j, c i)

theorem stageTolerance_pos {ε K : ℝ} (hε : 0 < ε) (hK : 0 < K)
    {c : ℕ → ℝ} (hc : ∀ i, 0 ≤ c i) (j : ℕ) :
    0 < stageTolerance ε K c j := by
  unfold stageTolerance
  have hsum : 0 ≤ ∑ i ∈ Finset.range j, c i := Finset.sum_nonneg fun i _ => hc i
  positivity

theorem stageTolerance_mul_weight {K : ℝ} (ε : ℝ) {c : ℕ → ℝ} (hc : ∀ i, 0 ≤ c i) (j : ℕ) :
    stageTolerance ε K c j * (1 + ∑ i ∈ Finset.range j, c i) =
      (ε / (16 * K)) * (1 / 2 : ℝ) ^ j := by
  unfold stageTolerance
  apply div_mul_cancel₀
  have hsum : 0 ≤ ∑ i ∈ Finset.range j, c i := Finset.sum_nonneg fun i _ => hc i
  positivity

/-- Reordering finite sums counts the effect of every later edit on each
earlier block exactly once. -/
theorem sum_laterErrors (c e : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range n, (e j + c j * ∑ i ∈ Finset.range n, (if j < i then e i else 0)) =
      ∑ i ∈ Finset.range n, e i * (1 + ∑ j ∈ Finset.range i, c j) := by
  classical
  rw [Finset.sum_add_distrib]
  simp_rw [Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [mul_add, mul_one, Finset.mul_sum]
  congr 1
  rw [← Finset.sum_filter]
  have hm : (Finset.range n).filter (fun j => j < i) = Finset.range i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range] at *
    omega
  rw [hm]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem sum_stageTolerance_weighted_le {ε K : ℝ} (hε : 0 < ε) (hK : 0 < K)
    {c : ℕ → ℝ} (hc : ∀ i, 0 ≤ c i) (n : ℕ) :
    ∑ i ∈ Finset.range n, stageTolerance ε K c i * (1 + ∑ j ∈ Finset.range i, c j)
      ≤ ε / (8 * K) := by
  simp_rw [stageTolerance_mul_weight ε hc, ← Finset.mul_sum]
  have hgeom : ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i ≤ 2 := by
    have hs := summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    refine (hs.sum_le_tsum (Finset.range n) (fun i _ => by positivity)).trans_eq ?_
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  calc
    _ ≤ ε / (16 * K) * 2 := mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = _ := by ring


/-- The edit sequence is summable because each denominator has weight at least one. -/
theorem stageTolerance_summable {ε K : ℝ} (hε : 0 < ε) (hK : 0 < K)
    {c : ℕ → ℝ} (hc : ∀ i, 0 ≤ c i) :
    Summable (stageTolerance ε K c) := by
  have hs := summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  refine (hs.mul_left (ε / (16 * K))).of_nonneg_of_le
    (fun j => (stageTolerance_pos hε hK hc j).le) fun j => ?_
  unfold stageTolerance
  have hj : 0 ≤ ∑ i ∈ Finset.range j, c i := Finset.sum_nonneg fun i _ => hc i
  exact div_le_self (by positivity) (by linarith)

theorem tsum_stageTolerance_weighted {ε K : ℝ}
    {c : ℕ → ℝ} (hc : ∀ i, 0 ≤ c i) :
    ∑' i, stageTolerance ε K c i * (1 + ∑ j ∈ Finset.range i, c j) = ε / (8 * K) := by
  simp_rw [stageTolerance_mul_weight ε hc, tsum_mul_left]
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num
  ring


/-- The finite collection of block errors has a uniform bound even after all
future edits to the generator are included. -/
theorem sum_laterErrors_tsum_le {ε K : ℝ} (hε : 0 < ε) (hK : 0 < K)
    {c : ℕ → ℝ} (hc : ∀ i, 0 ≤ c i) (n : ℕ) :
    let e := stageTolerance ε K c
    ∑ j ∈ Finset.range n, (e j + c j * ∑' i, if j < i then e i else 0) ≤ ε / (8 * K) := by
  let e := stageTolerance ε K c
  have he (i : ℕ) : 0 ≤ e i := (stageTolerance_pos hε hK hc i).le
  have hs : Summable e := stageTolerance_summable hε hK hc
  change ∑ j ∈ Finset.range n, (e j + c j * ∑' i, if j < i then e i else 0) ≤ _
  have hlim : Tendsto
      (fun M : ℕ => ∑ j ∈ Finset.range n,
        (e j + c j * ∑ i ∈ Finset.range M, if j < i then e i else 0)) atTop
      (𝓝 (∑ j ∈ Finset.range n, (e j + c j * ∑' i, if j < i then e i else 0))) := by
    apply tendsto_finsetSum
    intro j _
    have ha : Summable fun i => if j < i then e i else 0 :=
      hs.of_nonneg_of_le
        (fun i => by by_cases hi : j < i <;> simp [hi, he])
        (fun i => by by_cases hi : j < i <;> simp [hi, he])
    exact tendsto_const_nhds.add (ha.hasSum.tendsto_sum_nat.const_mul (c j))
  apply le_of_tendsto hlim
  filter_upwards [eventually_ge_atTop n] with M hnM
  calc
    _ ≤ ∑ j ∈ Finset.range M, (e j + c j * ∑ i ∈ Finset.range M, if j < i then e i else 0) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hnM)
      intro j _ _
      have hrow : 0 ≤ ∑ i ∈ Finset.range M, if j < i then e i else 0 := by
        exact Finset.sum_nonneg fun i _ => by by_cases hi : j < i <;> simp [hi, he]
      exact add_nonneg (he j) (mul_nonneg (hc j) hrow)
    _ = ∑ i ∈ Finset.range M, e i * (1 + ∑ j ∈ Finset.range i, c j) :=
      sum_laterErrors c e M
    _ ≤ _ := sum_stageTolerance_weighted_le hε hK hc M

end ShowcaseProofs.D
