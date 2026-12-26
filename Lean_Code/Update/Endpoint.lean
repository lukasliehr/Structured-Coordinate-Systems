module

public import Lean_Code.Update.Positive
public import Lean_Code.Update.EndpointDensity

@[expose] public section

/-! The L¹ endpoint of the positive-vector construction. Each splitting
proportion is proportional to the reciprocal of the next depth. The proportions
tend to zero, but their sum on each infinite path diverges. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Filter StructuredBases
open scoped ENNReal Topology ComplexOrder
open StructuredBases.PositiveL1 (splitSeq index_cases)

namespace SCSUpdate
namespace Endpoint

/-- Depth in the ternary tree, including edges to fresh units. -/
def depth : ℕ → ℕ
  | 0 => 0
  | k + 1 => depth (k / 3) + 1
  decreasing_by omega

theorem depth_left (k : ℕ) : depth (3 * k + 1) = depth k + 1 := by
  rw [depth, show 3 * k / 3 = k by omega]

theorem depth_right (k : ℕ) : depth (3 * k + 2) = depth k + 1 := by
  rw [depth, show (3 * k + 1) / 3 = k by omega]

/-- Every fixed depth contains only finitely many indices. -/
theorem tendsto_depth : Tendsto depth atTop atTop := by
  refine tendsto_atTop.2 fun d => ?_
  induction d with
  | zero => exact Eventually.of_forall fun _ => Nat.zero_le _
  | succ d ih =>
    obtain ⟨N, hN⟩ := eventually_atTop.1 ih
    filter_upwards [eventually_ge_atTop (3 * N + 1)] with n hn
    cases n with
    | zero => omega
    | succ k =>
      rw [depth]
      exact Nat.succ_le_succ (hN (k / 3) (by omega))

def proportion (c : ℝ) (k : ℕ) : ℝ := c / (↑(depth k + 1) : ℝ)

theorem proportion_pos {c : ℝ} (hc : 0 < c) (k : ℕ) : 0 < proportion c k := by
  unfold proportion
  positivity

theorem proportion_le {c : ℝ} (hc : 0 < c) (k : ℕ) : proportion c k ≤ c := by
  exact div_le_self hc.le (by simp)

theorem tendsto_proportion (c : ℝ) : Tendsto (proportion c) atTop (𝓝 0) := by
  have hp : Tendsto (fun k => (↑(depth k + 1) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 1).comp tendsto_depth)
  exact hp.const_div_atTop c

theorem refines_proportion (z : ℕ → ℤ) {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1 / 2) :
    Refines z (proportion c) := by
  let w (k : ℕ) := c * (harmonic (depth k) : ℝ)
  have hw : Tendsto w atTop atTop := by
    refine Tendsto.const_mul_atTop hc ?_
    apply tendsto_atTop_mono (fun k => log_add_one_le_harmonic (depth k))
    exact Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 1).comp tendsto_depth))
  have edge {i k : ℕ} (h : depth i = depth k + 1) : w i = w k + proportion c k := by
    unfold w proportion
    rw [h, harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, mul_add, div_eq_mul_inv]
  exact refines_of_weight z (proportion_pos hc) (fun k => (proportion_le hc k).trans hc') w hw
    (fun k => edge (depth_left k)) (fun k => edge (depth_right k))

theorem tendsto_excess (c : ℝ) : Tendsto (excess (proportion c)) atTop (𝓝 0) := by
  have ht : Tendsto (fun k => 2 * proportion c k) atTop (𝓝 0) := by
    simpa using (tendsto_proportion c).const_mul 2
  rw [Metric.tendsto_atTop] at ht ⊢
  intro δ hδ
  obtain ⟨N, hN⟩ := ht δ hδ
  refine ⟨2 * N + 1, fun k hk => ?_⟩
  induction k using index_cases with
  | zero => omega
  | odd n => simpa using hδ
  | even n =>
    rw [excess_even]
    exact hN n (by omega)

theorem excess_bounds {c : ℝ} (hc : 0 < c) (N : ℕ) :
    0 ≤ excess (proportion c) N ∧ excess (proportion c) N ≤ 2 * c := by
  induction N using index_cases with
  | zero => simp [excess, hc.le]
  | odd n => simp [hc.le]
  | even n =>
    rw [excess_even]
    constructor <;> linarith [proportion_pos hc n, proportion_le hc n]

/-- Pass each cut estimate from longer finite sums to arbitrary inputs using
the ordered expansions of the basis obtained from the uniform criterion. -/
theorem projection_bound {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (b : SchauderBasis 𝕜 X) {N : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ M (a : ℕ → 𝕜), N ≤ M →
      ‖∑ k ∈ Finset.range N, a k • b k‖ ≤ C * ‖∑ k ∈ Finset.range M, a k • b k‖) :
    ‖b.proj N‖ ≤ C := by
  refine (b.proj N).opNorm_le_bound hC fun x => ?_
  apply ge_of_tendsto ((tendsto_expansion b x).norm.const_mul C)
  filter_upwards [eventually_ge_atTop N] with M hM
  rw [SchauderBasis.proj_apply]
  exact h M (fun k => b.coord k x) hM

end Endpoint

open Endpoint in
/-- The nonnegative basis in L¹ has norm-one odd projections and even
projections bounded by one plus twice the current splitting proportion. -/
theorem oneConstruction : OneConstruction := by
  intro 𝕜 inst ε hε
  let c := min ε 1 / 4
  have hc : 0 < c := by unfold c; positivity
  have hc' : c ≤ 1 / 2 := by unfold c; linarith [min_le_right ε (1 : ℝ)]
  have he (N : ℕ) : excess (proportion c) N ≤ ε / 2 :=
    (excess_bounds hc N).2.trans (by unfold c; linarith [min_le_left ε (1 : ℝ)])
  let z : ℕ → ℤ := Equiv.intEquivNat.symm
  have hz : Function.Bijective z := Equiv.intEquivNat.symm.bijective
  have cells := splitCells hz.injective (proportion_pos hc)
    (fun n => (proportion_le hc n).trans_lt (by linarith))
  have hs := cells.splitSystem (𝕜 := 𝕜)
  obtain ⟨b, hb, _⟩ := exists_schauderBasis_of_prefix_bound' (𝕜 := 𝕜) (C := 1 + ε / 2)
    (splitSeq (cells.vec 𝕜)) hs.splitSeq_ne_zero
    (dense_span_splitSeq hz (refines_proportion z hc hc') cells)
    (fun N M a hNM => (hs.prefix_bound N M a hNM).trans
      (mul_le_mul_of_nonneg_right (by linarith [he N]) (norm_nonneg _)))
  refine ⟨b, fun n => ?_, excess (proportion c), tendsto_excess c, fun N _ => ⟨?_, he N⟩⟩
  · rw [hb]
    exact cells.splitSeq_nonneg n
  · apply projection_bound b (by linarith [(excess_bounds hc N).1])
    rw [hb]
    exact hs.prefix_bound N

end SCSUpdate
