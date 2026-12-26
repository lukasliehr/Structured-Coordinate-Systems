module

public import Lean_Code.ShowcaseProofs.D.StageBudget
public import Lean_Code.ShowcaseProofs.D.Perturbation

@[expose] public section

/-! The summable perturbation by future generator edits (Showcase-D, d:limit). -/

noncomputable section

open Filter MeasureTheory Finset
open scoped ENNReal Topology

namespace ShowcaseProofs.D

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The real limit exists with a tail estimate measured from the generator
after each stage. -/
theorem exists_generatorLimit (v : ℕ → RealLp p) (e : ℕ → ℝ)
    (he : ∀ j, 0 ≤ e j) (hs : Summable e)
    (hstep : ∀ j, ‖v (j + 1) - v j‖ ≤ e j) :
    ∃ g : RealLp p, Tendsto v atTop (𝓝 g) ∧
      ∀ j, ‖g - v (j + 1)‖ ≤ ∑' i, if j < i then e i else 0 := by
  have hd (j : ℕ) : dist (v j) (v j.succ) ≤ e j := by
    rw [dist_comm, dist_eq_norm]
    exact hstep j
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_dist_le_of_summable e hd hs)
  refine ⟨g, hg, fun j => ?_⟩
  have hnorm := dist_le_tsum_of_dist_le_of_tendsto e hd hs hg (j + 1)
  rw [dist_comm, dist_eq_norm] at hnorm
  have hss : Summable (fun i => if j < i then e i else 0) :=
    hs.of_nonneg_of_le (fun i => by by_cases hi : j < i <;> simp [hi, he])
      (fun i => by by_cases hi : j < i <;> simp [hi, he])
  have hsplit := hss.sum_add_tsum_nat_add (j + 1)
  have hzero : (∑ i ∈ range (j + 1), if j < i then e i else 0) = 0 := by
    exact sum_eq_zero fun i hi => ite_eq_right (by have := mem_range.mp hi; omega)
  simp only [hzero, zero_add] at hsplit
  have heta (i : ℕ) : j < i + (j + 1) := by omega
  simp_rw [ite_eq_left (heta _), Nat.add_comm _ (j + 1)] at hsplit
  rwa [← hsplit]

/-- Any finite synthesis of reference blocks incurs an error at most ε/4
relative to its norm when all stages are replaced by the same limit generator. -/
theorem limitGenerator_blockError {ε K : ℝ} (hε : 0 < ε) (hK : 0 < K)
    (v : ℕ → RealLp p) (N : ℕ → ℕ) (shifts : ∀ j, Fin (N j) → ℝ)
    (Φ : ∀ j, (Fin (N j) → ℝ) → RealLp p)
    (c₀ : ℕ → ℝ) (hc₀ : ∀ j, 0 ≤ c₀ j)
    (hcoeff : ∀ j (b : Fin (N j) → ℝ), ∑ i, |b i| ≤ c₀ j * ‖Φ j b‖)
    (hstep : ∀ j, ‖v (j + 1) - v j‖ ≤ stageTolerance ε K c₀ j)
    (hstage : ∀ j (b : Fin (N j) → ℝ),
      ‖(∑ i, b i • translate (shifts j i) (v (j + 1))) - Φ j b‖ ≤
        stageTolerance ε K c₀ j * ‖Φ j b‖)
    (hblock : ∀ n (b : ∀ j, Fin (N j) → ℝ) j, j < n →
      ‖Φ j (b j)‖ ≤ 2 * K * ‖∑ i ∈ range n, Φ i (b i)‖) :
    ∃ g : RealLp p, Tendsto v atTop (𝓝 g) ∧
      ∀ n (b : ∀ j, Fin (N j) → ℝ),
        ‖(∑ j ∈ range n, ∑ i, b j i • translate (shifts j i) g) -
          ∑ j ∈ range n, Φ j (b j)‖ ≤ ε / 4 * ‖∑ j ∈ range n, Φ j (b j)‖ := by
  let e := stageTolerance ε K c₀
  obtain ⟨g, hg, htail⟩ := exists_generatorLimit v e (fun j =>
    (stageTolerance_pos hε hK hc₀ j).le) (stageTolerance_summable hε hK hc₀) hstep
  refine ⟨g, hg, fun n b => ?_⟩
  let F := ∑ j ∈ range n, Φ j (b j)
  let P (j : ℕ) (f : RealLp p) := ∑ i, b j i • translate (shifts j i) f
  let B (j : ℕ) := ∑' i, if j < i then e i else 0
  have hB (j : ℕ) : 0 ≤ B j := norm_nonneg _ |>.trans (htail j)
  have hdiff (j : ℕ) : ‖P j g - P j (v (j + 1))‖ ≤ c₀ j * ‖Φ j (b j)‖ * B j := by
    unfold P
    rw [← sum_sub_distrib]
    calc
      _ ≤ ∑ i, ‖b j i • translate (shifts j i) g -
          b j i • translate (shifts j i) (v (j + 1))‖ := norm_sum_le _ _
      _ = (∑ i, |b j i|) * ‖g - v (j + 1)‖ := by
        simp_rw [← smul_sub, ← translate_sub, norm_smul, norm_translate, Real.norm_eq_abs, sum_mul]
      _ ≤ _ := mul_le_mul (hcoeff j (b j)) (htail j) (norm_nonneg _)
        (mul_nonneg (hc₀ j) (norm_nonneg _))
  have hpiece (j : ℕ) (hj : j ∈ range n) :
      ‖P j g - Φ j (b j)‖ ≤ (e j + c₀ j * B j) * (2 * K * ‖F‖) := by
    calc
      _ = ‖(P j g - P j (v (j + 1))) + (P j (v (j + 1)) - Φ j (b j))‖ := by
        rw [sub_add_sub_cancel]
      _ ≤ ‖P j g - P j (v (j + 1))‖ + ‖P j (v (j + 1)) - Φ j (b j)‖ := norm_add_le _ _
      _ ≤ c₀ j * ‖Φ j (b j)‖ * B j + e j * ‖Φ j (b j)‖ :=
        add_le_add (hdiff j) (hstage j (b j))
      _ = (e j + c₀ j * B j) * ‖Φ j (b j)‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hblock n b j (mem_range.mp hj))
        (add_nonneg (stageTolerance_pos hε hK hc₀ j).le (mul_nonneg (hc₀ j) (hB j)))
  change ‖(∑ j ∈ range n, P j g) - ∑ j ∈ range n, Φ j (b j)‖ ≤ ε / 4 * ‖F‖
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ j ∈ range n, ‖P j g - Φ j (b j)‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ range n, (e j + c₀ j * B j) * (2 * K * ‖F‖) := sum_le_sum hpiece
    _ ≤ ε / (8 * K) * (2 * K * ‖F‖) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (sum_laterErrors_tsum_le hε hK hc₀ n) (by positivity)
    _ = _ := by field_simp; ring

end ShowcaseProofs.D
