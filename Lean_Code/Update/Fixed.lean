module

public import Lean_Code.Update.FixedLarge

@[expose] public section

/-! The second assertion of Corollary 1.10, in each of the two relative
topologies and over each scalar field. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace SCSUpdate
variable {p : ℝ≥0∞} [Fact (1 ≤ p)]
namespace Fixed

theorem finite_tests (hp : 1 < p) (hf : p < ∞) {X : Type} [MetricSpace X]
    (ι : X → L ℝ p) (hι : Isometry ι)
    (add : ∀ x w, (∀ᵐ t : ℝ, 0 ≤ (w : L ℝ p) t) → ∃ y, ι y = ι x + w) : FiniteTests ι := by
  intro Λ _ hinf
  constructor
  · intro K
    have hc : IsClosed {x | FiniteOrder (ι x) Λ K} := (closed_order Λ K).preimage hι.continuous
    rw [hc.isNowhereDense_iff, Set.eq_empty_iff_forall_notMem]
    intro x h
    obtain ⟨ε, he, ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h)
    have perturb (w : L ℝ p) (hw : ‖w‖ = ε/2) (pos : ∀ᵐ t, 0 ≤ w t) :
        FiniteOrder (ι x + w) Λ K := by
      obtain ⟨y, hy⟩ := add x w pos
      rw [← hy]
      apply ball
      rw [Metric.mem_ball, ← hι.dist_eq, hy, dist_eq_norm, add_sub_cancel_left, hw]
      exact half_lt_self he
    by_cases hΛ : Bornology.IsBounded Λ
    · have h0 := zero_of_bounded hinf hΛ hf (v := ι x) (K := K) (ball (Metric.mem_ball_self he))
      obtain ⟨w, hw, pos, -⟩ := bump hf (half_pos he) one_pos ∅
      have hy := zero_of_bounded hinf hΛ hf (perturb w hw pos)
      rw [h0, zero_add] at hy
      rw [hy, norm_zero] at hw
      exact (half_pos he).ne hw
    · obtain ⟨w, hw, pos, no⟩ := defeats hΛ hp hf (ι x) (half_pos he) K
      exact no (perturb w hw pos)
  · intro v h
    rcases h with hr | hc
    · exact passes_finite hr
    · exact passes_finite hc

theorem full_tests (hp : 1 < p) (hf : p < ∞) : FiniteTests (p := p) id :=
  finite_tests hp hf id isometry_id (fun x w _ => ⟨x+w, rfl⟩)

theorem cone_tests (hp : 1 < p) (hf : p < ∞) : FiniteTests (fun x : Cone p => x.val) := by
  refine finite_tests hp hf (fun x : Cone p => x.val) (fun _ _ => rfl) ?_
  intro x w hw
  refine ⟨⟨x.val+w, ?_⟩, rfl⟩
  filter_upwards [x.property, hw, Lp.coeFn_add x.val w] with t hx ht he
  rw [he, Pi.add_apply]
  exact add_nonneg hx ht

theorem meagre_of_tests {X : Type} [TopologicalSpace X] {ι : X → L ℝ p} (h : FiniteTests ι)
    (Λ : Set ℝ) (hc : Λ.Countable) (hi : Λ.Infinite) :
    IsMeagre {x | PassesOrder ℝ (ι x) Λ ∨ PassesOrder ℂ (ι x) Λ} := by
  obtain ⟨bad, sub⟩ := h Λ hc hi
  refine (isMeagre_iUnion fun K => (bad K).isMeagre).mono ?_
  intro x hx
  obtain ⟨K, hK⟩ := sub x hx
  exact mem_iUnion.mpr ⟨K, hK⟩

end Fixed

theorem generic_fixed_shifts (hp : 1 < p) (hf : p < ∞) (Λ : Set ℝ)
    (hc : Λ.Countable) (hi : Λ.Infinite) :
    IsMeagre {x : L ℝ p | PassesOrder ℝ x Λ ∨ PassesOrder ℂ x Λ} ∧
    IsMeagre {x : Cone p | PassesOrder ℝ x.val Λ ∨ PassesOrder ℂ x.val Λ} :=
  ⟨Fixed.meagre_of_tests (Fixed.full_tests hp hf) Λ hc hi,
   Fixed.meagre_of_tests (Fixed.cone_tests hp hf) Λ hc hi⟩
end SCSUpdate
