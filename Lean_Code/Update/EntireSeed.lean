module

public import Lean_Code.Update.EntireNorm

@[expose] public section

/-! The finite centers are entire and have all real exponential moments.
Decay on translates of each disk is preserved by the finite editing operations. -/

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace SCSUpdate.Density.Entire

def Escape (F : ℂ → ℂ) : Prop :=
  ∀ R ε : ℝ, 0 < ε → ∃ M : ℝ, ∀ b : ℝ, M < |b| → ∀ z : ℂ, ‖z‖ ≤ R → ‖F (z - b)‖ ≤ ε

def Moments (v : Raw) : Prop := ∀ t : ℝ, Integrable (fun x => v x * Real.exp (t*x))

structure Regular (F : ℂ → ℂ) (v : Raw) : Prop where
  diff : Differentiable ℂ F
  re : ∀ x : ℝ, F x = (v x : ℂ)
  nonneg : ∀ x, 0 ≤ v x
  escape : Escape F
  moments : Moments v

namespace Regular
variable {F G : ℂ → ℂ} {v w : Raw} (h : Regular F v)
include h

theorem continuous : Continuous v :=
  (Complex.continuous_re.comp (h.diff.continuous.comp Complex.continuous_ofReal)).congr
    fun t => by simp [h.re]

theorem tail (ε : ℝ) (he : 0 < ε) : ∃ M : ℝ, ∀ x : ℝ, M < |x| → ‖v x‖ ≤ ε := by
  obtain ⟨M, hM⟩ := h.escape 0 ε he
  refine ⟨M, fun x hx => ?_⟩
  simpa only [Complex.ofReal_neg, zero_sub, neg_neg, h.re, Complex.norm_real] using
    hM (-x) (by rwa [abs_neg]) 0 norm_zero.le

theorem bounded : ∃ C : ℝ, 0 < C ∧ ∀ x, ‖v x‖ ≤ C := by
  obtain ⟨M,hM⟩ := h.tail 1 one_pos
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn
    h.continuous.continuousOn
  refine ⟨max C 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun x => ?_⟩
  rcases le_or_gt |x| M with hx | hx
  · exact (hC x (abs_le.mp hx)).trans (le_max_left _ _)
  · exact (hM x hx).trans (le_max_right _ _)

theorem integrable : Integrable v := by
  simpa only [zero_mul, Real.exp_zero, mul_one] using h.moments 0

theorem all : AllLp v := by
  obtain ⟨C, -, hC⟩ := h.bounded
  exact allLp_of_int h.integrable (memLp_top_of_bound h.integrable.1 C (Eventually.of_forall hC))

theorem add (h' : Regular G w) : Regular (F+G) (v+w) := by
  refine ⟨h.diff.add h'.diff, fun x => by simp [h.re,h'.re], fun x => add_nonneg
    (h.nonneg x) (h'.nonneg x), ?_, fun t => ?_⟩
  · intro R ε he
    obtain ⟨A,hA⟩ := h.escape R (ε/2) (by positivity)
    obtain ⟨B,hB⟩ := h'.escape R (ε/2) (by positivity)
    refine ⟨max A B, fun b hb z hz => (norm_add_le _ _).trans ?_⟩
    exact (add_le_add (hA b (max_lt_iff.mp hb).1 z hz) (hB b (max_lt_iff.mp hb).2 z hz)).trans_eq
      (add_halves _)
  · simp only [Pi.add_apply, add_mul]
    exact (h.moments t).add (h'.moments t)

theorem scale {c : ℝ} (hc : 0 ≤ c) :
    Regular (fun z => (c:ℂ) * F z) (fun x => c * v x) := by
  refine ⟨h.diff.const_mul _, fun x => by simp [h.re], fun x => mul_nonneg hc (h.nonneg x),
    ?_, fun t => ?_⟩
  · intro R ε he
    obtain ⟨M,hM⟩ := h.escape R (ε/(c+1)) (by positivity)
    refine ⟨M, fun b hb z hz => ?_⟩
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc]
    have := (le_div_iff₀ (by positivity : 0 < c+1)).mp (hM b hb z hz)
    nlinarith [norm_nonneg (F (z-b))]
  · simpa only [mul_assoc] using (h.moments t).const_mul c

theorem shift (a : ℝ) : Regular (fun z : ℂ => F (z-a)) (fun x => v (x-a)) := by
  refine ⟨h.diff.comp (differentiable_id.sub_const _), fun x => by rw [← Complex.ofReal_sub,h.re],
    fun _ => h.nonneg _, ?_, fun t => ?_⟩
  · intro R ε he
    obtain ⟨M,hM⟩ := h.escape R ε he
    refine ⟨M + |a|, fun b hb z hz => ?_⟩
    change ‖F (z - b - a)‖ ≤ ε
    rw [sub_sub, ← Complex.ofReal_add]
    apply hM _ _ z hz
    have := abs_sub_abs_le_abs_sub b (-a)
    rw [abs_neg, sub_neg_eq_add] at this
    linarith
  · have hs := (memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr (h.moments t)).comp_measurePreserving
      (measurePreserving_sub_right volume a))).mul_const (Real.exp (t*a))
    refine hs.congr (Eventually.of_forall fun x => ?_)
    change v (x-a) * Real.exp (t*(x-a)) * Real.exp (t*a) = _
    rw [mul_assoc, ← Real.exp_add, show t*(x-a)+t*a = t*x by ring]

theorem flip : Regular (fun z => F (-z)) (fun x => v (-x)) := by
  refine ⟨h.diff.comp differentiable_id.neg, fun x => by rw [← Complex.ofReal_neg, h.re],
    fun _ => h.nonneg _, ?_, fun t => ?_⟩
  · intro R ε he
    obtain ⟨M,hM⟩ := h.escape R ε he
    refine ⟨M, fun b hb z hz => ?_⟩
    simpa [sub_eq_add_neg, add_comm] using hM (-b) (by rwa [abs_neg]) (-z) (by rwa [norm_neg])
  · simpa [Function.comp_def] using
      memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr (h.moments (-t))).comp_measurePreserving (Measure.measurePreserving_neg volume))

omit h in
theorem zero : Regular 0 0 := by
  refine ⟨differentiable_const _, by simp, by simp, fun _ _ he => ⟨0, ?_⟩, by simp [Moments]⟩
  simp [he.le]

omit h in
theorem sum {ι : Type} [Fintype ι] {F : ι → ℂ → ℂ} {v : ι → Raw}
    (h : ∀ i, Regular (F i) (v i)) : Regular (∑ i, F i) (∑ i, v i) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction with
  | empty => simpa using zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a).add ih

end Regular

structure Seed (even : Bool) where
  F : ℂ → ℂ
  v : Raw
  good : Regular F v
  pos : ∀ x, 0 < v x
  symm : even = true → Function.Even v

namespace Seed
variable {even : Bool} (T : Seed even)

theorem center : Center T.v := by
  refine ⟨?_, T.good.all, fun ε he => ?_⟩
  · intro hz
    obtain ⟨x,hx⟩ := hz.exists
    exact (T.pos x).ne' hx
  · obtain ⟨M,hM⟩ := T.good.tail (ε/2) (by positivity)
    exact ⟨M, Eventually.of_forall fun x hx =>
      (show |T.v x| ≤ ε/2 from hM x hx).trans_lt (half_lt_self he)⟩

instance : TopologicalSpace (Seed even) := ⊥
instance : DiscreteTopology (Seed even) := ⟨rfl⟩

end Seed
end SCSUpdate.Density.Entire
