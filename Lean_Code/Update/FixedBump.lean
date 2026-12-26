module

public import Lean_Code.Update.FixedOrder
public import Lean_Code.PositiveBiorthogonal.BasicLp
public import Lean_Code.SchauderTranslates.Lp.DisjointNorm

@[expose] public section

/-! Compact truncations, separated shifts, and nonnegative almost invariant
unit vectors given by long intervals. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
open SchauderTranslates.LpConstruction (norm_finset_sum_rpow integrable_norm_rpow)
open PositiveBiorthogonal (cut coeFn_cut indicator_norm indicator_difference_norm
  cut_norm_le norm_rpow_eq_integral)
namespace SCSUpdate.Fixed
variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

lemma compact_approx (hf : p < ∞) (v : L ℝ p) {ε : ℝ} (he : 0 < ε) :
    ∃ (R : ℝ) (u : L ℝ p), 0 ≤ R ∧ (∀ᵐ x, R < |x| → u x = 0) ∧
      ‖v-u‖ < ε ∧ ‖u‖ ≤ ‖v‖ := by
  let S (n : ℕ) := {x : ℝ | (n : ℝ) < |x|}
  have hm (n : ℕ) : MeasurableSet (S n) := measurableSet_lt measurable_const measurable_id.abs
  have ha : Antitone S := by
    intro i j hij x hx
    exact lt_of_le_of_lt (by exact_mod_cast hij : (i : ℝ) ≤ j) hx
  have hi : (⋂ n, S n) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt |x|
    exact hn.not_ge ((mem_iInter.mp hx n : (n : ℝ) < |x|).le)
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hr := ENNReal.toReal_pos hp0 hf.ne
  have ht := tendsto_setIntegral_of_antitone hm ha
    ⟨0, (integrable_norm_rpow v hp0 hf.ne).integrableOn⟩
  rw [hi, setIntegral_empty] at ht
  obtain ⟨n, hn⟩ := ((tendsto_order.mp ht).2 _ (Real.rpow_pos_of_pos he p.toReal)).exists
  let u := cut (S n)ᶜ (hm n).compl v
  refine ⟨n, u, by positivity, ?_, ?_, cut_norm_le _ _ _⟩
  · filter_upwards [coeFn_cut (S n)ᶜ (hm n).compl v] with x hx
    intro h
    change x ∈ S n at h
    exact hx.trans (indicator_of_notMem (notMem_compl_iff.mpr h) _)
  · have eq : ‖v-u‖ ^ p.toReal = ∫ x in S n, ‖v x‖ ^ p.toReal := by
      rw [norm_rpow_eq_integral (v-u) hp0 hf.ne, ← integral_indicator (hm n)]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub v u, coeFn_cut (S n)ᶜ (hm n).compl v] with x h₁ h₂
      change u x = _ at h₂
      rw [h₁, Pi.sub_apply, h₂]
      by_cases h : x ∈ S n <;> simp [h, Real.zero_rpow hr.ne']
    rw [← eq] at hn
    exact lt_of_not_ge (fun h => hn.not_ge (Real.rpow_le_rpow he.le h hr.le))

def segment (p : ℝ≥0∞) (a t : ℝ) : L ℝ p :=
  indicatorConstLp p (show MeasurableSet (Ico a (a+t)) from measurableSet_Ico)
    (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top) 1

lemma shift_segment (a t : ℝ) : shift a (segment p 0 t) = segment p a t := by
  apply Lp.ext
  have h := ShowcaseProofs.translate_ae_congr a (segment p 0 t)
    (show (segment p 0 t : ℝ → ℝ) =ᵐ[volume] (Ico 0 (0+t)).indicator (fun _ => 1) from
      indicatorConstLp_coeFn)
  have h' : (segment p a t : ℝ → ℝ) =ᵐ[volume] (Ico a (a+t)).indicator (fun _ => 1) :=
    indicatorConstLp_coeFn
  refine h.trans (Filter.EventuallyEq.trans ?_ h'.symm)
  filter_upwards with x
  have he : x - a ∈ Ico (0 : ℝ) (0+t) ↔ x ∈ Ico a (a+t) := by
    simp only [mem_Ico]; constructor <;> intro hx <;> constructor <;> linarith
  by_cases hx : x ∈ Ico a (a+t)
  · rw [indicator_of_mem (he.mpr hx), indicator_of_mem hx]
  · rw [indicator_of_notMem (he.not.mpr hx), indicator_of_notMem hx]

lemma shift_segment_bound (hf : p < ∞) {M : ℝ} (hM : 0 ≤ M) (t a : ℝ) (ha : |a| ≤ M) :
    ‖shift a (segment p 0 t) - segment p 0 t‖ ≤ (4*M) ^ (1 / p.toReal) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hs : symmDiff (Ico a (a+t)) (Ico (0:ℝ) (0+t)) ⊆
      Ico (-M) M ∪ Ico (t-M) (t+M) := by
    intro x hx
    obtain ⟨h₁,h₂⟩ := abs_le.mp ha
    simp only [Set.symmDiff_def, mem_union, Set.mem_sdiff, mem_Ico] at hx ⊢
    grind
  rw [shift_segment]
  unfold segment
  rw [indicator_difference_norm _ _ _ _ _ _ hp0 hf.ne]
  apply Real.rpow_le_rpow (by positivity) _ (by positivity)
  refine (measureReal_mono hs (measure_union_ne_top
    (by rw [Real.volume_Ico]; finiteness) (by rw [Real.volume_Ico]; finiteness))).trans ?_
  refine (measureReal_union_le _ _).trans ?_
  rw [Real.volume_real_Ico, Real.volume_real_Ico, max_eq_left (by linarith),
    max_eq_left (by linarith)]
  linarith

theorem bump (hf : p < ∞) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) (s : Finset ℝ) :
    ∃ w : L ℝ p, ‖w‖ = δ ∧ (∀ᵐ x, 0 ≤ w x) ∧
      ∀ a ∈ s, ‖shift a w - w‖ ≤ η := by
  obtain ⟨m, hm⟩ := s.finite_toSet.isBounded.exists_norm_le
  let M := max m 0
  have hM : 0 ≤ M := le_max_right _ _
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hr := ENNReal.toReal_pos hp0 hf.ne
  let r := 1 / p.toReal
  have hr' : 0 < r := by unfold r; positivity
  obtain ⟨t, ht, hpow⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((tendsto_rpow_atTop hr').eventually (eventually_ge_atTop (δ * (4*M)^r / η)))).exists
  have ht' : 0 < t ^ r := Real.rpow_pos_of_pos ht _
  have he : ‖segment p 0 t‖ = t ^ r := by
    unfold segment
    rw [indicator_norm _ _ _ hp0 hf.ne, Real.volume_real_Ico]
    simp [r, ht.le]
  let w := segment p 0 t
  refine ⟨(δ / t ^ r) • w, ?_, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), show ‖w‖ = _ from he,
      div_mul_cancel₀ _ ht'.ne']
  · have hw : (w : ℝ → ℝ) =ᵐ[volume] (Ico (0:ℝ) (0+t)).indicator (fun _ => 1) :=
      indicatorConstLp_coeFn
    filter_upwards [hw, Lp.coeFn_smul (δ / t ^ r) w] with x hx h
    rw [h, Pi.smul_apply, hx, smul_eq_mul]
    by_cases h : x ∈ Ico (0:ℝ) (0+t)
    · rw [indicator_of_mem h]; positivity
    · rw [indicator_of_notMem h, mul_zero]
  · intro a ha
    have ha' : |a| ≤ M := (hm a ha).trans (le_max_left _ _)
    rw [map_smul, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    refine (mul_le_mul_of_nonneg_left (shift_segment_bound hf hM t a ha') (by positivity :
      0 ≤ δ / t ^ r)).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ ht']
    simpa [r, mul_comm] using (div_le_iff₀ hη).mp hpow

end SCSUpdate.Fixed
