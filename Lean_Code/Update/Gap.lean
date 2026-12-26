module

public import Lean_Code.Update.GapWeights
public import Lean_Code.Update.Dual
public import Lean_Code.Update.Selection

@[expose] public section

/-!
# An interval of excluded integrability exponents

If a generator were integrable to a power in the window from GapWeights,
separation would give summable pointwise weights at almost every point.
The dyadic estimate would then bound evaluation of basis expansions there.
Testing on a countable family of grids of shrinking intervals rules this out.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Filter StructuredBases
open scoped ENNReal Topology

namespace SCSUpdate
variable {𝕜 : Type} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

namespace Gap

variable (b : B 𝕜 p)

/-- A bound on pointwise absolute sums valid for every input and finite set. -/
def Evaluation (y D : ℝ) : Prop :=
  ∀ (x : L 𝕜 p) (s : Finset ℕ), ∑ i ∈ s, ‖b.coord i x‖ * ‖b i y‖ ≤ D * ‖x‖

/-- The exceptional set can depend on x. Only countably many inputs will be used. -/
theorem evaluation_ae (x : L 𝕜 p) :
    ∀ᵐ y, ∀ D : ℝ, Evaluation b y D → ‖x y‖ ≤ D * ‖x‖ := by
  obtain ⟨ns, -, hae⟩ := (tendstoInMeasure_of_tendsto_Lp (b.tendsto_proj x)).exists_seq_tendsto_ae
  have he (n : ℕ) : ∀ᵐ y, b.proj n x y =
      ∑ i ∈ Finset.range n, b.coord i x • b i y := by
    rw [SchauderBasis.proj_apply]
    filter_upwards [Lp.coeFn_fun_finsetSum (Finset.range n) (fun i => b.coord i x • b i),
      ae_all_iff.mpr (fun i => Lp.coeFn_smul (b.coord i x) (b i))] with y hsum hsm
    rw [hsum]
    exact Finset.sum_congr rfl fun i _ => hsm i
  filter_upwards [hae, ae_all_iff.mpr he] with y hy hy' D hD
  apply le_of_tendsto hy.norm
  refine Eventually.of_forall fun j => ?_
  rw [hy']
  refine (norm_sum_le _ _).trans ?_
  simpa only [norm_smul] using hD x (Finset.range (ns j))

/-- Use one countable grid for each length d. -/
theorem indicator_lower (hf : p < ∞) {d : ℝ} (hd : 0 < d) :
    ∀ᵐ y, ∀ D : ℝ, Evaluation b y D → 1 ≤ D * d ^ (1 / p.toReal) := by
  apply ae_from_cells (mul_pos (by norm_num : (0 : ℝ) < 2) hd)
  intro a
  rw [show 2 * d / 2 = d by ring]
  let I := Set.Ico a (a + d)
  have hm : MeasurableSet I := measurableSet_Ico
  have hfin : volume I ≠ ∞ := by simp [I]
  let x := indicatorConstLp p hm hfin (1 : 𝕜)
  have hx : (x : ℝ → 𝕜) =ᵐ[volume] I.indicator (fun _ => 1) := indicatorConstLp_coeFn
  have hn : ‖x‖ = d ^ (1 / p.toReal) := by
    rw [PositiveBiorthogonal.indicator_norm I hm hfin
      (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hf.ne]
    simp [I, Real.volume_real_Ico, hd.le]
  filter_upwards [ae_restrict_mem hm, ae_restrict_of_ae hx,
    ae_restrict_of_ae (evaluation_ae b x)] with y hy hy' hu D hD
  change y ∈ I at hy
  simpa only [hy', Set.indicator_of_mem hy, norm_one, hn] using hu D hD

theorem ae_no_evaluation (hf : p < ∞) : ∀ᵐ y, ∀ D : ℝ, ¬ Evaluation b y D := by
  let d (n : ℕ) := 1 / ((n : ℝ) + 1)
  have hd (n : ℕ) : 0 < d n := by unfold d; positivity
  filter_upwards [ae_all_iff.mpr (fun n => indicator_lower b hf (hd n))] with y hy D hD
  have hd0 : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hr : 0 < 1 / p.toReal :=
    one_div_pos.mpr (ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hf.ne)
  have hlim := (hd0.rpow_const (Or.inr hr.le)).const_mul D
  rw [Real.zero_rpow hr.ne', mul_zero] at hlim
  exact zero_lt_one.not_ge (ge_of_tendsto hlim (Eventually.of_forall fun n => hy n D hD))

end Gap

/-- Separation controls the basis vectors pointwise at any second exponent
to which the original generator is integrable. -/
theorem Shifts.summable_ae_of_memLp {g : ℝ → 𝕜} {a : ℕ → ℝ} {b : B 𝕜 p}
    (h : Shifts b g a) (hf : p < ∞) {r : ℝ} (hr : 1 < r) (hg : MemLp g (.ofReal r)) :
    ∀ᵐ y, Summable (fun i => ‖b i y‖ ^ r) := by
  have hr' := ENNReal.one_lt_ofReal.mpr hr
  let : Fact (1 ≤ ENNReal.ofReal r) := ⟨hr'.le⟩
  let v := hg.toLp g
  have he (i : ℕ) : ∀ᵐ y, b i y = v (y - a i) :=
    (h i).trans ((measurePreserving_sub_right volume (a i)).quasiMeasurePreserving.ae_eq_comp
      hg.coeFn_toLp.symm)
  filter_upwards [(h.separated hf).ae_finite (zero_lt_one.trans hr') ENNReal.ofReal_lt_top v,
    ae_all_iff.mpr he] with y hy hy'
  rw [ENNReal.toReal_ofReal (zero_lt_one.trans hr).le] at hy
  simp only [hy']
  exact (powerSum_lt_top (fun _ => norm_nonneg _) _).mp hy

theorem Shifts.excluded_window {g : ℝ → 𝕜} {a : ℕ → ℝ} {b : B 𝕜 p}
    (h : Shifts b g a) (hp : 1 < p) (hf : p < ∞) :
    ∃ t : ℝ, 1 < t ∧ ∀ r : ℝ, 1 < r → r ≤ t → ¬ MemLp g (.ofReal r) := by
  have heq : ∀ i, ‖b i‖ = ‖b 0‖ := by
    have hv := (ShowcaseProofs.isTranslateBasis_iff (g := h.memLp.toLp g)).mp
      (h.congr h.memLp.coeFn_toLp.symm)
    intro i
    rw [hv i, hv 0, ShowcaseProofs.norm_translate, ShowcaseProofs.norm_translate]
  obtain ⟨C, R, hC, hR, hR2, hdyadic⟩ := Gap.dyadic_bound b hp hf heq
  obtain ⟨U, t, hRU, ht, hu⟩ := Gap.exponent_window hR hR2
  refine ⟨t, ht, ?_⟩
  intro r hr hrt hg
  obtain ⟨y, hy, hno⟩ := ((h.summable_ae_of_memLp hf hr hg).and (Gap.ae_no_evaluation b hf)).exists
  obtain ⟨D, -, hD⟩ := hdyadic.weighted hC hR hRU hr (hu r hrt) (fun _ => norm_nonneg _) hy
  exact hno D hD

theorem exponentGap : ExponentGap := by
  rintro g p ⟨hp, _, b, a, h⟩
  obtain ⟨t, ht, hbad⟩ := h.excluded_window (ENNReal.one_lt_ofReal.mpr hp) ENNReal.ofReal_lt_top
  exact ⟨t, ht, fun r hr => le_of_not_gt fun hrt => hbad r hr.1 hrt.le hr.2⟩

end SCSUpdate
