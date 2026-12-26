module

public import Lean_Code.Update.Family
public import Lean_Code.Update.Semantics
public import Lean_Code.Update.Integration
public import Lean_Code.Basis.Perturbation

@[expose] public section

/-! Selection and discharge of 1.3 and 1.5. The analytic input asks only for
finite families at the exponents of a ray. -/
noncomputable section
open MeasureTheory Filter StructuredBases ShowcaseProofs
open scoped ENNReal Topology
namespace SCSUpdate
variable {𝕜 : Type} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The basis and gap part of draft Lemma 5.5. The displacement bound can be
specified independently at each index, in particular by 2⁻ⁿ. -/
theorem move_shifts (hf : p < ∞) {b : B 𝕜 p} {g : ℝ → 𝕜} {a : ℕ → ℝ}
    (hb : Shifts b g a) (D : ℕ → Set ℝ) (hd : ∀ i, Dense (D i))
    (δ : ℕ → ℝ) (hδ : ∀ i, 0 < δ i) :
    ∃ a' : ℕ → ℝ, (∀ i, a' i ∈ D i ∧ |a' i - a i| < δ i) ∧
      (Gaps a → Gaps a') ∧ ∃ b' : B 𝕜 p, Shifts b' g a' := by
  let v := hb.memLp.toLp g
  have he : (v : ℝ → 𝕜) =ᵐ[volume] g := hb.memLp.coeFn_toLp
  have hv : ∀ i, b i = ShowcaseProofs.translate (a i) v := isTranslateBasis_iff.mp (hb.congr he.symm)
  have heq (i : ℕ) : ‖b i‖ = ‖v‖ := by rw [hv, norm_translate]
  have hc : 0 < ‖v‖ := by rw [← heq 0]; exact norm_pos_iff.mpr (basis_ne_zero b 0)
  have hK : 0 < K b := lt_of_lt_of_le zero_lt_one (one_le_nnnormProjBound b)
  let d := ‖v‖ / (2 * K b)
  have hdpos : 0 < d := by unfold d; positivity
  let e (i : ℕ) := d / 2 / 2 / 2 ^ i
  have hsum : HasSum e (d/2) := hasSum_geometric_two' (d/2)
  have step (i : ℕ) : ∃ t ∈ D i, |t - a i| < min (δ i) 1 ∧ ‖ShowcaseProofs.translate t v - b i‖ < e i := by
    have ep : 0 < e i := by unfold e; positivity
    obtain ⟨r, hr, hcont⟩ := Metric.continuousAt_iff.mp
      (show ContinuousAt (fun t => ShowcaseProofs.translate t v) (a i) from (continuous_translate hf.ne v).continuousAt) (e i) ep
    obtain ⟨t, hclose, ht⟩ := Metric.dense_iff.mp (hd i) (a i)
      (min r (min (δ i) 1)) (lt_min hr (lt_min (hδ i) one_pos))
    rw [Metric.mem_ball] at hclose
    obtain ⟨htr, htδ⟩ := lt_min_iff.mp hclose
    refine ⟨t, ht, by rwa [← Real.dist_eq], ?_⟩
    rw [hv, ← dist_eq_norm]
    exact hcont htr
  choose a' hD hclose hedge using step
  have hs : Summable (fun i => ‖ShowcaseProofs.translate (a' i) v - b i‖) :=
    hsum.summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => (hedge i).le)
  have hlt : ∑' i, ‖ShowcaseProofs.translate (a' i) v - b i‖ < d :=
    (hs.tsum_le_tsum (fun i => (hedge i).le) hsum.summable).trans_lt
      (hsum.tsum_eq.trans_lt (half_lt_self hdpos))
  obtain ⟨b', hb', -⟩ := exists_schauderBasis_of_summable_perturbation b hc
    (fun i => (heq i).ge) (fun i => (K_le_iff b (K b)).mp le_rfl i)
    (fun i => ShowcaseProofs.translate (a' i) v) hs hlt
  refine ⟨a', fun i => ⟨hD i, (lt_min_iff.mp (hclose i)).1⟩,
    fun h => h.of_bounded_edit 1 (fun i => (lt_min_iff.mp (hclose i)).2.le), b', ?_⟩
  intro i
  rw [hb']
  exact translate_ae_congr _ _ he

def HasSupply (v : L ℝ p) : Prop :=
  v ≠ 0 ∧ ∃ C : ℝ, 2 ≤ C ∧ Supply v Set.univ C false

def EveryAssembly : Prop :=
  ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], 1 < p → p < ∞ → ∀ g : L ℝ p, g ≠ 0 →
    ∀ S C, 2 ≤ C → Supply g S C false →
      ∃ a : ℕ → ℝ, (∀ n, a n ∈ S) ∧ Gaps a ∧ Both p g a

theorem HasSupply.realize (A : EveryAssembly) (hp : 1 < p) (hf : p < ∞)
    {v : L ℝ p} (h : HasSupply v) : ∃ a, Gaps a ∧ Both p v a := by
  obtain ⟨hv, C, hC, hS⟩ := h
  obtain ⟨a, -, ha, hb⟩ := A p hp hf v hv Set.univ C hC hS
  exact ⟨a, ha, hb⟩

/-- Selection on a ray. The negative integrability tests and positive finite tests
must all be met by the same g. There is no global basis in this premise. -/
def SelectedRay (D : Set ℝ) : Prop :=
  ∃ (F : ℂ → ℂ) (g : ℝ → ℝ), EntireOnReal F g ∧ Tendsto g (cocompact ℝ) (𝓝 0) ∧
    Integrability (fun x => (g x : ℂ)) ⊆ D ∧
    ∀ r ∈ D, 1 < r ∧ ∃ (_ : Fact (1 ≤ ENNReal.ofReal r)) (v : L ℝ (.ofReal r)),
      v =ᵐ[volume] g ∧ HasSupply v

def RaySelection : Prop :=
  ∀ s : ℝ, 1 < s → SelectedRay (Set.Ici s) ∧ SelectedRay (Set.Ioi s)

def ExponentGap : Prop :=
  ∀ (g : ℝ → ℂ) (r : ℝ), r ∈ Spectrum g →
    ∃ t : ℝ, 1 < t ∧ ∀ u ∈ Integrability g, t ≤ u

theorem exactRay_of_selection (A : EveryAssembly) {D : Set ℝ} (h : SelectedRay D) :
    ExactRay D := by
  obtain ⟨F, g, hg, hd, he, hs⟩ := h
  let w := fun x => (g x : ℂ)
  have rat (r : ℝ) (hr : r ∈ D) :
      ∃ a, RationalShifts a ∧ Gaps a ∧ Generates w r a := by
    obtain ⟨hr1, i, v, hv, hS⟩ := hs r hr
    obtain ⟨a, ha, -, b, hb⟩ := hS.realize A (ENNReal.one_lt_ofReal.mpr hr1) ENNReal.ofReal_lt_top
    have hc : Shifts b w a := hb.congr (hv.mono fun _ eq => congrArg Complex.ofReal eq)
    obtain ⟨a', hD, hgaps, b', hb'⟩ := move_shifts ENNReal.ofReal_lt_top hc
      (fun _ => Set.range fun q : ℚ => (q : ℝ)) (fun _ => Rat.denseRange_cast)
      (fun _ => 1) (fun _ => one_pos)
    refine ⟨a', ?_, hgaps ha, i, b', hb'⟩
    intro n
    obtain ⟨q, hq⟩ := (hD n).1
    exact ⟨q, hq.symm⟩
  have sb : D ⊆ Spectrum w := by
    intro r hr
    obtain ⟨a, -, -, ha⟩ := rat r hr
    exact ⟨(hs r hr).1, a, ha⟩
  exact ⟨F, g, hg, hd, Set.Subset.antisymm ((spectrum_subset w).trans he) sb,
    Set.Subset.antisymm he (sb.trans (spectrum_subset w)), rat⟩

theorem common_generator_of (A : EveryAssembly) (S : RaySelection) (gap : ExponentGap) :
    Goal.common_generator := by
  have rays (s : ℝ) (hs : 1 < s) : ExactRay (Set.Ici s) ∧ ExactRay (Set.Ioi s) :=
    ⟨exactRay_of_selection A (S s hs).1, exactRay_of_selection A (S s hs).2⟩
  refine ⟨?_, rays⟩
  intro P hP sub
  constructor
  · rintro ⟨g, -, h⟩
    obtain ⟨r, hr⟩ := hP
    obtain ⟨t, ht, low⟩ := gap g r (h hr)
    exact ht.trans_le (le_csInf ⟨r, hr⟩ (fun u hu => low u (spectrum_subset g (h hu))))
  · intro h
    obtain ⟨F, g, hF, -, hSpec, -, -⟩ := (rays (sInf P) h).1
    have hm : Measurable (fun x : ℝ => (g x : ℂ)) := by
      have he : (fun x : ℝ => (g x : ℂ)) = F ∘ Complex.ofReal := funext fun x => (hF.2 x).1.symm
      rw [he]
      exact hF.1.continuous.measurable.comp Complex.measurable_ofReal
    refine ⟨_, hm.aemeasurable, ?_⟩
    rw [hSpec]
    exact fun r hr => csInf_le (show BddBelow P from ⟨1, fun _ hx => (Set.mem_Ioi.mp (sub hx)).le⟩) hr

/-- For 1.3 only the closed-ray branch of 1.5 is needed. -/
theorem translate_basis_of_rays (rays : ∀ s : ℝ, 1 < s → ExactRay (Set.Ici s)) :
    Goal.translate_basis := by
  intro p i hp hf
  have hr : 1 < p.toReal := by simpa using (ENNReal.toReal_lt_toReal (by simp) hf.ne).mpr hp
  obtain ⟨F, g, hg, -, -, -, ha⟩ := rays p.toReal hr
  obtain ⟨a, -, gap, hb⟩ := ha p.toReal (Set.mem_Ici.mpr le_rfl)
  unfold Generates at hb
  rw [ENNReal.ofReal_toReal hf.ne] at hb
  obtain ⟨j, b, hc⟩ := hb
  obtain ⟨b', h', -⟩ := exists_real_translate_basis g a b hc
  have hr' : Shifts b' g a := h'
  exact ⟨F, g, a, hg, hr'.memLp, gap, ⟨b', hr'⟩, b, hc⟩

theorem translate_basis_of (A : EveryAssembly) (S : RaySelection) : Goal.translate_basis :=
  translate_basis_of_rays fun s hs => exactRay_of_selection A (S s hs).1

end SCSUpdate
