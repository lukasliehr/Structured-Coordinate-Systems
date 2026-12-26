module

public import Lean_Code.Update.Semantics
public import Lean_Code.ShowcaseProofs.A.LocalMass

@[expose] public section

/-! No integer subfamily can be a translate basis in the range [1,2].
Two half-cell integrals give an alternating bilinear test. -/
noncomputable section
open MeasureTheory Filter Set ShowcaseProofs
open scoped ENNReal Topology Function
namespace SCSUpdate.Integer
variable {𝕜 : Type} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

def cell (t : ℝ) (i : ℤ) : Set ℝ := Ico (i + t) (i + t + 1/2)

theorem disjoint (t : ℝ) {i j : ℤ} (h : i ≠ j) : Disjoint (cell t i) (cell t j) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  simp only [cell, Set.mem_Ico] at hx hy
  rcases lt_or_gt_of_ne h with h | h
  · have hh : (i : ℝ) + 1 ≤ j := by exact_mod_cast (show i + 1 ≤ j by omega)
    linarith
  · have hh : (j : ℝ) + 1 ≤ i := by exact_mod_cast (show j + 1 ≤ i by omega)
    linarith

theorem halves (i j : ℤ) : Disjoint (cell 0 i) (cell (1/2) j) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  simp only [cell, Set.mem_Ico] at hx hy
  rcases le_or_gt i j with h | h
  · have hh : (i : ℝ) ≤ j := by exact_mod_cast h
    linarith
  · have hh : (j : ℝ) + 1 ≤ i := by exact_mod_cast (show j + 1 ≤ i by omega)
    linarith

def moment (t : ℝ) (f : L 𝕜 p) (i : ℤ) : 𝕜 := ∫ x in cell t i, f x

theorem integrable (t : ℝ) (f : L 𝕜 p) (i : ℤ) : IntegrableOn f (cell t i) volume :=
  ((Lp.memLp f).locallyIntegrable (Fact.out : 1 ≤ p)).integrableOn_isCompact
    isCompact_Icc |>.mono_set Ico_subset_Icc_self

theorem moment_bound (hf : p ≠ ∞) (t : ℝ) (f : L 𝕜 p) (i : ℤ) :
    ‖moment t f i‖ ≤ ‖restrictLp (cell t i) f‖ := by
  have hp := Fact.out (p := 1 ≤ p)
  have h1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hf hp
  have hm : volume.restrict (cell t i) univ ≤ 1 := by
    rw [Measure.restrict_apply_univ, cell, Real.volume_Ico, ENNReal.ofReal_le_one]
    linarith
  have hle : ‖moment t f i‖ₑ ≤ ‖restrictLp (cell t i) f‖ₑ := by
    rw [Lp.enorm_def, eLpNorm_congr_ae (restrictLp_ae _ _)]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    rw [← eLpNorm_one_eq_lintegral_enorm (Lp.aestronglyMeasurable f).restrict]
    refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp (Lp.aestronglyMeasurable f).restrict).trans ?_
    have he : 0 ≤ 1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal := by
      simpa using sub_nonneg.mpr (one_div_le_one_div_of_le zero_lt_one h1)
    simpa only [mul_one] using mul_le_mul_right (ENNReal.rpow_le_one hm he)
      (eLpNorm f p (volume.restrict (cell t i)))
  simpa only [toReal_enorm] using ENNReal.toReal_mono (by simp) hle

theorem sum_bound (hp : p ≤ 2) (t : ℝ) (f : L 𝕜 p) (s : Finset ℤ) :
    ∑ i ∈ s, ‖moment t f i‖ ^ (2 : ℝ≥0∞).toReal ≤ ‖f‖ ^ (2 : ℝ≥0∞).toReal := by
  have hpf : p ≠ ∞ := (hp.trans_lt (by simp)).ne
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  let r := p.toReal
  have hr : r ≤ 2 := by simpa [r] using ENNReal.toReal_mono (by simp) hp
  have hsum : ∑ i ∈ s, ‖restrictLp (cell t i) f‖ ^ r ≤ ‖f‖ ^ r := by
    rw [← Finset.sum_attach s (fun i => ‖restrictLp (cell t i) f‖ ^ r)]
    simpa only [Finset.univ_eq_attach] using
      sum_restrictLp_rpow_le (fun i : s => cell t i.val) (fun _ => measurableSet_Ico)
        (fun _ _ hij => disjoint t (fun h => hij (Subtype.ext h))) hp0 hpf f
  have split (a : ℝ) (ha : 0 ≤ a) : a ^ (2 : ℝ) = a ^ r * a ^ ((2 : ℝ) - r) := by
    rw [← Real.rpow_add' ha (by linarith : r + (2 - r) ≠ 0), add_sub_cancel]
  rw [ENNReal.toReal_ofNat, split ‖f‖ (norm_nonneg _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hsum (by positivity : 0 ≤ ‖f‖ ^ ((2 : ℝ) - r)))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [split _ (norm_nonneg _)]
  exact mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) (moment_bound hpf t f i)
    ENNReal.toReal_nonneg)
    (Real.rpow_le_rpow (norm_nonneg _) ((moment_bound hpf t f i).trans (norm_restrictLp_le _ _))
      (sub_nonneg.mpr hr)) (by positivity) (by positivity)

abbrev Seq (𝕜 : Type) [RCLike 𝕜] := lp (fun _ : ℤ => 𝕜) 2

def readCells (hp : p ≤ 2) (t : ℝ) : L 𝕜 p →L[𝕜] Seq 𝕜 := by
  let T : L 𝕜 p →ₗ[𝕜] Seq 𝕜 :=
    { toFun := fun f => ⟨moment t f, memℓp_gen (summable_of_sum_le
        (fun _ => Real.rpow_nonneg (norm_nonneg _) _) (sum_bound hp t f))⟩
      map_add' := by
        intro f g
        apply lp.ext
        funext i
        change moment t (f + g) i = moment t f i + moment t g i
        exact (integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_add f g))).trans
          (integral_add (integrable t f i) (integrable t g i))
      map_smul' := by
        intro c f
        apply lp.ext
        funext i
        change moment t (c • f) i = c • moment t f i
        exact (integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_smul c f))).trans
          (integral_smul c f) }
  exact T.mkContinuous 1 fun f => by
    rw [one_mul]
    exact lp.norm_le_of_forall_sum_le (by norm_num) (norm_nonneg _) (sum_bound hp t f)

omit [Fact (1 ≤ p)] in
theorem moment_shift (t : ℝ) (f : L 𝕜 p) (g : ℝ → 𝕜) (m i : ℤ)
    (h : f =ᵐ[volume] fun x => g (x - (m : ℝ))) :
    moment t f i = ∫ y in cell t (i - m), g y := by
  have hpre : (fun x : ℝ => x - (m : ℝ)) ⁻¹' cell t (i - m) = cell t i := by
    ext x
    simp only [mem_preimage, cell, mem_Ico, Int.cast_sub]
    constructor <;> intro hx <;> constructor <;> linarith
  have hmp := (measurePreserving_sub_right volume (m : ℝ)).restrict_preimage
    (show MeasurableSet (cell t (i-m)) from measurableSet_Ico)
  rw [hpre] at hmp
  exact (integral_congr_ae (ae_restrict_of_ae h)).trans
    (hmp.integral_comp (Homeomorph.subRight (m : ℝ)).measurableEmbedding g)

def flip (u : Seq 𝕜) : Seq 𝕜 :=
  ⟨fun i => u (-i), (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr
    ((Equiv.summable_iff (Equiv.neg ℤ)).mpr ((lp.memℓp u).summable (by norm_num)))⟩

def dot : Seq 𝕜 →L[𝕜] Seq 𝕜 →L[𝕜] 𝕜 :=
  lp.dualPairing 2 2 (fun _ : ℤ => ContinuousLinearMap.mul 𝕜 𝕜)
    (K := 1) (fun _ => ContinuousLinearMap.opNorm_mul_le 𝕜 𝕜)

def pairing (hp : p ≤ 2) (t s : ℝ) (g : L 𝕜 p) : L 𝕜 p →L[𝕜] 𝕜 :=
  (dot.flip (flip (readCells hp s g))).comp (readCells hp t)

theorem pairing_apply (hp : p ≤ 2) (t s : ℝ) (g f : L 𝕜 p) :
    pairing hp t s g f = ∑' i : ℤ, moment t f i * moment s g (-i) := rfl

theorem on_translate (hp : p ≤ 2) (t s : ℝ) (g f : L 𝕜 p) (m : ℤ)
    (h : f =ᵐ[volume] fun x => g (x - (m : ℝ))) :
    pairing hp t s g f = pairing hp s t g f := by
  rw [pairing_apply, pairing_apply, ← (Equiv.subLeft m).tsum_eq
    (fun i : ℤ => moment s f i * moment t g (-i))]
  refine tsum_congr fun i => ?_
  have h1 (t : ℝ) (i : ℤ) : moment t f i = moment t g (i-m) := moment_shift t f g m i h
  change _ = moment s f (m-i) * moment t g (-(m-i))
  rw [h1, h1, show m-i-m = -i by ring, neg_sub, mul_comm]

def atom (𝕜 : Type) [RCLike 𝕜] (p : ℝ≥0∞) (t : ℝ) (i : ℤ) : L 𝕜 p :=
  indicatorConstLp p (show MeasurableSet (cell t i) from measurableSet_Ico)
    (by rw [cell, Real.volume_Ico]; exact ENNReal.ofReal_ne_top) 1

omit [Fact (1 ≤ p)] in
theorem moment_atom (t s : ℝ) (i j : ℤ) :
    moment t (atom 𝕜 p s j) i = volume.real (cell t i ∩ cell s j) • (1 : 𝕜) := by
  unfold moment atom
  rw [integral_congr_ae (ae_restrict_of_ae indicatorConstLp_coeFn),
    setIntegral_indicator (show MeasurableSet (cell s j) from measurableSet_Ico), setIntegral_const]

omit [Fact (1 ≤ p)] in
theorem atom_same (t : ℝ) (i : ℤ) :
    moment t (atom 𝕜 p t i) i ≠ 0 := by
  rw [moment_atom, inter_self, cell, Real.volume_real_Ico]
  apply smul_ne_zero _ one_ne_zero
  have he : (i : ℝ) + t + 1/2 - (i + t) = 1/2 := by ring
  rw [he]
  norm_num

omit [Fact (1 ≤ p)] in
theorem atom_off (t s : ℝ) (i j : ℤ) (h : Disjoint (cell t i) (cell s j)) :
    moment t (atom 𝕜 p s j) i = 0 := by
  rw [moment_atom, disjoint_iff_inter_eq_empty.mp h]
  simp

/-- A continuous linear functional vanishing on a basis is zero. -/
theorem annihilates (b : B 𝕜 p) (φ : L 𝕜 p →L[𝕜] 𝕜) (h : ∀ n, φ (b n) = 0)
    (x : L 𝕜 p) : φ x = 0 := by
  have ht := (φ.continuous.tendsto x).comp (StructuredBases.tendsto_expansion b x)
  simp only [Function.comp_def, map_sum, map_smul, h, smul_zero, Finset.sum_const_zero] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

theorem no_integer_basis (hp : p ≤ 2) (g : L 𝕜 p) (a : ℕ → ℤ)
    (b : B 𝕜 p) (h : Shifts b g (fun n => (a n : ℝ))) : False := by
  let t : ℝ := 0
  let s : ℝ := 1/2
  have ident (f : L 𝕜 p) : pairing hp t s g f = pairing hp s t g f := by
    exact sub_eq_zero.mp (annihilates b (pairing hp t s g - pairing hp s t g)
      (fun n => sub_eq_zero.mpr (on_translate hp t s g (b n) (a n) (h n))) f)
  have hg (j : ℤ) : moment s g (-j) = 0 := by
    have H := ident (atom 𝕜 p t j)
    rw [pairing_apply, pairing_apply] at H
    have hoff (i : ℤ) : moment s (atom 𝕜 p t j) i = 0 := atom_off _ _ _ _ (halves j i).symm
    simp only [hoff, zero_mul, tsum_zero] at H
    rw [tsum_eq_single j (fun i hne => by
      rw [atom_off t t i j (disjoint t hne), zero_mul])] at H
    exact (mul_eq_zero.mp H).resolve_left (atom_same _ _)
  let φ : L 𝕜 p →L[𝕜] 𝕜 := (lp.evalCLM 𝕜 (fun _ : ℤ => 𝕜) 2 0).comp (readCells hp s)
  have hz (n : ℕ) : φ (b n) = 0 := by
    change moment s (b n) 0 = 0
    rw [moment_shift s (b n) g (a n) 0 (h n), zero_sub]
    exact hg _
  exact atom_same s 0 (annihilates b φ hz (atom 𝕜 p s 0))

theorem failure (𝕜 : Type) [RCLike 𝕜] (hp : p ≤ 2) : ¬ EveryUnbounded 𝕜 p := by
  intro h
  have unbounded : ¬ Bornology.IsBounded (Set.range fun k : ℤ => (k : ℝ)) := by
    intro hb
    obtain ⟨C, hC⟩ := hb.exists_norm_le
    obtain ⟨k, hk⟩ := exists_int_gt C
    exact hk.not_ge ((le_abs_self _).trans (hC k ⟨k, rfl⟩))
  obtain ⟨g, a, b, hg, ha, hb⟩ := h _ unbounded
  choose z hz using ha
  apply no_integer_basis hp (hg.toLp g) z b
  intro n
  change b n =ᵐ[volume] fun x => hg.toLp g (x - (z n : ℝ))
  rw [show (z n : ℝ) = a n from hz n]
  exact (hb.congr hg.coeFn_toLp.symm) n

end SCSUpdate.Integer
