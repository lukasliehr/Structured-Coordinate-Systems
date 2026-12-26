module

public import Lean_Code.ShowcaseProofs.Basic

@[expose] public section

/-! Separation of a quasi-greedy translate basis and summability of its local masses. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology Function

namespace ShowcaseProofs

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Restriction of an Lᵖ class to the restricted Lebesgue measure. -/
def restrictLp (I : Set ℝ) :
    LebesgueLp 𝕜 p →ₗ[𝕜] Lp 𝕜 p ((volume : Measure ℝ).restrict I) where
  toFun f := ((Lp.memLp f).restrict I).toLp f
  map_add' f g := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (f + g)).restrict I),
      Lp.coeFn_add (((Lp.memLp f).restrict I).toLp f) (((Lp.memLp g).restrict I).toLp g),
      MemLp.coeFn_toLp ((Lp.memLp f).restrict I), MemLp.coeFn_toLp ((Lp.memLp g).restrict I),
      ae_restrict_of_ae (Lp.coeFn_add f g)] with x hsum hadd hf hg hfg
    rw [hsum, hadd, Pi.add_apply, hf, hg, hfg]
    rfl
  map_smul' a f := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (a • f)).restrict I),
      Lp.coeFn_smul a (((Lp.memLp f).restrict I).toLp f),
      MemLp.coeFn_toLp ((Lp.memLp f).restrict I), ae_restrict_of_ae (Lp.coeFn_smul a f)]
      with x hsum ha hf haf
    simp only [RingHom.id_apply]
    rw [hsum, ha, Pi.smul_apply, hf, haf]
    rfl

omit [Fact (1 ≤ p)] in
theorem restrictLp_ae (I : Set ℝ) (f : LebesgueLp 𝕜 p) :
    restrictLp I f =ᵐ[(volume : Measure ℝ).restrict I] f :=
  MemLp.coeFn_toLp ((Lp.memLp f).restrict I)

omit [Fact (1 ≤ p)] in
theorem norm_restrictLp_le (I : Set ℝ) (f : LebesgueLp 𝕜 p) :
    ‖restrictLp I f‖ ≤ ‖f‖ := by
  rw [Lp.norm_def, eLpNorm_congr_ae (restrictLp_ae I f), Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.memLp f).ne (eLpNorm_restrict_le _ _ _ _)

omit [Fact (1 ≤ p)] in
theorem norm_restrictLp_translate (a : ℝ) (I : Set ℝ) (hI : MeasurableSet I)
    (g : LebesgueLp 𝕜 p) :
    ‖restrictLp ((fun x => x - a) ⁻¹' I) (translate a g)‖ = ‖restrictLp I g‖ := by
  let τ : ℝ → ℝ := fun x => x - a
  have hτ : MeasurePreserving τ (volume.restrict (τ ⁻¹' I)) (volume.restrict I) :=
    (measurePreserving_sub_right volume a).restrict_preimage hI
  have h := (restrictLp_ae (τ ⁻¹' I) (translate a g)).trans
    (ae_restrict_of_ae (translate_ae a g))
  have hr := hτ.quasiMeasurePreserving.ae_eq_comp (restrictLp_ae I g)
  have heq : restrictLp (τ ⁻¹' I) (translate a g) =
      Lp.compMeasurePreserving τ hτ (restrictLp I g) :=
    Lp.ext (h.trans (hr.symm.trans (Lp.coeFn_compMeasurePreserving _ hτ).symm))
  rw [heq, Lp.norm_compMeasurePreserving]

/-- The measure recording the pth-power mass of an Lᵖ vector. -/
def massMeasure (g : LebesgueLp 𝕜 p) : Measure ℝ :=
  volume.withDensity (fun x => ‖g x‖ₑ ^ p.toReal)

theorem massMeasure_apply (g : LebesgueLp 𝕜 p) (hp0 : p ≠ 0) (hpf : p ≠ ∞)
    {I : Set ℝ} (hI : MeasurableSet I) :
    massMeasure g I = ‖restrictLp I g‖ₑ ^ p.toReal := by
  rw [massMeasure, withDensity_apply _ hI, Lp.enorm_def,
    eLpNorm_congr_ae (restrictLp_ae I g), eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpf (Lp.memLp g).aestronglyMeasurable.restrict,
    ← ENNReal.rpow_mul]
  have hp := ENNReal.toReal_ne_zero.mpr ⟨hp0, hpf⟩
  rw [one_div_mul_cancel hp, ENNReal.rpow_one]

theorem massMeasure_ne_top (g : LebesgueLp 𝕜 p) (hp0 : p ≠ 0) (hpf : p ≠ ∞)
    (I : Set ℝ) : massMeasure g I ≠ ∞ := by
  refine ne_top_of_le_ne_top ?_ (measure_mono (subset_univ I))
  rw [massMeasure_apply g hp0 hpf MeasurableSet.univ]
  exact ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg (by simp)

theorem massMeasure_univ (g : LebesgueLp 𝕜 p) (hp0 : p ≠ 0) (hpf : p ≠ ∞) :
    massMeasure g univ = ‖g‖ₑ ^ p.toReal := by
  rw [massMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    Lp.enorm_def, eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpf (Lp.memLp g).aestronglyMeasurable, ← ENNReal.rpow_mul,
    one_div_mul_cancel (ENNReal.toReal_ne_zero.mpr ⟨hp0, hpf⟩), ENNReal.rpow_one]

theorem sum_restrictLp_rpow_le {ι : Type*} [Fintype ι] (I : ι → Set ℝ)
    (hI : ∀ i, MeasurableSet (I i)) (hdis : Pairwise (Disjoint on I))
    (hp0 : p ≠ 0) (hpf : p ≠ ∞) (g : LebesgueLp 𝕜 p) :
    ∑ i, ‖restrictLp (I i) g‖ ^ p.toReal ≤ ‖g‖ ^ p.toReal := by
  have hlo : (∑ i, massMeasure g (I i)) ≤ massMeasure g univ := by
    have h := measure_iUnion (μ := massMeasure g) hdis hI
    rw [tsum_fintype] at h
    rw [← h]
    exact measure_mono (subset_univ _)
  have h := ENNReal.toReal_mono (massMeasure_ne_top g hp0 hpf univ) hlo
  rw [ENNReal.toReal_sum (fun i _ => massMeasure_ne_top g hp0 hpf (I i)),
    massMeasure_univ g hp0 hpf, ← ENNReal.toReal_rpow, toReal_enorm] at h
  convert h using 1
  apply Finset.sum_congr rfl
  intro i _
  rw [massMeasure_apply g hp0 hpf (hI i), ← ENNReal.toReal_rpow, toReal_enorm]

theorem separatedShifts (hpf : p ≠ ∞) (g : LebesgueLp 𝕜 p) (lam : ℕ → ℝ)
    (b : SchauderBasis 𝕜 (LebesgueLp 𝕜 p)) (ht : IsTranslateBasis b g lam)
    (hq : IsQuasiGreedy b) : ∃ δ > 0, ∀ i j, i ≠ j → δ ≤ |lam i - lam j| := by
  obtain ⟨Q, hQ, hgreedy⟩ := hq
  have hQpos : 0 < Q := by linarith
  have hbt := isTranslateBasis_iff.mp ht
  have hnorm (n : ℕ) : ‖b n‖ = ‖g‖ := (congrArg norm (hbt n)).trans (norm_translate _ _)
  have hg : 0 < ‖g‖ := by
    rw [← hnorm 0]
    exact norm_pos_iff.mpr (StructuredBases.basis_ne_zero b 0)
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp
    (continuous_translate hpf g).continuousAt (‖g‖ / Q) (div_pos hg hQpos)
  refine ⟨δ, hδ, fun i j hij => le_of_not_gt ?_⟩
  intro hnear
  have hcoord (k : ℕ) :
      b.coord k (b i - b j) = (if k = i then 1 else 0) - (if k = j then 1 else 0) := by
    rw [map_sub, StructuredBases.coord_apply_basis, StructuredBases.coord_apply_basis]
  have hci : b.coord i (b i - b j) = 1 := by simp [hcoord, hij]
  have hsingle : IsGreedySet b (b i - b j) {i} := by
    intro k hk l hl
    have hk' : k = i := Finset.mem_singleton.mp hk
    have hl' : l ≠ i := fun h => hl (Finset.mem_singleton.mpr h)
    subst k
    rw [hci, norm_one, hcoord, ite_eq_right hl', zero_sub, norm_neg]
    split <;> simp
  have hlower := hgreedy _ _ hsingle
  rw [GeneralSchauderBasis.proj_apply, Finset.sum_singleton, hci, one_smul, hnorm] at hlower
  have hdist : ‖b i - b j‖ = dist (translate (lam i - lam j) g) g := by
    rw [← norm_translate (-lam j), translate_sub, hbt i, hbt j,
      translate_add, translate_add, neg_add_cancel, translate_zero, ← dist_eq_norm]
    rw [sub_eq_neg_add]
  have hsmall := hcont (show dist (lam i - lam j) 0 < δ by simpa [Real.dist_eq] using hnear)
  rw [translate_zero] at hsmall
  have := (lt_div_iff₀ hQpos).mp hsmall
  rw [hdist] at hlower
  linarith


theorem disjoint_shifted_intervals (lam : ℕ → ℝ) {δ : ℝ}
    (hsep : ∀ i j, i ≠ j → δ ≤ |lam i - lam j|) (a : ℝ) :
    Pairwise (Disjoint on fun n => Ico (a + lam n) (a + lam n + δ / 2)) := by
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  intro x hi hj
  have hi' := hi.1
  have hi'' := hi.2
  have hj' := hj.1
  have hj'' := hj.2
  have hδ := hsep i j hij
  rcases le_total (lam i) (lam j) with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hδ
    linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hδ
    linarith

theorem preimage_sub_Ico (a l u : ℝ) :
    (fun x : ℝ => x - a) ⁻¹' Ico l u = Ico (l + a) (u + a) := by
  ext x
  simp

theorem summable_localMass (hp0 : p ≠ 0) (hpf : p ≠ ∞)
    (g : LebesgueLp 𝕜 p) (lam : ℕ → ℝ) (b : SchauderBasis 𝕜 (LebesgueLp 𝕜 p))
    (ht : IsTranslateBasis b g lam) {δ : ℝ}
    (hsep : ∀ i j, i ≠ j → δ ≤ |lam i - lam j|) (a : ℝ) :
    Summable fun n => ‖restrictLp (Ico a (a + δ / 2)) (b n)‖ ^ p.toReal := by
  let I := Ico a (a + δ / 2)
  let J : ℕ → Set ℝ := fun n => Ico (a - lam n) (a - lam n + δ / 2)
  have hpre (n : ℕ) : (fun x : ℝ => x - lam n) ⁻¹' J n = I := by
    change (fun x : ℝ => x - lam n) ⁻¹' Ico (a - lam n) (a - lam n + δ / 2) = I
    rw [preimage_sub_Ico]
    unfold I
    congr 1 <;> ring
  have hmass (n : ℕ) : ‖restrictLp I (b n)‖ = ‖restrictLp (J n) g‖ := by
    rw [isTranslateBasis_iff.mp ht n, ← hpre n]
    exact norm_restrictLp_translate _ _ measurableSet_Ico _
  have hdis : Pairwise (Disjoint on J) := by
    have h := disjoint_shifted_intervals (fun n => -lam n) (δ := δ) (fun i j hij => by
      simpa only [neg_sub_neg, abs_sub_comm] using hsep i j hij) a
    simpa only [sub_eq_add_neg, J] using h
  have hsum : (∑' n, massMeasure g (J n)) ≠ ∞ := by
    rw [← measure_iUnion hdis (fun _ => measurableSet_Ico)]
    exact massMeasure_ne_top g hp0 hpf _
  change Summable fun n => ‖restrictLp I (b n)‖ ^ p.toReal
  convert ENNReal.summable_toReal hsum using 1
  ext n
  rw [hmass n, massMeasure_apply g hp0 hpf measurableSet_Ico, ← ENNReal.toReal_rpow,
    toReal_enorm]

theorem exists_pos_localMass (hp0 : p ≠ 0) (hpf : p ≠ ∞)
    (g : LebesgueLp 𝕜 p) (hg : g ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ a, 0 < ‖restrictLp (Ico a (a + δ / 2)) g‖ := by
  by_contra! h
  have hz (a : ℝ) : massMeasure g (Ico a (a + δ / 2)) = 0 := by
    rw [massMeasure_apply g hp0 hpf measurableSet_Ico]
    have hz' := norm_eq_zero.mp (le_antisymm (h a) (norm_nonneg _))
    rw [hz', enorm_zero, ENNReal.zero_rpow_of_pos (ENNReal.toReal_pos hp0 hpf)]
  have hcover := iUnion_Ico_zsmul (show 0 < δ / 2 by positivity)
  have hnull : massMeasure g univ = 0 := by
    rw [← hcover, measure_iUnion_null_iff]
    intro i
    simpa only [add_zsmul, one_zsmul] using hz (i • (δ / 2))
  rw [massMeasure_univ g hp0 hpf] at hnull
  apply hg
  apply enorm_eq_zero.mp
  by_contra hn
  exact (ne_of_gt (ENNReal.rpow_pos_of_nonneg (pos_of_ne_zero hn) ENNReal.toReal_nonneg)) hnull

end ShowcaseProofs
