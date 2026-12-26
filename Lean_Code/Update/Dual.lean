module

public import Lean_Code.Update.Projection
public import Lean_Code.Update.Integer
public import Lean_Code.PositiveBiorthogonal.PairingNorms

@[expose] public section

/-! Local-to-global arguments for Theorem 1.9. Only one local input about an
arbitrary represented basis is required below. -/
noncomputable section
open MeasureTheory Filter StructuredBases ShowcaseProofs
open PositiveBiorthogonal (pairing pairingCLM pairingCLM_apply representedFunctional
  representedFunctional_apply norm_representedFunctional norm_pairing_le)
open scoped ENNReal Topology Function ComplexOrder
namespace SCSUpdate
variable {𝕜 : Type} [RCLike 𝕜] {p q : ℝ≥0∞}
variable [Fact (1 ≤ p)]

theorem ae_from_cells {d : ℝ} (hd : 0 < d) {P : ℝ → Prop}
    (h : ∀ a : ℝ, ∀ᵐ x ∂volume.restrict (Set.Ico a (a + d/2)), P x) : ∀ᵐ x, P x := by
  let t := d / 2
  have ht : 0 < t := by unfold t; positivity
  have hall : ∀ᵐ x, ∀ k : ℤ, x ∈ Set.Ico (k*t) (k*t+t) → P x :=
    ae_all_iff.mpr fun k => (ae_restrict_iff' measurableSet_Ico).mp (h (k*t))
  filter_upwards [hall] with x hx
  exact hx ⌊x/t⌋ ⟨(le_div_iff₀ ht).mp (Int.floor_le _), by
    simpa only [add_mul, one_mul] using (div_lt_iff₀ ht).mp (Int.lt_floor_add_one (x/t))⟩

theorem Separated.ae_finite {a : ℕ → ℝ} (h : Separated a) (hp : 0 < p) (hf : p < ∞)
    (v : L 𝕜 p) : ∀ᵐ x, PowerSum p.toReal (fun n => ‖v (x - a n)‖) < ∞ := by
  obtain ⟨d, hd, sep⟩ := h
  apply ae_from_cells hd
  intro t
  let I := Set.Ico t (t+d/2)
  let J (n : ℕ) := Set.Ico (t-a n) (t-a n+d/2)
  have dis : Pairwise (Disjoint on J) := by
    have hh := disjoint_shifted_intervals (fun n => -a n) (δ := d) (fun i j hij => by
      simpa only [neg_sub_neg, abs_sub_comm] using sep i j hij) t
    simpa only [J, sub_eq_add_neg] using hh
  let f (n : ℕ) (x : ℝ) := ‖v (x - a n)‖ₑ ^ p.toReal
  have hm (n : ℕ) : Measurable (f n) := by
    have hv := (Lp.stronglyMeasurable v).comp_measurable (measurable_id.sub_const (a n))
    exact hv.enorm.pow_const _
  have bound (n : ℕ) : ∫⁻ x in I, f n x = massMeasure v (J n) := by
    have hpre : (fun x : ℝ => x-a n) ⁻¹' J n = I := by
      unfold J I
      rw [preimage_sub_Ico]
      congr 1 <;> ring
    have ht := (measurePreserving_sub_right volume (a n)).restrict_preimage
      (show MeasurableSet (J n) from measurableSet_Ico)
    rw [hpre] at ht
    rw [massMeasure, withDensity_apply _ (show MeasurableSet (J n) from measurableSet_Ico)]
    exact ht.lintegral_comp_emb (Homeomorph.subRight (a n)).measurableEmbedding
      (fun x => ‖v x‖ₑ ^ p.toReal)
  have ha : ∀ᵐ x ∂volume.restrict I, (∑' n, f n x) < ∞ := by
    apply ae_lt_top (Measurable.tsum hm)
    rw [lintegral_tsum (fun n => (hm n).aemeasurable)]
    simp_rw [bound]
    rw [← measure_iUnion dis (fun _ => measurableSet_Ico)]
    exact massMeasure_ne_top v hp.ne' hf.ne _
  filter_upwards [ha] with x hx
  unfold PowerSum
  simpa only [f, ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _)
    ENNReal.toReal_nonneg] using hx

theorem Shifts.ae_finite {b : B 𝕜 p} {a : ℕ → ℝ} {g : ℝ → 𝕜} (hb : Shifts b g a)
    (hf : p < ∞) : ∀ᵐ x, PowerSum p.toReal (fun n => ‖g (x - a n)‖) < ∞ := by
  have hm := hb.memLp
  have he : ∀ᵐ x, ∀ n, hm.toLp g (x - a n) = g (x - a n) := ae_all_iff.mpr fun n =>
    (measurePreserving_sub_right volume (a n)).quasiMeasurePreserving.ae_eq_comp hm.coeFn_toLp
  filter_upwards [he, (hb.separated hf).ae_finite
    (zero_lt_one.trans_le (Fact.out : 1 ≤ p)) hf (hm.toLp g)] with x heq hx
  simpa only [heq] using hx

theorem Represents.real_of_positive {b : B 𝕜 p} {γ : ℕ → L 𝕜 q}
    (hγ : Represents b γ) (hpq : 1 / p + 1 / q = 1) (hb : Positive b) :
    ∀ᵐ x, ∀ i, RCLike.im (γ i x) = 0 := by
  let := PositiveBiorthogonal.Basic.conjugate_instance hpq
  let : Fact (1 ≤ q) := ⟨(PositiveBiorthogonal.Basic.conjugate_range hpq).2.1⟩
  apply ae_all_iff.mpr
  intro i
  let J := ((starₗᵢ 𝕜 : 𝕜 ≃ₗᵢ⋆[𝕜] 𝕜) : 𝕜 →L⋆[𝕜] 𝕜).compLpL q (volume : Measure ℝ)
  have hj : (J (γ i) : ℝ → 𝕜) =ᵐ[volume] fun x => starRingEnd 𝕜 (γ i x) :=
    ((starₗᵢ 𝕜 : 𝕜 ≃ₗᵢ⋆[𝕜] 𝕜) : 𝕜 →L⋆[𝕜] 𝕜).coeFn_compLpL _
  have he (j : ℕ) : pairing (b j) (J (γ i)) = pairing (b j) (γ i) := by
    have hval : pairing (b j) (γ i) = if i=j then 1 else 0 :=
      (hγ i (b j)).symm.trans (coord_apply_basis b i j)
    calc
      _ = starRingEnd 𝕜 (pairing (b j) (γ i)) := by
        unfold pairing
        rw [← integral_conj]
        apply integral_congr_ae
        filter_upwards [hj, (positive_iff b).mp hb j] with x h1 h2
        rw [h1, map_mul, RCLike.conj_eq_iff_im.mpr h2.2]
      _ = _ := by rw [hval]; split <;> simp
  let u := J (γ i) - γ i
  have hz : representedFunctional (p := p) u = 0 := by
    apply ContinuousLinearMap.ext
    intro x
    refine Integer.annihilates b _ ?_ x
    intro j
    rw [representedFunctional_apply, ← pairingCLM_apply]
    unfold u
    rw [map_sub, pairingCLM_apply, pairingCLM_apply, he, sub_self]
  have hu : J (γ i) = γ i := sub_eq_zero.mp (norm_eq_zero.mp
    ((norm_representedFunctional (p := p) u).symm.trans (by rw [hz, norm_zero])))
  rw [hu] at hj
  exact hj.mono fun _ eq => RCLike.conj_eq_iff_im.mp eq.symm

theorem Represents.not_translated {b : B 𝕜 p} {γ : ℕ → L 𝕜 q}
    (hγ : Represents b γ) (hpq : 1 / p + 1 / q = 1) (hp : 1 < p)
    {g : ℝ → 𝕜} {a : ℕ → ℝ} (hb : Shifts b g a)
    (hd : ∀ᵐ x, PowerSum q.toReal (fun i => ‖γ i x‖) = ∞) :
    ¬ ∃ (f : L 𝕜 q) (μ : ℕ → ℝ), ∀ n, γ n =ᵐ[volume] fun x => f (x - μ n) := by
  let := PositiveBiorthogonal.Basic.conjugate_instance hpq
  obtain ⟨-, hq, -, hfin⟩ := PositiveBiorthogonal.Basic.conjugate_range hpq
  let : Fact (1 ≤ q) := ⟨hq⟩
  rintro ⟨v, μ, hμ⟩
  have hv (i : ℕ) : γ i = ShowcaseProofs.translate (μ i) v :=
    Lp.ext ((hμ i).trans (translate_ae _ _).symm)
  have hc : 0 < ‖b 0‖ := norm_pos_iff.mpr (basis_ne_zero b 0)
  have hg := (isTranslateBasis_iff (g := hb.memLp.toLp g)).mp (hb.congr hb.memLp.coeFn_toLp.symm)
  have hnorm (i : ℕ) : ‖b i‖ = ‖b 0‖ := by rw [hg i, hg 0, norm_translate, norm_translate]
  obtain ⟨d, hdpos, hsmall⟩ := Metric.continuousAt_iff.mp
    (show ContinuousAt (fun t => ShowcaseProofs.translate t v) 0 from
      (continuous_translate (hfin.mpr hp).ne v).continuousAt) (1/‖b 0‖) (by positivity)
  have hsep : Separated μ := by
    refine ⟨d, hdpos, fun i j hij => le_of_not_gt fun hnear => ?_⟩
    have he (k : ℕ) : pairing (b i) (γ k) = if k=i then 1 else 0 :=
      (hγ k (b i)).symm.trans (coord_apply_basis b k i)
    have lower := norm_pairing_le (b i) (γ i - γ j)
    rw [← pairingCLM_apply, map_sub, pairingCLM_apply, pairingCLM_apply,
      he, he, ite_eq_left rfl, ite_eq_right hij.symm, sub_zero, norm_one, hnorm] at lower
    rw [← norm_translate (-μ j) (γ i - γ j), ShowcaseProofs.translate_sub, hv i, hv j,
      ShowcaseProofs.translate_add, ShowcaseProofs.translate_add, neg_add_cancel,
      ShowcaseProofs.translate_zero, ← dist_eq_norm, ← sub_eq_neg_add] at lower
    have upper := hsmall (show dist (μ i - μ j) 0 < d by simpa [Real.dist_eq] using hnear)
    rw [ShowcaseProofs.translate_zero] at upper
    exact ((lt_div_iff₀ hc).mp upper).not_ge (by rwa [mul_comm])
  have he : ∀ᵐ x, ∀ i, γ i x = v (x - μ i) := ae_all_iff.mpr hμ
  obtain ⟨x, h1, h2, h3⟩ := (he.and (hd.and
    (hsep.ae_finite (zero_lt_one.trans_le hq) (hfin.mpr hp) v))).exists
  simp only [h1] at h2
  exact h3.ne h2

/-- Sufficient local statement for O3. Restriction norms dominate the draft's
integral weights up to the single factor |I|^(1/q). No translation hypothesis. -/
def LocalDivergence : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (p q : ℝ≥0∞) [Fact (1 ≤ p)],
    1 < p → p < ∞ → 1/p + 1/q = 1 →
    ∀ (b : B 𝕜 p) (γ : ℕ → L 𝕜 q), Represents b γ →
    ∀ (a u : ℝ), a < u →
      let I := Set.Ico a u
      let w := fun i => ‖restrictLp I (b i)‖
      (∀ᵐ x ∂volume.restrict I, ¬ Summable fun i => w i * ‖γ i x‖) ∧
      (Positive b → (∀ᵐ x, ∀ i, RCLike.im (γ i x) = 0) →
        ∀ᵐ x ∂volume.restrict I,
          (¬ Summable fun i => w i * max (RCLike.re (γ i x)) 0) ∧
          (¬ Summable fun i => w i * max (-RCLike.re (γ i x)) 0))

theorem weighted_divergence {r s : ℝ} (hrs : r.HolderConjugate s)
    {w z : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i) (hz : ∀ i, 0 ≤ z i)
    (hs : Summable fun i => (w i)^r)
    (hn : ¬ Summable fun i => w i * z i) : PowerSum s z = ∞ := by
  apply (powerSum_eq_top hz s).mpr
  intro ht
  apply hn
  have hw' (i : ℕ) := Real.rpow_nonneg (hw i) r
  have hz' (i : ℕ) := Real.rpow_nonneg (hz i) s
  apply summable_of_sum_le (fun i => mul_nonneg (hw i) (hz i))
    (c := (∑' i, (w i)^r)^(1/r) * (∑' i, (z i)^s)^(1/s))
  intro t
  refine (Real.inner_le_Lp_mul_Lq_of_nonneg t hrs (fun i _ => hw i) (fun i _ => hz i)).trans ?_
  exact mul_le_mul
    (Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => hw' i) (hs.sum_le_tsum t (fun i _ => hw' i))
      (one_div_nonneg.mpr hrs.pos.le))
    (Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => hz' i) (ht.sum_le_tsum t (fun i _ => hz' i))
      (one_div_nonneg.mpr hrs.symm.pos.le))
    (Real.rpow_nonneg (Finset.sum_nonneg fun i _ => hz' i) _)
    (Real.rpow_nonneg (tsum_nonneg hw') _)

theorem translate_coefficients_of (localDiv : LocalDivergence) : Goal.translate_coefficients := by
  intro 𝕜 i p q inst hp hf hpq g a b γ h hg
  let := PositiveBiorthogonal.Basic.conjugate_instance hpq
  have hreal : 1 < p.toReal := by simpa using (ENNReal.toReal_lt_toReal (by simp) hf.ne).mpr hp
  have hrs := ENNReal.HolderConjugate.toReal (q := q) hreal
  obtain ⟨d, hd, sep⟩ := h.separated hf
  let I := fun t : ℝ => Set.Ico t (t+d/2)
  have summ (t : ℝ) : Summable fun i => ‖restrictLp (I t) (b i)‖ ^ p.toReal :=
    summable_localMass (zero_lt_one.trans hp).ne' hf.ne (h.memLp.toLp g) a b
      (h.congr h.memLp.coeFn_toLp.symm) sep t
  have localAt := fun (t : ℝ) => localDiv 𝕜 p q hp hf hpq b γ hg t (t+d/2) (by linarith)
  have dv : ∀ᵐ x, PowerSum q.toReal (fun n => ‖γ n x‖) = ∞ := by
    refine ae_from_cells hd fun t => ?_
    filter_upwards [(localAt t).1] with x hx
    exact weighted_divergence hrs (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) (summ t) hx
  refine ⟨(h.ae_finite hf).and dv, ?_, hg.not_translated hpq hp h dv⟩
  intro hpos
  have pos : Positive b := by
    intro n
    have hh := (measurePreserving_sub_right volume (a n)).quasiMeasurePreserving.ae hpos
    filter_upwards [h n, hh] with x hx hhx
    rw [hx]
    exact hhx
  have real := hg.real_of_positive hpq pos
  refine ae_from_cells hd fun t => ?_
  filter_upwards [(localAt t).2 pos real] with x hx
  exact ⟨weighted_divergence hrs (fun _ => norm_nonneg _) (fun _ => le_max_right _ _) (summ t) hx.1,
         weighted_divergence hrs (fun _ => norm_nonneg _) (fun _ => le_max_right _ _) (summ t) hx.2⟩

end SCSUpdate
