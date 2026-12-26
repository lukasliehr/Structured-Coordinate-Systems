module

public import Lean_Code.Update.Ambient

@[expose] public section

/-! Compact centers allow small edits relative to the cone or the full real space. -/
noncomputable section
open MeasureTheory Filter Set SCSUpdate.Fixed
open scoped ENNReal Topology
open SchauderTranslates.LpConstruction (norm_finset_sum_rpow)
namespace SCSUpdate.Density
variable {p : ℝ≥0∞} [Fact (1 ≤ p)]
variable {X : Type} [MetricSpace X] {ι : X → L ℝ p} {pos : Bool}

lemma weighted_sum {s R η : ℝ} (hf : p < ∞) (hs : 1 < s) (hsp : s ≤ p.toReal)
    {v : L ℝ p} (hv : ∀ᵐ x, R < |x| → v x = 0)
    {N : ℕ} {c z : Fin N → ℝ} (hc : ∀ i, 0 ≤ c i) (hη : η ≤ 1) (hcost : ∑ i, c i ^ s < η)
    (hz : ∀ i j, i ≠ j → 2*R < |z i-z j|) :
    ‖∑ i, c i • shift (z i) v‖ ≤ η ^ p.toReal⁻¹ * ‖v‖ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hr := ENNReal.toReal_pos hp0 hf.ne
  have hcp : ∑ i, c i ^ p.toReal ≤ η := by
    refine le_trans (Finset.sum_le_sum ?_) hcost.le
    intro i hi
    have hc1 : c i ≤ 1 := by
      by_contra! h
      have hh := Real.one_lt_rpow h (zero_lt_one.trans hs)
      exact hh.not_ge ((Finset.single_le_sum (f := fun i => c i ^ s)
        (fun i _ => Real.rpow_nonneg (hc i) _) hi).trans (hcost.le.trans hη))
    rcases (hc i).eq_or_lt with he | h
    · simp [← he, Real.zero_rpow hr.ne', Real.zero_rpow (zero_lt_one.trans hs).ne']
    exact Real.rpow_le_rpow_of_exponent_ge h hc1 hsp
  have dis (i : Fin N) (_ : i ∈ Finset.univ) (j : Fin N) (_ : j ∈ Finset.univ) (hne : i ≠ j) :
      ∀ᵐ x, (c i • shift (z i) v : L ℝ p) x = 0 ∨ (c j • shift (z j) v : L ℝ p) x = 0 := by
    filter_upwards [Lp.coeFn_smul (c i) (shift (z i) v), Lp.coeFn_smul (c j) (shift (z j) v),
      shift_ae (z i) v, shift_ae (z j) v,
      (measurePreserving_sub_right volume (z i)).quasiMeasurePreserving.ae hv,
      (measurePreserving_sub_right volume (z j)).quasiMeasurePreserving.ae hv]
      with x ha hb h₁ h₂ h₃ h₄
    rw [ha,hb,Pi.smul_apply,Pi.smul_apply,h₁,h₂]
    by_cases h : R < |x - z i|
    · exact Or.inl (by rw [h₃ h, smul_zero])
    · have h' : R < |x - z j| := by
        have htri := abs_sub_le (z i) x (z j)
        rw [abs_sub_comm (z i) x] at htri
        linarith [hz i j hne]
      exact Or.inr (by rw [h₄ h', smul_zero])
  have he := norm_finset_sum_rpow Finset.univ (fun i => c i • shift (z i) v) hp0 hf.ne dis
  have eq (i : Fin N) : ‖c i • shift (z i) v‖ ^ p.toReal =
      c i ^ p.toReal * ‖v‖ ^ p.toReal := by
    rw [norm_smul, Real.norm_of_nonneg (hc i),shift_norm, Real.mul_rpow (hc i) (norm_nonneg _)]
  simp_rw [eq] at he
  rw [← Finset.sum_mul] at he
  rw [← Real.rpow_rpow_inv (norm_nonneg (∑ i, c i • shift (z i) v)) hr.ne',he,
    Real.mul_rpow (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hc i) _) (by positivity),
    Real.rpow_rpow_inv (norm_nonneg _) hr.ne']
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (Finset.sum_nonneg
    fun i _ => Real.rpow_nonneg (hc i) _) hcp (by positivity)) (norm_nonneg _)

lemma uniform_budget {r ε M : ℝ} (hr : 0 < r) (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ η*M + η^r*M + η < ε := by
  have h : ContinuousAt (fun t : ℝ => t*M + t^r*M + t) 0 :=
    ((continuousAt_id.mul continuousAt_const).add
      ((Real.continuousAt_rpow_const 0 r (.inr hr.le)).mul continuousAt_const)).add continuousAt_id
  have h0 : (0:ℝ)*M + 0^r*M + 0 < ε := by simpa [Real.zero_rpow hr.ne'] using he
  have ha : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have hb : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), t < 1 :=
    (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  obtain ⟨η,hη,hη',hsm⟩ := (ha.and (hb.and
    ((h.eventually (gt_mem_nhds h0)).filter_mono nhdsWithin_le_nhds))).exists
  exact ⟨η,hη,hη'.le,hsm⟩

lemma Ambient.accept {s : ℝ} (A : Ambient pos ι) (hf : p < ∞) (hs : 1 < s)
    (hsp : s ≤ p.toReal) {x : X} {R : ℝ} {U : Set X} (hx : x ∈ U) (ho : IsOpen U)
    (hv : ∀ᵐ t : ℝ, R < |t| → ι x t = 0) :
    Accepts s {p.toReal} false (raw ι x) ((raw ι) '' U) := by
  let v := ι x
  obtain ⟨ε,he,hball⟩ := Metric.isOpen_iff.mp ho x hx
  have hr := (zero_lt_one.trans hs).trans_le hsp
  obtain ⟨η,hη,hη1,hbudget⟩ := uniform_budget (M := ‖v‖) (inv_pos.mpr hr) he
  refine ⟨η,hη,fun N a c ha hcost hc hsum => ⟨max 1 (2*R),lt_of_lt_of_le one_pos (le_max_left _ _),
    ?_⟩⟩
  intro z _ hsep _ w hpos _ htop hmw hws L ε' he'
  let ξ := L + 1
  have hwp : eLpNorm w p volume ≤ .ofReal η := by
    simpa only [ENNReal.ofReal_toReal hf.ne] using Entire.higher_bound
      (zero_lt_one.trans hs) hsp (Entire.ae_norm_bound htop.le hη.le) hws.le
  have hw : MemLp w p volume := hwp.trans_lt ENNReal.ofReal_lt_top
  let b := shift ξ (hw.toLp w)
  have hb : ‖b‖ ≤ η := by
    unfold b
    rw [shift_norm,Lp.norm_toLp]
    exact ENNReal.toReal_le_of_le_ofReal hη.le hwp
  let f (i : Fin N) := c i • shift (z i) v
  let h := ∑ i, f i
  have hh : ‖h‖ ≤ η ^ p.toReal⁻¹ * ‖v‖ := weighted_sum hf hs hsp hv hc hη1 hsum
    (z := z) (fun i j hij => (le_max_right _ _).trans_lt (hsep i j hij))
  have hrep (i : Fin N) : (f i : Raw) =ᵐ[volume] fun t => c i * v (t - z i) := by
    filter_upwards [Lp.coeFn_smul (c i) (shift (z i) v),shift_ae (z i) v] with t hs ht
    rw [show f i t = _ from hs, Pi.smul_apply,ht]; rfl
  let y := a • v + h + b
  have bey : (b : Raw) =ᵐ[volume] fun t => w (t-ξ) := ShowcaseProofs.translate_ae_congr _ _ hw.coeFn_toLp
  have eq : (y : Raw) =ᵐ[volume] principal (raw ι x) a c z + auxiliary false ξ w := by
    filter_upwards [Lp.coeFn_add (a • v + h) b,Lp.coeFn_add (a • v) h,
      Lp.coeFn_smul a v,Lp.coeFn_fun_finsetSum Finset.univ f,
      ae_all_iff.mpr hrep,bey] with t h₁ h₂ h₃ h₄ h₅ h₆
    change y t = _ at h₁
    change h t = _ at h₄
    simp only [h₁,Pi.add_apply,h₂,h₃,Pi.smul_apply,h₄,h₅,h₆]
    rfl
  have hy : pos = true → ∀ᵐ t, 0 ≤ y t := by
    intro ht
    have hc' : ∀ᵐ t, ∀ i, 0 ≤ ι x (t-z i) := ae_all_iff.mpr
      fun i => (measurePreserving_sub_right volume (z i)).quasiMeasurePreserving.ae (A.positive x ht)
    filter_upwards [eq, A.positive x ht, hc',
      (measurePreserving_sub_right volume ξ).quasiMeasurePreserving.ae hpos]
      with t ht h₀ h₁ h₂
    rw [ht]
    exact add_nonneg (add_nonneg (mul_nonneg ha h₀)
      (Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (h₁ i))) h₂
  obtain ⟨u,hu⟩ := A.lift y hy
  have hu' : u ∈ U := by
    apply hball
    rw [Metric.mem_ball, ← A.iso.dist_eq, hu, dist_eq_norm]
    have hn' : ‖(a-1) • v‖ ≤ η*‖v‖ := by
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hcost.le (norm_nonneg _)
    change ‖a • v + h + b - v‖ < ε
    rw [show a • v + h + b - v = ((a-1) • v + h) + b by rw [sub_smul,one_smul]; abel]
    exact (norm_add_le _ _).trans_lt (lt_of_le_of_lt (add_le_add
      ((norm_add_le _ _).trans (add_le_add hn' hh)) hb) hbudget)
  refine ⟨ξ, by unfold ξ; linarith, raw ι u, ⟨u,hu',rfl⟩, (Lp.memLp _).aestronglyMeasurable, ?_⟩
  intro r _
  have hz : (fun t => raw ι u t - (principal (raw ι x) a c z t + auxiliary false ξ w t))
      =ᵐ[volume] (0 : Raw) := by
    filter_upwards [eq] with t ht
    change ι u t - _ = 0
    rw [hu,ht,Pi.add_apply,sub_self]
  rw [eLpNorm_congr_ae hz, eLpNorm_zero]
  exact ENNReal.ofReal_pos.mpr he'

end SCSUpdate.Density
