module

public import Lean_Code.Update.SignedLists
public import Lean_Code.Update.TemplateSpace
public import Lean_Code.ShowcaseProofs.D.TranslateSpanDensity
public import Lean_Code.ShowcaseProofs.D.SignedApproximation

@[expose] public section

/-! From cyclicity to simultaneous signed lists at every finite exponent window. -/
noncomputable section
open MeasureTheory Filter Set ShowcaseProofs.D
open scoped ENNReal Topology
namespace SCSUpdate.Density
variable {v h : Raw} {p a b : ℝ}

lemma cyclic_compact (hn : ¬ v =ᵐ[volume] 0) {R : ℝ}
    (hs : ∀ᵐ x, R < |x| → v x = 0) : Cyclic v := by
  intro r inst hr x hx
  have hn' : x ≠ 0 := by
    intro he
    rw [he] at hx
    exact hn (hx.symm.trans (Lp.coeFn_zero _ _ _))
  apply translateSpan_eq_top_real hr x hn'
  refine ⟨-R,R,?_⟩
  filter_upwards [hx,hs] with y he hy h
  rw [he]
  exact hy (lt_of_not_ge (fun h' => h (abs_le.mp h')))

lemma norm_smul_unit {r : ℝ≥0∞} [Fact (1 ≤ r)] (x : L ℝ r) (hx : 0 < ‖x‖) :
    ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hx.ne']

lemma cyclic_approx (hp : 1 < p) (hv : AllLp v) (hn : ¬ v =ᵐ[volume] 0)
    (hh : AllLp h) (hh0 : ¬ h =ᵐ[volume] 0) (hy : Cyclic v)
    {e : ℝ} (he : 0 < e) : ∃ n : ℕ, ∃ l : SignedList n, approx l v h p e := by
  let r := ENNReal.ofReal p
  let : Fact (1 ≤ r) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
  have hr : r.toReal = p := ENNReal.toReal_ofReal (zero_lt_one.trans hp).le
  let x := (hv.atReal hp.le).toLp v
  let y := (hh.atReal hp.le).toLp h
  have hx : (x : Raw) =ᵐ[volume] v := (hv.atReal hp.le).coeFn_toLp
  have ha : (y : Raw) =ᵐ[volume] h := (hh.atReal hp.le).coeFn_toLp
  have hx0 : 0 < ‖x‖ := by rw [← power_eq hx]; exact power_pos hp.le (hv.atReal hp.le) hn
  have hy0 : 0 < ‖y‖ := by rw [← power_eq ha]; exact power_pos hp.le (hh.atReal hp.le) hh0
  let u := ‖x‖⁻¹ • x
  let z := ‖y‖⁻¹ • y
  have hd : Dense (↑(Submodule.span ℝ (Set.range fun t : ℝ => ShowcaseProofs.translate t u)) :
      Set (L ℝ r)) := by
    apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
    have hxy : Submodule.span ℝ (Set.range fun t : ℝ => ShowcaseProofs.translate t x) ≤
        Submodule.span ℝ (Set.range fun t : ℝ => ShowcaseProofs.translate t u) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨t,rfl⟩
      have hh : ‖x‖ • ShowcaseProofs.translate t u = ShowcaseProofs.translate t x := by
        let T : L ℝ r →ₗ[ℝ] L ℝ r :=
          Lp.compMeasurePreservingₗ ℝ (fun a : ℝ => a-t) (measurePreserving_sub_right volume t)
        change ‖x‖ • T u = T x
        rw [← map_smul, show ‖x‖ • u = x from smul_inv_smul₀ hx0.ne' x]
      dsimp only
      rw [← hh]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t,rfl⟩)
    have hfull := hy r (by rwa [hr]) x hx
    exact top_unique (hfull.ge.trans (Submodule.topologicalClosure_mono hxy))
  let δ := min e 1 / 2
  obtain ⟨n, α, σ, τ, _, hα, hσ, ht⟩ :=
    signedApproximation_of_dense (v := u) (h := z)
      ((norm_smul_unit x hx0).trans_le (by norm_num)) (norm_smul_unit y hy0)
      hd (show 0 < δ by unfold δ; positivity) (show δ < 1 by unfold δ; linarith [min_le_right e 1])
  let l : SignedList n := ⟨‖x‖ / α, by positivity, σ, hσ, τ⟩
  let s := fun i => σ i • ShowcaseProofs.translate (τ i) u
  have hu : (u : Raw) =ᵐ[volume] fun t => ‖x‖⁻¹ * v t := by
    filter_upwards [Lp.coeFn_smul ‖x‖⁻¹ x,hx] with t he hx
    exact he.trans (congrArg (‖x‖⁻¹ * ·) hx)
  have hw (i : Fin n) : (s i : Raw) =ᵐ[volume] fun t => σ i * (‖x‖⁻¹ * v (t-τ i)) := by
    filter_upwards [Lp.coeFn_smul (σ i) (ShowcaseProofs.translate (τ i) u),
      ShowcaseProofs.translate_ae_congr (τ i) u hu] with t he hτ
    exact he.trans (congrArg (σ i * ·) hτ)
  have hrep : (((α • ∑ i, s i) - z : L ℝ r) : Raw) =ᵐ[volume] (word l v - (power p h)⁻¹ • h) := by
    filter_upwards [Lp.coeFn_sub (α • ∑ i, s i) z, Lp.coeFn_smul α (∑ i, s i),
      Lp.coeFn_smul ‖y‖⁻¹ y, Lp.coeFn_fun_finsetSum Finset.univ s, ae_all_iff.mpr hw, ha]
      with t h₁ h₂ h₃ h₄ h₅ h₆
    change z t = _ at h₃
    simp only [h₁, Pi.sub_apply, h₂, Pi.smul_apply, h₄, h₅, h₃, h₆, smul_eq_mul, power_eq ha]
    unfold word l
    simp only [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [inv_div]
    ring
  refine ⟨n,l,?_⟩
  unfold approx
  rw [power_eq hrep, norm_sub_rev]
  exact ht.trans_lt (by unfold δ; linarith [min_le_left e 1])

theorem lists_of_cyclic {R : ℕ} (hT : TestTarget R h) (hC : Center v)
    (hy : Cyclic v) {J : Set ℝ} (hc : IsCompact J) (hne : J.Nonempty) (hj : J ⊆ Ioi 1) :
    HasLists v h J :=
  hasLists_of_approx hc hne hj hC.2.1 hT.2.2.1 hT.1
    fun _ hp _ he => cyclic_approx (hj hp) hC.2.1 hC.1 hT.2.2.1 hT.1 hy he

end SCSUpdate.Density
