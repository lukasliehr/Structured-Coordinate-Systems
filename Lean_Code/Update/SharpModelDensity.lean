module

public import Lean_Code.Update.SharpModelPackets

@[expose] public section

/-!
# Realizing the Hilbert packet on the line

Use one tolerance for the central cell, a second tolerance for approximating
the channel norm and a third for perturbing the generator. The last choice can
depend on the final coefficient bound.
-/
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter
open scoped ENNReal InnerProductSpace Topology

namespace SCSUpdate.SharpModel
open Density Channels

theorem mem_of_error {V u : Raw} {x : X} {ε : ℝ} (_hm : AEStronglyMeasurable V volume)
    (hx : x =ᵐ[volume] u) (he : eLpNorm (fun t => V t - u t) 2 volume < .ofReal ε) :
    ∃ g : X, g =ᵐ[volume] V ∧ ‖g - x‖ ≤ ε := by
  have hp : 0 < ε := ENNReal.ofReal_pos.mp (zero_le.trans_lt he)
  have he' : eLpNorm (V - (x : ℝ → ℝ)) 2 volume < .ofReal ε := by
    refine lt_of_eq_of_lt (eLpNorm_congr_ae ?_) he
    exact hx.mono fun t ht => by rw [Pi.sub_apply, ht]
  have hdiff : MemLp (V - (x : ℝ → ℝ)) 2 volume :=
    memLp_iff.mpr (he'.trans_le le_top)
  have hv : MemLp V 2 volume := by
    simpa using hdiff.add (Lp.memLp x)
  let g := hv.toLp V
  have hg : g =ᵐ[volume] V := hv.coeFn_toLp
  refine ⟨g, hg, ?_⟩
  rw [← dist_eq_norm, Lp.dist_def, eLpNorm_congr_ae (hg.sub (EventuallyEq.refl (ae volume) (x : ℝ → ℝ)))]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he'.le).trans_eq (ENNReal.toReal_ofReal hp.le)

/-- Finite data independent of the arbitrary neighborhood of generators.
The principal packet already includes the chosen real shifts. -/
structure Plan (u f : X) (R m : ℕ) (c δ η : ℝ) where
  P : Packet
  κ : Type
  [fin : Fintype κ]
  C : κ → Channel (Fin P.n)
  B : ℝ
  L : ℝ
  α : ℝ
  gain : α ∈ Set.Ioo c (2*c)
  independent : LinearIndependent ℚ P.a
  cost_lt : 2 * cost C 2 < η
  env_le : ∀ k g, (C k).env g ≤ η / 4
  pre : P.Prepared C B (δ/20) L R
  main : P.RawError u f α (1 / (4 * m)) (1 / (16 * m * B))

attribute [instance] Plan.fin

def AllTags : Prop :=
  ∀ (n : ℕ) (κ : Type) [Fintype κ] (C : κ → Channel (Fin n)), Tags C

/-- Acceptance after the principal weights and their positions have been fixed. -/
def AcceptStep (η : ℝ) (even : Bool) (u : Raw) (U : Set Raw) : Prop :=
  ∀ w : Raw, (∀ᵐ x, 0 ≤ w x) → (∃ T : ℝ, ∀ᵐ x, T < |x| → w x = 0) →
    eLpNorm w ∞ volume < .ofReal η → MemLp w ∞ volume →
    eLpNorm w (.ofReal 2) volume < .ofReal η →
    ∀ L ε : ℝ, 0 < ε → ∃ ξ : ℝ, L < ξ ∧ ∃ V ∈ U, AEStronglyMeasurable V volume ∧
      eLpNorm (fun x => V x - (u x + auxiliary even ξ w x)) 2 volume < .ofReal ε


theorem Plan.realize {η c δ : ℝ} {R m : ℕ} {u h : Raw} {v f : X}
    (plan : Plan v (‖f‖⁻¹ • f) R m c δ η)
    (hv : v =ᵐ[volume] u) (hf : f =ᵐ[volume] h) (hs : Supported (‖f‖⁻¹ • f) R)
    (ht : Tags plan.C) (hη : 0 < η) (hm : 0 < m) (hc : 0 < c) (hδ : 0 < δ)
    {even : Bool} {U : Set Raw} (hstep : AcceptStep η even u U) :
    ∃ V ∈ U, SharpTest V h R m c δ := by
  let τ := 1 / (16 * m * plan.B)
  have hB := plan.pre.pos
  have hτ : 0 < τ := by unfold τ; positivity
  obtain ⟨w, T, hw⟩ := ht (fun _ => 1) plan.P.a (fun _ => Or.inl rfl) plan.independent
    {2} isCompact_singleton (by simp) (δ/20 / (2 * plan.B)) 0 (by positivity)
  have htop : eLpNorm w ∞ volume < .ofReal η := by
    refine (hw.sup (η/4) (by positivity) plan.env_le).trans_lt ?_
    exact (ENNReal.ofReal_lt_ofReal_iff hη).mpr (by linarith)
  have hsmall : eLpNorm w (.ofReal 2) volume < .ofReal η :=
    (hw.finite 2 (by norm_num)).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hη).mpr plan.cost_lt)
  have hsup : ∀ᵐ x, T < |x| → w x = 0 := by
    refine Eventually.of_forall fun x hx => ?_
    by_contra hn
    obtain ⟨hx₁, hx₂⟩ := hw.support _ hn
    exact hx.not_ge ((abs_of_nonneg hx₁).trans_le hx₂)
  let M := ∑ i, |plan.P.a i|
  have hM (i) : |plan.P.a i| ≤ M :=
    Finset.single_le_sum (f := fun j => |plan.P.a j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _)
  obtain ⟨ξ, hξ, V, hVU, hVm, hV⟩ := hstep w (Eventually.of_forall hw.nonneg) ⟨T, hsup⟩
    htop (hw.mem _ le_top) hsmall (plan.L + T + M) τ hτ
  let z := (hw.mem 2 (by norm_num)).toLp w
  have hz : z =ᵐ[volume] w := (hw.mem 2 (by norm_num)).coeFn_toLp
  obtain ⟨hgeo, hest⟩ := plan.pre.attach even hw hz hM hξ
  have hx : (v + extra even ξ z : X) =ᵐ[volume] (u + auxiliary even ξ w) :=
    (Lp.coeFn_add _ _).trans (hv.add (extra_ae hz even ξ))
  obtain ⟨g, hg, hge⟩ := mem_of_error hVm hx hV
  have herr := plan.main.append hge
  have htB : (τ + τ) * plan.B = 1 / (8 * m) := by
    unfold τ
    field_simp
    ring
  have hbudget : 1 / (4 * (m : ℝ)) + (τ + τ) * plan.B < 1 - δ/20 := by
    rw [htB]
    have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hu := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) (show 4 ≤ 4 * (m : ℝ) by linarith)
    have hv' := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 8) (show 8 ≤ 8 * (m : ℝ) by linarith)
    linarith [plan.pre.small]
  have hne := herr.nonzero hest hgeo hs (add_pos hτ hτ).le hbudget
  obtain ⟨F, e, D, he, he', hD, hcoords, hfamily⟩ :=
    hest.finish hm hc plan.gain hδ le_rfl hne hgeo (add_pos hτ hτ).le htB.le herr
  exact ⟨V, hVU, g, f, F, e, D, hg, hne, hf, he, he', hD, hcoords, hfamily⟩


/-- The remaining finite construction chooses the weights before the separation
radius. The channels and the principal realization may depend on that radius. -/
def FinitePlans : Prop :=
  ∀ c δ : ℝ, 0 < c → c < 1 / 10 → 0 < δ → δ < 1 / 10 →
    ∀ R m : ℕ, 0 < R → 0 < m → ∀ v h : Raw, Center v → TestTarget R h →
      HasLists v h {2} → ∀ even : Bool, (even = true → Function.Even v) →
      ∀ f : X, f =ᵐ[volume] h → ∀ η : ℝ, 0 < η →
        ∃ (N : ℕ) (a : ℝ) (c₀ : Fin N → ℝ),
          0 ≤ a ∧ |a-1| < η ∧ (∀ i, 0 ≤ c₀ i) ∧ (∑ i, c₀ i ^ (2 : ℝ)) < η ∧
          ∀ L : ℝ, 0 < L →
            ∃ (z : Fin N → ℝ) (v₀ : X), (∀ i, L < |z i|) ∧
              (∀ i j, i ≠ j → L < |z i-z j|) ∧
              (even = true → Function.Even (principal v a c₀ z)) ∧
              v₀ =ᵐ[volume] principal v a c₀ z ∧ Nonempty (Plan v₀ (‖f‖⁻¹ • f) R m c δ η)

theorem sharpDensity_of_plans (ht : AllTags) (hp : FinitePlans) : SharpDensity := by
  intro c δ hc hc' hδ hδ' R m hR hm v h hv hh hl even he U hU
  obtain ⟨η, hη, hu⟩ := hU
  let f := (hh.2.2.1 2 (by norm_num)).toLp h
  have hf : f =ᵐ[volume] h := (hh.2.2.1 2 (by norm_num)).coeFn_toLp
  have hs : Supported (‖f‖⁻¹ • f) R := by
    filter_upwards [Lp.coeFn_smul ‖f‖⁻¹ f, hf, hh.2.2.2] with t hs ht hm hn
    by_contra! hlt
    exact hn (by rw [hs, Pi.smul_apply, ht, hm hlt, smul_zero])
  obtain ⟨N, a, c₀, ha, hap, hc₀, hsum, hdata⟩ := hp c δ hc hc' hδ hδ' R m hR hm
    v h hv hh hl even he f hf η hη
  obtain ⟨L, hL, hstep⟩ := hu N a c₀ ha hap hc₀ hsum
  obtain ⟨z, v₀, hz, hz', hev, hv₀, ⟨plan⟩⟩ := hdata L hL
  apply plan.realize hv₀ hf hs (ht _ _ _) hη hm hc hδ (even := even)
  intro w hw hs htop hmem hsmall L ε hε
  obtain ⟨ξ, hξ, V, hVU, hVm, hV⟩ := hstep z hz hz' hev w hw hs htop hmem hsmall L ε hε
  refine ⟨ξ, hξ, V, hVU, hVm, ?_⟩
  simpa using hV 2 (Set.mem_singleton _)

end SCSUpdate.SharpModel
