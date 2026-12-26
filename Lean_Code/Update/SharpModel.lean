module

public import Lean_Code.Update.SharpModelMargins
public import Lean_Code.Update.SharpWrap
public import Lean_Code.Update.SharpCopies
public import Lean_Code.Update.SharpPhysical

@[expose] public section

/-!
# A finite near-isometric family at every required tolerance

The three choices below are made in order. Fix the two geometric weights
and the kernel order, then the averaging count and penalty amplitudes, and
finally a dyadic realization with enough sites and labels.
-/

noncomputable section
set_option autoImplicit false
open Matrix Finset
open scoped MatrixOrder Kronecker
namespace SCSUpdate.SharpModel
open Form Config SCSUpdate.Lattice

set_option maxHeartbeats 1500000 in
theorem abstractSupply : AbstractSupply := by
  intro r hr sign hsign ω η ν hω hω' hη hν m hm
  let β := (ω/1000000000)^2
  have hβ : 0 < β := by unfold β; positivity
  have hβ' : β ≤ 1/10000 := by unfold β; nlinarith
  obtain ⟨t, ht, hrec⟩ := recovery_tolerance (by positivity : 0 < ω/10000) (by linarith)
  obtain ⟨μ, hμ, hμ₁, hμ₂, hμ₃, hμ₄, hμ₅⟩ := Margins.first ht hβ
  obtain ⟨q, p, a, hq, hq1, hp, hp1, ha, hchoice⟩ := Scales.choose hμ
  obtain ⟨s, hs, d, hd, hrec'⟩ := hrec a ha
  obtain ⟨ε,δ,B,hε,hε₁,hε₂,hδ,hδ₁,hδ₂,hB,hgain,haxis,hnum⟩ :=
    Margins.second (by positivity : 0 < 2 * ((3:ℝ)^a)^2 + 24) hω ht hm hr
  obtain ⟨T₀, hT₀, e₀, he₀, hdata⟩ := axis_tolerance a hδ hδ₁ hν
  let J := max 1 (1000*m*(r:ℝ))
  have hJ : 1 ≤ J := le_max_left _ _
  have hJ' : 1000*m*(r:ℝ) ≤ J := le_max_right _ _
  obtain ⟨T,g,hT,hT',henv,hg,hguards⟩ :=
    Margins.guard (U := fullConst (4^a) (1-q)⁻¹ B J r) hω hβ hT₀
  obtain ⟨e,he,he₁,he₂,he₃,he₄,he₅,he₆,he₇,he₈,he₉⟩ :=
    Margins.final_small (B := B) (H := J) hp hT he₀ hd hη hω hβ hδ hε
  obtain ⟨v,hv⟩ := hchoice s g hs hg e he (by linarith)
  let C := hv.config sign hsign hr hB hT hJ
  let u := Cycle.κmean v.Q a s v.H
  have hsmall : C.Small β := hv.smallConfig sign hsign hr hB hT hJ hβ hβ' hμ₃ hμ₄ hguards he₈
  have hsize : C.Size ε := size_of_small hsmall hε.le hε₁ (hv.ratio.trans he₄) hgain
  have setup : C.AxisSetup v.H s a v.w (v.A g) e := hv.setup sign hsign hr hB hT hJ
  have hA : C.Coarsest (v.A g) := by
    obtain ⟨l,hl,hcut⟩ := setup.guard
    exact ⟨l, hl, hcut, dvd_mul_of_dvd_right setup.divides 2⟩

  obtain ⟨G, hG⟩ := Scalar.high_reading v.H a hs (fun j _ => v.hpos j) v.big
  obtain ⟨hu, hev, hpos, hsup, htail⟩ := hdata C hT' he₃ he₆ setup (main G)
    (main_nonneg G) (fun x => (hG x).1)
  have hc : ‖C.b - Scalar.level v.n‖ ≤ t := hv.close sign hsign hr hB hT hJ ht.le hμ₅
  have hh (i j : ℕ) (hij : i < j) (hj : j < s) :
      2 * v.H i ≤ v.H j ∧ (v.H i:ℝ) / v.H j ≤ d :=
    ⟨(hv.gaps he₁ i j hij hj).1, (hv.gaps he₁ i j hij hj).2.trans he₂⟩
  obtain ⟨R,S,hrecover,hcoarse,hS,_,_⟩ := hrec' C le_rfl v.H setup hv.Hdiv hv.AH
    (hv.length hμ₁) (fun i hi => (hv.proportion_bound i hi).trans hμ₂)
    (hv.Hnested he₁) hh hc (main G) (main_nonneg G) (fun x => (hG x).1)
    (hu.gSmall.trans (mul_le_mul_of_nonneg_right hδ₂ C.rho_pos.le))
  have hR (x : Dyadic.Vec (2*v.n)) : Read.form (Read.E R) x.ofLp ≤ 3 * ‖x‖^2 := by
    let A := Dyadic.averages 1 (2*v.n) (fun _ => v.A g)
      (fun _ _ => v.apos g) (fun _ _ => dvd_mul_of_dvd_right hv.Adiv 2)
      (fun _ _ _ _ => dvd_refl _)
    exact (hcoarse x).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (A.contraction (Nat.lt_succ_self 0) x) 2) (by norm_num))
  have hsignal := C.signal_readings hA hsize.sum (hv.ratio.trans he₅) G R S
    (by positivity : 0 ≤ (4:ℝ)^a) (fun x => (hG x).2) hR hcoarse hS
  have hcost : 6*T^2/((2^v.l:ℕ):ℝ) < η := by
    rw [div_eq_mul_one_div]
    exact (mul_lt_mul_of_pos_left hv.base (by positivity : 0 < 6*T^2)).trans_le he₉
  obtain ⟨F,hF⟩ := Config.finite hm hω hω' hsmall le_rfl hsize hε₂ haxis hJ'
    hnum henv (by positivity : 0 < (2:ℕ)^v.l) (hv.guardMin sign hsign hr hB hT hJ)
    hcost (hv.test sign hsign hr hB hT hJ hω he₇) hev hpos hsup htail hu hrecover hsignal
  exact ⟨v.k,v.n,v.Q,inferInstance,v.kpos,v.npos,rfl,u,F,C.V,C.u,hF⟩

theorem bankSupply : BankSupply := bank_of_abstract abstractSupply

theorem discreteSupply : DiscreteSupply := discrete_of_bank bankSupply

theorem sharpDensity : Density.SharpDensity := sharpDensity_of_discrete discreteSupply

end SCSUpdate.SharpModel
