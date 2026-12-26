module

public import Lean_Code.Update.PhysicalBuilder

@[expose] public section

/-!
Physical realization of the discrete packet for ordinary lattice density.
The comparison constant is selected before the list, packet and placement.
The coefficient budget may depend on the completed packet.
-/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace SCSUpdate.Lattice
open Density Channels

namespace Physical
variable {r m : ℕ} {M C B q e ε κ : ℝ}

/-- After the finite packet is specified, choose the accuracy of the channels
and the accuracy of the truncated template. -/
theorem small_parameters (P : Packet r m) (hr : 0 < r)
    (hM : 2 ≤ M) (hC : 1 ≤ C) (hB : 0 < B) (hq : 0 < q)
    (hbudget : q * budget M C ≤ e) (hmargin : e < 1)
    (hε : M * ε ≤ q/4) (hκ : (8 * budget M C) * κ ≤ q/8) (hκ' : 0 < κ) :
    ∃ τ μ : ℝ, 0 < μ ∧ Small P M C B q e ε τ κ μ := by
  let τ := (q/2)/(3*B)
  have ht : 0 < τ := by unfold τ; positivity
  have hh : 3 * τ * B ≤ q/2 := by
    unfold τ
    exact le_of_eq (by field_simp)
  have hM' : 0 < M := by linarith
  have hp := mass_pos P
  let μ := min ((q/8)/r) (min (1/(2*M)) (τ/(2*mass P)))
  have hu : 0 < μ := by unfold μ; positivity
  have h1 : (r:ℝ) * μ ≤ q/8 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < (r:ℝ))).mp (min_le_left _ _)
  have h2 : μ ≤ 1/(2*M) := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : μ ≤ τ/(2*mass P) := (min_le_right _ _).trans (min_le_right _ _)
  have h4 : mass P * (μ+μ) ≤ τ := by
    rw [le_div_iff₀ (by positivity)] at h3
    linarith
  exact ⟨τ,μ,hu,hM,hC,hB,hq,hbudget,hmargin,hε,ht,hh,hκ,hκ',h1,h2,h4⟩

end Physical

open Physical

theorem latticeDensity_of_discrete
    (ht : ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (C : κ → Channel ι), Tags C)
    (h : DiscreteDensity) : LatticeDensity := by
  intro s p₀ hs hsp hp₀
  obtain ⟨d,hd,hinterval⟩ := h s p₀ hs hsp hp₀
  refine ⟨d,hd,?_⟩
  intro J hJ hj hord hsub hnear
  obtain ⟨C,hC,hdata⟩ := hinterval J hJ hj hord hsub hnear
  intro M hM
  let U := budget M C
  have hU : 0 < U := budget_pos hM hC
  refine ⟨transferConst C U,transfer_le hM hC,?_⟩
  intro R a hR ha v f hv hf hl hwin V hV
  obtain ⟨η,hη,haccept⟩ := hV
  let e := 1/(2*(a:ℝ))
  have he : 0 < e := by unfold e; positivity
  have he' : e < 1/(a:ℝ) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith [(by positivity : 0 < (a:ℝ))])
  have hem : e < 1 := he'.trans_le (one_div_le_one_div_of_le one_pos
    (by exact_mod_cast ha : (1:ℝ) ≤ a) |>.trans_eq (by norm_num))
  let q := e/U
  have hq : 0 < q := by unfold q; positivity
  have hbud : q * U ≤ e := (div_mul_cancel₀ _ hU.ne').le
  let κ := (q/8)/(8*U)
  have hκ : 0 < κ := by unfold κ; positivity
  have hlist : (8*U)*κ ≤ q/8 := by
    unfold κ
    rw [mul_div_cancel₀ _ (by positivity : 8*U ≠ 0)]
  obtain ⟨r,m,A,hr,hm,hA⟩ := hl (4*U) κ (by positivity) hκ
  have hM' : 0 < M := by linarith
  let ε := min (η/4) ((q/4)/M)
  have hε : 0 < ε := by unfold ε; positivity
  have hε' : M * ε ≤ q/4 := by
    rw [mul_comm]
    exact (le_div_iff₀ hM').mp (min_le_right _ _)
  have hsmall : 2*ε < η := by
    have hh : ε ≤ η/4 := min_le_left _ _
    linarith
  obtain ⟨P,B,hB,hcost,hcost',henv,hmodel⟩ := hdata r m hr hm A ε hε
  obtain ⟨τ,μ,hμ,hsm⟩ := small_parameters P hr hM hC hB hq hbud hem hε' hlist hκ
  obtain ⟨L,_,hstep⟩ := haccept P.N 1 P.c zero_le_one (by simpa) P.hc
    (hcost.trans (by linarith))
  have hQ : 1 ≤ s/(s-1) := (hs.trans (hsp.trans hp₀)).le
  obtain ⟨T,hT,htrunc⟩ := trunc_close hv.2.1 hQ hμ
  obtain ⟨δ,hδ,hclose⟩ := shift_close hv.2.1 hQ hμ
  obtain ⟨S⟩ := place P A R L hT hδ
  obtain ⟨w,H,hw⟩ := ht _ _ P.ch P.sign S.lam P.hs S.independent J hj
    (fun _ hx => hs.trans (hsub hx).1) τ 0 hsm.channelPos
  have htop : eLpNorm w ∞ volume < .ofReal η :=
    (hw.sup ε hε.le henv).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hη).mpr hsmall)
  have hws : eLpNorm w (.ofReal s) volume < .ofReal η :=
    (hw.finite s hs.le).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hη).mpr (by linarith))
  have hsup : ∀ᵐ x, H < |x| → w x = 0 := by
    refine Eventually.of_forall fun x hx => ?_
    by_contra hn
    obtain ⟨h0,h1⟩ := hw.support _ hn
    exact hx.not_ge ((abs_of_nonneg h0).trans_le h1)
  obtain ⟨ξ,hξ,g,hg,hgm,herr⟩ := hstep S.shiftOf S.zfar S.zsep (by simp) w
    (Eventually.of_forall hw.nonneg) ⟨H,hsup⟩ htop (hw.mem _ le_top) hws S.H τ hsm.channelPos
  exact ⟨g,hg,S.uniform hsm hR ha hr he he' hη hs hJ hsub hv hf hwin hA hmodel
    htrunc hclose hw htop hws hξ hgm herr⟩

end SCSUpdate.Lattice
