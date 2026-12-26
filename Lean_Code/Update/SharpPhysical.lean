module

public import Lean_Code.Update.SharpCenter
public import Lean_Code.Update.SharpPrincipal
public import Lean_Code.Update.Channels

@[expose] public section

/-! Transport a discrete Hilbert estimate to the line. All changes to the shifts
are made after choosing the compact approximation and the additive placement. -/
noncomputable section
open MeasureTheory Filter Finset
open scoped ENNReal Topology
namespace SCSUpdate.SharpModel
open Density
variable {r n R m : ℕ} {c δ η : ℝ} {v f : X} {l : SignedList r}

lemma perturb (b : Fin n → ℝ) (v w : X) {τ : ℝ} (ht : 0 < τ) (hh : ‖v-w‖ ≤ τ/2) :
    ∃ a : Fin n → ℝ, LinearIndependent ℚ a ∧
      (∀ i, |a i - b i| < 1) ∧ (∀ i, ‖shift (a i) v - shift (b i) w‖ ≤ τ) := by
  have hc : Continuous (fun t => shift t v) := ShowcaseProofs.continuous_translate (by simp) v
  have step (i : Fin n) : ∃ d : ℝ, 0 < d ∧ ∀ t, |t-b i| < d →
      |t-b i| < 1 ∧ ‖shift t v - shift (b i) w‖ ≤ τ := by
    obtain ⟨d,hd,he⟩ := Metric.continuousAt_iff.mp
      (hc.continuousAt (x := b i)) (τ/2) (half_pos ht)
    refine ⟨min 1 d,lt_min zero_lt_one hd,fun t ht' => ⟨(lt_min_iff.mp ht').1,?_⟩⟩
    have hu := he (show dist t (b i) < d by rw [Real.dist_eq]; exact (lt_min_iff.mp ht').2)
    rw [dist_eq_norm] at hu
    refine (norm_sub_le_norm_sub_add_norm_sub _ (shift (b i) v) _).trans ?_
    rw [← map_sub, LinearIsometry.norm_map]
    linarith
  choose d hd he using step
  obtain ⟨a,ha,ha'⟩ := ShowcaseProofs.D.exists_independent_shifts n
    (fun i => b i - d i) (fun i => b i + d i) (fun i => by linarith [hd i])
  have hx (i) := he i (a i) (abs_lt.mpr (by
    obtain ⟨hl,hu⟩ := ha' i
    constructor <;> linarith))
  exact ⟨a,ha,fun i => (hx i).1,fun i => (hx i).2⟩

namespace Discrete
variable (D : Discrete r)

lemma layout (h : D.Bounds l.sign ‖v‖ (δ/20) η m)
    (hv : 0 < ‖v‖) (hc : 0 < c) (hm : 0 < m) (hδ : 0 < δ) (hd : δ < 1/10)
    (hα : gain l ‖v‖ ∈ Set.Ioo c (2*c)) (hl : ‖drawn l v - f‖ < 1/(64*m*c))
    (R : ℕ) {L : ℝ} (hL : 0 < L) :
    ∃ P : Grid D.d →+ ℝ, D.Separated P L ∧ Nonempty (Plan (D.signal P v) f R m c δ η) := by
  let τ := 1 / (16 * m * D.B)
  have hB := h.pos
  have ht : 0 < τ := by unfold τ; positivity
  obtain ⟨M,w,hM,hw,hw',he,hsig⟩ := D.replacement hv (show 0 < 1/(32*m*c) by positivity)
    (half_pos ht) (by rwa [show (1:ℝ)/(32*m*c)/2 = 1/(64*m*c) by ring])
  obtain ⟨T,hT,hlt⟩ := Channels.finite_bound l.offset
  let A := L + (R:ℝ) + 2*(M+T) + 4
  have hR : 0 ≤ (R:ℝ) := by positivity
  obtain ⟨P,hP⟩ := grid_separation D.sites A
  have hs : D.Separated P A := hP
  obtain ⟨a,ha,ha',hcol⟩ := perturb (D.nominal P l) _ _ ht (hsig P)
  have hdif (i) : |a i - P (D.site i)| ≤ T+1 := by
    have hn := ha' i
    unfold nominal at hn
    exact abs_le.mpr (by constructor <;> linarith [abs_lt.mp hn,abs_le.mp (hlt (D.slot i))])
  have hfar (i) : R < |a i| := by
    have hh := D.far P hs _ (D.site_mem i) (h.nonzero i)
    unfold A at hh
    by_contra! h'
    exact hh.not_ge (abs_le.mpr (by constructor <;> linarith [abs_le.mp h',abs_le.mp (hdif i)]))
  have hsep (i j) (hij : i ≠ j) : R < |a i - a j| := by
    have hh := hs _ (D.site_mem i) _ (D.site_mem j) (fun hh => hij (h.injective hh))
    unfold A at hh
    by_contra! h'
    exact hh.not_ge (abs_le.mpr (by constructor <;> linarith [abs_le.mp h',abs_le.mp (hdif i),abs_le.mp (hdif j)]))
  obtain ⟨L',htop,hshell⟩ := D.shell P hw hlt hs (R := R) (by unfold A; linarith)
  let p : Packet := ⟨D.n,D.hn,a,D.exterior P l w,D.u,D.V⟩
  have hh : D.Bounds l.sign ‖w‖ (δ/20) η m := by rwa [hw']
  refine ⟨P,fun i hi j hj hij => lt_of_le_of_lt (by unfold A; linarith : L ≤ A)
    (hs _ hi _ hj hij), ⟨⟨p,D.κ,D.C,D.B,L',gain l ‖v‖,hα,ha,h.cost_lt,h.env_le,
      ⟨h.pos,by positivity,by linarith,h.V_nonneg,?_,h.cuts,h.coords,h.upper,h.test,htop,hfar,hsep,
        hshell⟩,?_⟩⟩⟩
  · exact D.compare P hh (by positivity) hw hlt hs (by unfold A; linarith)
  · apply p.raw_error_of_columns _ _ _ _ _ (fun i => shift (D.nominal P l i) (D.signal P w)) hcol
    intro x
    change Coeff D.n at x
    change ‖(∑ i, x i • shift (D.nominal P l i) (D.signal P w)) -
      (D.exterior P l w x + (gain l ‖v‖ * D.u x) • f)‖ ≤ 1 / (4 * m) * D.V x
    rw [D.expand,add_sub_add_left_eq_sub, ← hw']
    exact D.central_error hh (hw'.symm ▸ hv) hc hm (by rwa [hw']) he x

end Discrete

theorem finitePlans_of_discrete (H : DiscreteSupply) : FinitePlans := by
  intro c δ hc _ hδ hd R m _ hm u h hu _ hlist even hev f hf η hη
  let v : X := (hu.2.1 2 (by norm_num)).toLp u
  have hv : v =ᵐ[volume] u := (hu.2.1 2 (by norm_num)).coeFn_toLp
  have hv0 : 0 < ‖v‖ := by
    refine norm_pos_iff.mpr fun he => hu.1 (hv.symm.trans ?_)
    rw [he]
    exact Lp.coeFn_zero _ _ _
  obtain ⟨r,l,hr,hα,hl⟩ := special_list hv hf hv0 hc hm hlist
  obtain ⟨D,hD⟩ := H r hr l.sign l.signs ‖v‖ (δ/20) η hv0 (by positivity)
    (by linarith) hη m hm
  refine ⟨D.size,D.K 0,D.weights,hD.Kpos _,hD.anchor,fun i => hD.Kpos _,
    D.weights_sq.trans_lt hD.small,fun L hL => ?_⟩
  obtain ⟨P,hs,hp⟩ := D.layout hD hv0 hc hm hδ hd hα hl R hL
  obtain ⟨ha,hsep⟩ := D.centers_far P hs le_rfl
  exact ⟨D.centers P,D.signal P v,ha,hsep,
    fun he => D.principal_even P (hev he) hD.Keven,D.principal_ae P hv,hp⟩

theorem sharpDensity_of_discrete (H : DiscreteSupply) : SharpDensity :=
  sharpDensity_of_plans (fun _ _ _ C => Channels.realize C) (finitePlans_of_discrete H)

end SCSUpdate.SharpModel
