module

public import Lean_Code.Update.AmbientEdits
public import Lean_Code.Update.RankProof

@[expose] public section

/-! Discharge the category and analytic endpoints using only the two density
lemmas and the construction of the analytic template spaces. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace SCSUpdate.Density
variable {p : ℝ≥0∞} [Fact (1 ≤ p)]
variable {X : Type} [MetricSpace X] {ι : X → L ℝ p} {pos : Bool}

theorem Ambient.editable (A : Ambient pos ι) (hf : p < ∞) :
    Editable p.toReal {p.toReal} (raw ι) := by
  intro U ho hn
  obtain ⟨x,hx,hc,hy,R,hR⟩ := A.center hf ho hn
  refine ⟨x,hx,hc,hy,?_⟩
  intro s hs hsp J _ hJ
  obtain ⟨η,hη,h⟩ := A.accept hf hs hsp.le hx ho hR
  refine ⟨η,hη,?_⟩
  intro N a c ha ha' hc hc'
  obtain ⟨T,ht,hT⟩ := h N a c ha ha' hc hc'
  refine ⟨T,ht,?_⟩
  intro z hz hsep hev w hw hb hwtop hmw hws L ε he
  obtain ⟨ξ, hξ, V, hv, hm, hd⟩ := hT z hz hsep hev w hw hb hwtop hmw hws L ε he
  exact ⟨ξ,hξ,V,hv,hm,fun _ hr => hd _ (hJ hr)⟩

theorem Ambient.ordinary (A : Ambient pos ι) (L : LatticeDensity)
    (hp : 1 < p) (hf : p < ∞) : OrdinaryInputs ι := by
  constructor
  · have hr : 1 < p.toReal := by simpa using (ENNReal.toReal_lt_toReal (by simp) hf.ne).mpr hp
    have H := residual_ready L (A.realizes hf) (A.editable hf) hr
      (singleton_subset_iff.mpr (mem_Ioi.mpr hr)) ordConnected_singleton (.inr isClosed_singleton)
    filter_upwards [H,A.nz_residual hf] with x hx h0
    have hs := hx h0 p.toReal rfl
    unfold Ready at hs
    rw [ENNReal.ofReal_toReal hf.ne] at hs
    obtain ⟨i,g,hg,hn,h⟩ := hs
    have hgv : g = ι x := Lp.ext hg
    subst g
    exact ⟨hn,h⟩
  · apply Fixed.finite_tests hp hf _ A.iso
    intro x w hw
    apply A.lift
    intro he
    filter_upwards [Lp.coeFn_add (ι x) w, A.positive x he,hw] with t h₁ h₂ h₃
    rw [h₁,Pi.add_apply]
    exact add_nonneg h₂ h₃

theorem Ambient.sharp {ι : X → L ℝ 2} (A : Ambient pos ι) (S : SharpDensity) :
    HilbertTests ι := by
  have H : Realizes {2} (raw ι) := by simpa using A.realizes (by norm_num)
  have G : SharpEditable false (raw ι) := by
    intro U ho hn
    obtain ⟨x,hx,hc,hy,R,hR⟩ := A.center (by norm_num) ho hn
    refine ⟨x,hx,hc,hy,fun h => by contradiction,?_⟩
    simpa using A.accept (s := 2) (by norm_num) (by norm_num) (by norm_num) hx ho hR
  have h := residual_allSharp S H rfl G
  filter_upwards [h,A.nz_residual (by norm_num)] with x hx h0
  obtain ⟨v,hv,hn,hs⟩ := ready_of_allSharp hx (Lp.memLp (ι x)) h0
  have h' : v = ι x := Lp.ext hv
  subst v
  exact ⟨hn,hs⟩

theorem generic (L : LatticeDensity) (S : SharpDensity) : Goal.generic_generators := by
  apply generic_generators_of ordinaryAssembly hilbertAssembly
  exact ⟨fun p _ hp hf => ⟨(full p).ordinary L hp hf, (cone p).ordinary L hp hf⟩,
    (full 2).sharp S, (cone 2).sharp S⟩

theorem monotone (T : EntireSpaces) (S : SharpDensity) : Goal.asymptotically_monotone_iff :=
  asymptotically_monotone_iff_of rankInputsReal rankInputsComplex hilbertAssembly (even_selection S T)

end SCSUpdate.Density
