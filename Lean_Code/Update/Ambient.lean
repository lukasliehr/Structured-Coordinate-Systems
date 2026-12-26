module

public import Lean_Code.Update.Fixed
public import Lean_Code.Update.BaireSharp
public import Lean_Code.Update.EntireNorm

@[expose] public section

/-! The two ordinary generator spaces and compactly supported dense centers. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace SCSUpdate.Density
variable {p : ℝ≥0∞} [Fact (1 ≤ p)]
variable {X : Type} [MetricSpace X] {ι : X → L ℝ p} {pos : Bool}

def raw (ι : X → L ℝ p) (x : X) : Raw := ι x

structure Ambient (pos : Bool) (ι : X → L ℝ p) : Prop where
  iso : Isometry ι
  positive : ∀ x, pos = true → ∀ᵐ t : ℝ, 0 ≤ ι x t
  lift : ∀ v : L ℝ p, (pos = true → ∀ᵐ t : ℝ, 0 ≤ v t) → ∃ x, ι x = v

lemma full (p : ℝ≥0∞) [Fact (1 ≤ p)] : Ambient (p := p) false id :=
  ⟨isometry_id, fun _ h => by contradiction, fun v _ => ⟨v,rfl⟩⟩

lemma cone (p : ℝ≥0∞) [Fact (1 ≤ p)] : Ambient true (fun x : Cone p => x.val) :=
  ⟨fun _ _ => rfl, fun v _ => v.property, fun v h => ⟨⟨v,h rfl⟩,rfl⟩⟩

namespace Ambient
variable (A : Ambient pos ι)
include A

lemma realizes (hf : p < ∞) : Realizes {p.toReal} (raw ι) := by
  constructor
  · rintro x r (rfl : r = p.toReal)
    rw [ENNReal.ofReal_toReal hf.ne]
    exact Lp.memLp _
  · intro J _ hJ x ε he
    filter_upwards [Metric.ball_mem_nhds x he] with y hy r hr
    rw [show r = p.toReal from hJ hr, power, ENNReal.ofReal_toReal hf.ne]
    change (eLpNorm ((ι y : Raw) - (ι x : Raw)) p volume).toReal < ε
    rwa [← Lp.dist_def, A.iso.dist_eq]

lemma nonzero_open (hf : p < ∞) {U : Set X} (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ x ∈ U, ι x ≠ 0 := by
  obtain ⟨x,hx⟩ := hne
  by_cases h : ι x = 0
  · obtain ⟨ε,he,hball⟩ := Metric.isOpen_iff.mp ho x hx
    obtain ⟨w, hw, hw', -⟩ := Fixed.bump hf (half_pos he) one_pos ∅
    obtain ⟨y,hy⟩ := A.lift w (fun _ => hw')
    refine ⟨y, hball ?_, ?_⟩
    · rw [Metric.mem_ball, ← A.iso.dist_eq, hy, h, dist_zero_right, hw]
      exact half_lt_self he
    · rw [hy]
      exact norm_pos_iff.mp (hw.symm ▸ half_pos he)
  · exact ⟨x,hx,h⟩

lemma nz_residual (hf : p < ∞) : ∀ᶠ x in residual X, ¬ raw ι x =ᵐ[volume] 0 := by
  have hd : Dense {x | ι x ≠ 0} := by
    refine dense_iff_inter_open.mpr fun U hU hne => ?_
    obtain ⟨x,hx,h⟩ := A.nonzero_open hf hU hne
    exact ⟨x,hx,h⟩
  have op : IsOpen {x | ι x ≠ 0} := isOpen_ne_fun A.iso.continuous continuous_const
  exact Filter.mem_of_superset (residual_of_dense_open op hd)
    (fun x hx he => hx (Lp.eq_zero_iff_ae_eq_zero.mpr he))

lemma center (hf : p < ∞) {U : Set X} (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ x ∈ U, Center (raw ι x) ∧ Cyclic (raw ι x) ∧
      ∃ R : ℝ, ∀ᵐ t, R < |t| → ι x t = 0 := by
  obtain ⟨x,hx,hn⟩ := A.nonzero_open hf ho hne
  obtain ⟨ε,he,hball⟩ := Metric.isOpen_iff.mp ho x hx
  obtain ⟨f,u,hs,hu,hd⟩ := approx_continuous hf (ι x) (lt_min he (norm_pos_iff.mpr hn))
  let v := if pos then Lp.posPart u else u
  let g : Raw := if pos then fun t => max (f t) 0 else f
  have hvg : (v : Raw) =ᵐ[volume] g := by
    unfold v g
    split
    · filter_upwards [Lp.coeFn_posPart u,hu] with t ht ht'
      rw [ht,ht']
    · exact hu
  have hv : AllLp g := by
    intro t _
    have H : MemLp f t volume := f.continuous.memLp_of_hasCompactSupport hs
    unfold g
    split
    · exact H.pos_part
    · exact H
  have close : ‖ι x - v‖ ≤ ‖ι x - u‖ := by
    unfold v
    split
    · rename_i h
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [Lp.coeFn_sub (ι x) (Lp.posPart u), Lp.coeFn_posPart u,
        Lp.coeFn_sub (ι x) u, A.positive x h] with t h₁ h₂ h₃ ht
      rw [h₁,h₃,Pi.sub_apply,Pi.sub_apply,h₂,Real.norm_eq_abs, Real.norm_eq_abs]
      simpa only [max_eq_left ht] using abs_max_sub_max_le_abs (ι x t) (u t) 0
    · exact le_rfl
  have hv0 : v ≠ 0 := by
    intro e
    rw [e,sub_zero] at close
    exact ((lt_min_iff.mp hd).2).not_ge close
  obtain ⟨y,hy⟩ := A.lift v (by
    intro hp
    filter_upwards [hvg] with t ht
    rw [ht]
    simp [g,hp])
  have hyU : y ∈ U := by
    apply hball
    rw [Metric.mem_ball, dist_comm, ← A.iso.dist_eq, hy, dist_eq_norm]
    exact close.trans_lt (lt_min_iff.mp hd).1
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hs.isCompact.isBounded
  have hsupp : ∀ᵐ t, R < |t| → raw ι y t = 0 := by
    unfold raw
    rw [hy]
    filter_upwards [hvg] with t ht ht'
    have hz : f t = 0 := by
      by_contra h
      have hh := hR (subset_tsupport _ (Function.mem_support.mpr h))
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hh
      exact ht'.not_ge hh
    rw [ht]
    unfold g
    split <;> simp [hz]
  have nz : ¬ raw ι y =ᵐ[volume] 0 := by
    unfold raw
    rw [hy]
    exact fun h => hv0 (Lp.eq_zero_iff_ae_eq_zero.mpr h)
  refine ⟨y,hyU,⟨nz,?_,?_⟩,cyclic_compact nz hsupp,R,hsupp⟩
  · intro r hr
    unfold raw
    rw [hy]
    exact (hv r hr).ae_eq hvg.symm
  · intro e he
    exact ⟨R, hsupp.mono fun t ht h => by rw [ht h, abs_zero]; exact he⟩
end Ambient
end SCSUpdate.Density
