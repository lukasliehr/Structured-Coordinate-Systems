module

public import Lean_Code.Update.EntireAuxiliary
public import Lean_Code.Update.EntireCopies

@[expose] public section

/-! Admissibility of one prescribed separated edit. We use a common budget
for the disk bound, the real supremum and the finite exponent norm. -/

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace SCSUpdate.Density.Entire
variable {even : Bool} {N n : ℕ} {a t p B ε : ℝ} {c z : Fin N → ℝ}

structure Small (t : ℝ) (n : ℕ) (ε : ℝ) (F : ℂ → ℂ) (v : Raw) : Prop where
  disk : ∀ z : ℂ, ‖z‖ ≤ n → ‖F z‖ ≤ ε
  uniform : ∀ x, ‖v x‖ ≤ ε
  meas : AEStronglyMeasurable v volume
  lp : eLpNorm v (.ofReal t) volume ≤ .ofReal ε

namespace Small
variable {F G : ℂ → ℂ} {v w : Raw} {δ : ℝ} (h : Small t n ε F v)
include h

theorem mono (he : ε ≤ δ) : Small t n δ F v :=
  ⟨fun _ hz => (h.disk _ hz).trans he, fun x => (h.uniform x).trans he, h.meas,
    h.lp.trans (ENNReal.ofReal_le_ofReal he)⟩

theorem higher (ht : 0 < t) (htp : t ≤ p) : Small p n ε F v :=
  ⟨h.disk,h.uniform,h.meas, higher_bound ht htp (Eventually.of_forall h.uniform) h.lp⟩

theorem add (h' : Small t n δ G w) (ht : 1 ≤ t) : Small t n (ε+δ) (F+G) (v+w) := by
  refine ⟨fun z hz => (norm_add_le _ _).trans (add_le_add (h.disk z hz) (h'.disk z hz)),
    fun x => (norm_add_le _ _).trans (add_le_add (h.uniform x) (h'.uniform x)),
    h.meas.add h'.meas, ?_⟩
  rw [ENNReal.ofReal_add ((norm_nonneg _).trans (h.uniform 0))
    ((norm_nonneg _).trans (h'.uniform 0))]
  exact (eLpNorm_add_le (ENNReal.one_le_ofReal.mpr ht)).trans
    (add_le_add h.lp h'.lp)

end Small

namespace Seed
variable (T : Seed even)

def scaleF (a : ℝ) (F : ℂ → ℂ) := fun z => (a : ℂ) * F z

theorem scale_small (ht : 1 ≤ t) (n : ℕ) (he : 0 < ε) :
    ∃ η > 0, ∀ a : ℝ, |a-1| < η → Small t n ε (scaleF a T.F - T.F) (a • T.v - T.v) := by
  obtain ⟨B,hB,hT⟩ := T.good.bounded
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:ℂ) n).exists_bound_of_continuousOn
    T.good.diff.continuous.continuousOn
  let M := B + |C| + power t T.v
  have hp : 0 ≤ power t T.v := ENNReal.toReal_nonneg
  have hM : 0 < M := by unfold M; positivity
  refine ⟨ε/M, by positivity, fun a ha => ?_⟩
  have hh := ((lt_div_iff₀ hM).mp ha).le
  have hmt : MemLp (a • T.v - T.v) (.ofReal t) volume :=
    (((T.good.all.smul a).sub T.good.all).atReal ht)
  refine ⟨fun z hz => ?_, fun x => ?_, hmt.aestronglyMeasurable, ep_bound hmt ?_⟩
  · have hcz := hC z (Metric.mem_closedBall.mpr (by rwa [dist_zero_right]))
    have hle : ‖T.F z‖ ≤ M := by unfold M; linarith [le_abs_self C]
    rw [Pi.sub_apply, scaleF, ← sub_one_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left hle (abs_nonneg _)).trans hh
  · have hle : ‖T.v x‖ ≤ M := by unfold M; linarith [hT x,abs_nonneg C]
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← sub_one_mul, norm_mul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left hle (abs_nonneg _)).trans hh
  · rw [show a • T.v - T.v = (a-1) • T.v by rw [sub_smul, one_smul], power_smul]
    exact (mul_le_mul_of_nonneg_left (show power t T.v ≤ M by unfold M; linarith [abs_nonneg C])
      (abs_nonneg _)).trans hh

theorem scale_protect (n : ℕ) (ha : |a-1| ≤ cap (n+1)/4) :
    0 < a ∧ 1 + cap (n+1) ≤ (1 + cap n)*a := by
  have hc : cap n ≤ 1 := by simpa [cap] using cap_le (Nat.zero_le n)
  have hc' := cap_pos n
  rw [cap_succ] at ha ⊢
  constructor
  · linarith [(abs_le.mp ha).1]
  · nlinarith [(abs_le.mp ha).1, mul_le_mul_of_nonneg_left (abs_le.mp ha).1 hc'.le, mul_le_mul_of_nonneg_left hc hc'.le]

theorem accepts (n : ℕ) (ht : 1 ≤ t) (htp : t ≤ p) {J : Set ℝ}
    (hJ : IsCompact J) (hmin : ∀ p ∈ J, 1 ≤ p) {U : Set Raw}
    (hU : ∀ V : Seed even, Edit p n T V → V.v ∈ U) :
    Accepts t J even T.v U := by
  let δ := cap (n+1)/4
  have hd : 0 < δ := div_pos (cap_pos _) (by norm_num)
  obtain ⟨η₁,h1,hscale⟩ := T.scale_small ht n hd
  obtain ⟨η₂,h2,hcopies⟩ := T.copies_small ht n hd
  let η := min (min η₁ η₂) (min (δ/4) (1/2))
  have hη : 0 < η := by unfold η; positivity
  have hη₁ : η ≤ η₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hη₂ : η ≤ η₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hη₃ : η ≤ δ/4 := (min_le_right _ _).trans (min_le_left _ _)
  have hη₄ : η ≤ 1/2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨η,hη,?_⟩
  intro N a c ha hclose hc hcost
  obtain ⟨M,hM,hm⟩ := hcopies N c hc (hcost.trans_le hη₂)
  refine ⟨M,hM,?_⟩
  intro z hz hsep hev w hn hs hb hw ht' L ε he
  obtain ⟨ξ, hξ, F, v, hF, hsym, hD, hV, hL, herr⟩ :=
    move_aux even hη hη₄ ht n L hJ hmin hn hs hb hw ht' he
  have hA := hscale a (hclose.trans_le hη₁)
  obtain ⟨hdisk,hunif,hlp⟩ := hm z hz hsep
  have hB : Small t n δ (T.copiesF c z) (T.copies c z) :=
    ⟨hdisk,hunif,(T.regular_copies hc z).integrable.1,hlp⟩
  have hW : Small t n (4*η) F v :=
    ⟨fun u hu => (hD _ hu).trans (by linarith), fun x => (hV x).trans (by linarith),
      hF.integrable.1,hL⟩
  have hsmall := (((hA.add hB ht).add hW ht).mono
    (show δ + δ + 4*η ≤ cap (n+1) by unfold δ at *; linarith)).higher
      (zero_lt_one.trans_le ht) htp
  obtain ⟨ha',hprotect⟩ := scale_protect n (show |a-1| ≤ cap (n+1)/4 by
    change |a-1| ≤ δ
    linarith)
  let V : Seed even := {
    F := scaleF a T.F + T.copiesF c z + F
    v := principal T.v a c z + v
    good := ((T.good.scale ha).add (T.regular_copies hc z)).add hF
    pos := fun x => add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (mul_pos ha' (T.pos x)) (T.copies_nonneg hc z x)) (hF.nonneg x)
    symm := fun h x => by simp only [Pi.add_apply, hev h x, hsym h x] }
  have edit : Edit p n T V := by
    have hcomplex : V.F - T.F = (scaleF a T.F - T.F) + T.copiesF c z + F := by
      change scaleF a T.F + T.copiesF c z + F - T.F = _
      abel
    have hr : V.v - T.v = (a • T.v - T.v) + T.copies c z + v := by
      change a • T.v + T.copies c z + v - T.v = _
      abel
    rw [← hcomplex, ← hr] at hsmall
    refine ⟨hsmall.disk,hsmall.uniform,hsmall.lp,fun x => ?_⟩
    have hh : a * T.v x ≤ V.v x :=
      (le_add_of_nonneg_right (T.copies_nonneg hc z x)).trans
        (le_add_of_nonneg_right (hF.nonneg x))
    calc
      _ ≤ ((1 + cap n)*a) * T.v x :=
        mul_le_mul_of_nonneg_right hprotect (T.good.nonneg x)
      _ ≤ (1 + cap n) * V.v x := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hh (add_nonneg zero_le_one (cap_pos _).le)
  refine ⟨ξ,hξ,V.v,hU V edit,V.good.integrable.1,fun p hp => ?_⟩
  have eq : (fun x => V.v x - (principal T.v a c z x + auxiliary even ξ w x)) =
      v - auxiliary even ξ w := by
    funext x
    simp only [V, Pi.add_apply, Pi.sub_apply, add_sub_add_left_eq_sub]
  rw [eq]
  exact herr p hp

end Seed
end SCSUpdate.Density.Entire
