module

public import Lean_Code.Update.RankProofMasks
public import Lean_Code.Update.GapSmooth

@[expose] public section

/-!
The approximately fixed subspaces. Only represented functionals are used. Smoothness
in the two conjugate exponents supplies both directions of the norming map identity.
-/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology ComplexConjugate
open PositiveBiorthogonal (pairing pairingCLM pairingCLM_apply representedFunctional
  representedFunctional_apply norm_representedFunctional norm_pairing_le)
namespace SCSUpdate.RankProof
variable {𝕜 : Type} [RCLike 𝕜] {p q : ℝ≥0∞} [Fact (1 ≤ p)]
variable {l : Filter ℕ}

private theorem smooth_unique_unit (hp : 1 < p) (hf : p < ∞)
    {x : L 𝕜 p} (hx : ‖x‖ = 1)
    {f : L 𝕜 p →L[𝕜] 𝕜} {g : ℕ → L 𝕜 p →L[𝕜] 𝕜}
    (hfx : RCLike.re (f x) = ‖f‖)
    {b : ℕ → ℝ} (hb : ∀ n, ‖g n‖ ≤ b n) (hb' : Tendsto b l (𝓝 ‖f‖))
    (hlim : Tendsto (fun n => RCLike.re (g n x)) l (𝓝 ‖f‖)) :
    Tendsto g l (𝓝 f) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  let δ := (ε/2)/(‖f‖+1)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨t, ht, h⟩ := lp_smooth (𝕜 := 𝕜) hp hf hd
  have ha : ‖f‖ * (2+δ*t) - ‖f‖ - ‖f‖ < (ε*3/4) * t := by
    have hh : ‖f‖ * δ < ε * 3 / 4 := by
      have hh := (div_mul_cancel₀ (ε/2) (by positivity : ‖f‖+1 ≠ 0))
      unfold δ at *
      nlinarith
    nlinarith [mul_lt_mul_of_pos_right hh ht]
  have hm := (((hb'.max (tendsto_const_nhds (x := ‖f‖))).mul_const (2+δ*t)).sub hlim).sub_const ‖f‖
  rw [max_self] at hm
  filter_upwards [(tendsto_order.mp hm).2 _ ha] with n hn
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_of_unit_norm
    (by positivity : 0 ≤ ε * 3 / 4) ?_) (by linarith)
  intro z hz
  let a := PositiveBiorthogonal.normingPhase ((g n-f) z)
  let y := a • z
  have hy : ‖y‖ ≤ 1 := by
    rw [show y = a • z from rfl, norm_smul, hz, mul_one]
    exact PositiveBiorthogonal.norm_normingPhase_le _
  have heq : RCLike.re (g n y) - RCLike.re (f y) = ‖(g n-f) z‖ := by
    rw [← map_sub, ← sub_apply, show y = a • z from rfl, map_smul,
      smul_eq_mul, mul_comm, PositiveBiorthogonal.mul_normingPhase, RCLike.ofReal_re]
  let M := max (b n) ‖f‖
  have hM : 0 ≤ M := (norm_nonneg _).trans (le_max_right _ _)
  have hg (u) : RCLike.re (g n u) ≤ M * ‖u‖ :=
    (RCLike.re_le_norm _).trans (((g n).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right ((hb n).trans (le_max_left _ _)) (norm_nonneg _)))
  have hh (u) : RCLike.re (f u) ≤ M * ‖u‖ :=
    (RCLike.re_le_norm _).trans ((f.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
  have hu := add_le_add (hg (x+t • y)) (hh (x-t • y))
  rw [← mul_add, map_add, map_add, map_sub, map_sub, (g n).map_smul_of_tower,
    f.map_smul_of_tower, RCLike.real_smul_eq_coe_mul, RCLike.real_smul_eq_coe_mul,
    RCLike.re_ofReal_mul, RCLike.re_ofReal_mul, hfx] at hu
  have hv := hu.trans (mul_le_mul_of_nonneg_left (h _ _ hx hy) hM)
  change M * (2+δ*t) - RCLike.re (g n x) - ‖f‖ < ε*3/4*t at hn
  rw [← heq]
  apply le_of_mul_le_mul_left _ ht
  linarith

private theorem smooth_unique (hp : 1 < p) (hf : p < ∞)
    {x : L 𝕜 p} (hx : x ≠ 0)
    {f : L 𝕜 p →L[𝕜] 𝕜} {g : ℕ → L 𝕜 p →L[𝕜] 𝕜}
    (hfx : RCLike.re (f x) = ‖x‖ * ‖f‖)
    {b : ℕ → ℝ} (hb : ∀ n, ‖g n‖ ≤ b n) (hb' : Tendsto b l (𝓝 ‖f‖))
    (hlim : Tendsto (fun n => g n x) l (𝓝 (f x))) :
    Tendsto g l (𝓝 f) := by
  have hn := norm_ne_zero_iff.mpr hx
  have ht := (RCLike.continuous_re.tendsto _).comp hlim
  have h := ht.const_mul ‖x‖⁻¹
  rw [hfx, inv_mul_cancel_left₀ hn] at h
  have he (A : L 𝕜 p →L[𝕜] 𝕜) :
      RCLike.re (A (‖x‖⁻¹ • x)) = ‖x‖⁻¹ * RCLike.re (A x) := by
    rw [A.map_smul_of_tower, RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul]
  refine smooth_unique_unit hp hf (x := ‖x‖⁻¹ • x) ?_ ?_ hb hb' ?_
  · rw [norm_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hn]
  · rw [he, hfx, inv_mul_cancel_left₀ hn]
  · simp only [he]
    exact h


section Kernel
variable {X Y : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]
  [NormedSpace 𝕜 X] [NormedSpace 𝕜 Y]

def limKernel (l : Filter ℕ) (T : ℕ → X →L[𝕜] Y) : Submodule 𝕜 X where
  carrier := {x | Tendsto (fun n => T n x) l (𝓝 0)}
  zero_mem' := by simp; exact tendsto_const_nhds
  add_mem' := by
    intro x y hx hy
    change Tendsto _ _ _ at hx hy
    simp only [Set.mem_ofPred, map_add]
    simpa only [add_zero] using hx.add hy
  smul_mem' := by
    intro c x hx
    change Tendsto _ _ _ at hx
    simp only [Set.mem_ofPred, map_smul]
    simpa only [smul_zero] using hx.const_smul c

theorem limKernel_closed (T : ℕ → X →L[𝕜] Y) (hb : ∀ᶠ n in l, ‖T n‖ ≤ 3) :
    IsClosed (limKernel l T : Set X) := by
  apply isClosed_of_closure_subset
  intro x hx
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.mp hx (ε/6) (by positivity)
  change Tendsto (fun n => T n y) l (𝓝 0) at hy
  filter_upwards [hb, Metric.tendsto_nhds.mp hy (ε/2) (by positivity)] with n hn hyn
  rw [dist_zero_right] at hyn ⊢
  rw [dist_eq_norm] at hd
  have hh := ((T n).le_opNorm (x-y)).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
  rw [map_sub] at hh
  linarith [norm_sub_norm_le (T n x) (T n y)]

end Kernel

def AsymBound (l : Filter ℕ) (Q : ℕ → L 𝕜 p →L[𝕜] L 𝕜 p) : Prop :=
  ∃ b : ℕ → ℝ, (∀ n, ‖Q n‖ ≤ b n) ∧ Tendsto b l (𝓝 1)

def fixed (l : Filter ℕ) (Q : ℕ → L 𝕜 p →L[𝕜] L 𝕜 p) :=
  limKernel l (fun n => Q n - ContinuousLinearMap.id 𝕜 _)

theorem mem_fixed {Q : ℕ → L 𝕜 p →L[𝕜] L 𝕜 p} {x : L 𝕜 p} :
    x ∈ fixed l Q ↔ Tendsto (fun n => Q n x) l (𝓝 x) := by
  change Tendsto (fun n => Q n x - x) l (𝓝 0) ↔ _
  exact tendsto_sub_nhds_zero_iff

namespace AsymBound
variable {Q : ℕ → L 𝕜 p →L[𝕜] L 𝕜 p} (h : AsymBound l Q)
include h

theorem bounded : ∀ᶠ n in l, ‖Q n‖ ≤ 2 := by
  obtain ⟨b, hb, ht⟩ := h
  filter_upwards [(tendsto_order.mp ht).2 2 (by norm_num)] with n hn
  exact (hb n).trans hn.le

theorem vary {x : L 𝕜 p} {z : ℕ → L 𝕜 p} (ht : Tendsto z l (𝓝 x)) :
    Tendsto (fun n => Q n (z n) - Q n x) l (𝓝 0) := by
  apply squeeze_zero_norm' _ (show Tendsto (fun n => 2 * ‖z n - x‖) l (𝓝 0) by
    simpa only [mul_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp ht).const_mul 2)
  filter_upwards [h.bounded] with n hn
  rw [← map_sub]
  exact ((Q n).le_opNorm _).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))

theorem vary_iff {x y : L 𝕜 p} {z : ℕ → L 𝕜 p} (ht : Tendsto z l (𝓝 x)) :
    Tendsto (fun n => Q n (z n)) l (𝓝 y) ↔ Tendsto (fun n => Q n x) l (𝓝 y) := by
  constructor
  · intro hh
    simpa only [sub_sub_cancel, sub_zero] using hh.sub (h.vary ht)
  · intro hh
    simpa only [sub_add_cancel, zero_add] using (h.vary ht).add hh

theorem closed : IsClosed (fixed l Q : Set (L 𝕜 p)) := by
  apply limKernel_closed
  filter_upwards [h.bounded] with n hn
  apply (norm_sub_le _ _).trans
  linarith [ContinuousLinearMap.norm_id_le (𝕜 := 𝕜) (E := L 𝕜 p)]

theorem norm_le [l.NeBot] {x y : L 𝕜 p} (ht : Tendsto (fun n => Q n x) l (𝓝 y)) :
    ‖y‖ ≤ ‖x‖ := by
  obtain ⟨b, hb, ht'⟩ := h
  simpa only [one_mul] using le_of_tendsto_of_tendsto' ht.norm (ht'.mul_const ‖x‖)
    (fun n => ((Q n).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hb n) (norm_nonneg _)))

omit h in
theorem nested {Q' : ℕ → L 𝕜 p →L[𝕜] L 𝕜 p} (h' : AsymBound l Q')
    (hh : ∀ᶠ n in l, ∀ x, Q' n (Q n x) = Q n x) : fixed l Q ≤ fixed l Q' := by
  intro x hx
  have ht := mem_fixed.mp hx
  exact mem_fixed.mpr ((h'.vary_iff ht).mp (ht.congr' (hh.mono fun _ he => (he x).symm)))

end AsymBound


section Duality
variable [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q]
variable {Q : ℕ → L 𝕜 p →L[𝕜] L 𝕜 p}

def defect (A : L 𝕜 p →L[𝕜] L 𝕜 p) :
    L 𝕜 q →L[𝕜] L 𝕜 p →L[𝕜] 𝕜 :=
  ((pairingCLM (𝕜 := 𝕜) (p := p) (q := q)).comp A).flip -
    (pairingCLM (𝕜 := 𝕜) (p := p) (q := q)).flip

private theorem defect_eq (A : L 𝕜 p →L[𝕜] L 𝕜 p) (g : L 𝕜 q) :
    defect A g = (representedFunctional g).comp A - representedFunctional g := rfl

private theorem norm_defect (A : L 𝕜 p →L[𝕜] L 𝕜 p) (h : ‖A‖ ≤ 2) :
    ‖defect (q := q) A‖ ≤ 3 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  rw [defect_eq]
  apply (norm_sub_le _ _).trans
  apply (add_le_add_left (ContinuousLinearMap.opNorm_comp_le _ _) _).trans
  rw [norm_representedFunctional]
  nlinarith [norm_nonneg x]

private theorem rep_unique {x : L 𝕜 p} (hx : x ≠ 0) {y : L 𝕜 q}
    (hy : ‖y‖ = ‖x‖ ^ (p.toReal-1)) (hxy : pairing x y = (‖x‖ ^ p.toReal : ℝ))
    (hp : 1 < p) (hf : p < ∞)
    {g : ℕ → L 𝕜 p →L[𝕜] 𝕜} {b : ℕ → ℝ} (hb : ∀ n, ‖g n‖ ≤ b n)
    (hb' : Tendsto b l (𝓝 ‖y‖)) (hlim : Tendsto (fun n => g n x) l (𝓝 (pairing x y))) :
    Tendsto g l (𝓝 (representedFunctional y)) := by
  apply smooth_unique hp hf hx _ hb
  · rw [norm_representedFunctional]
    exact hb'
  · rw [representedFunctional_apply]
    exact hlim
  · rw [norm_representedFunctional, representedFunctional_apply, hxy, RCLike.ofReal_re, hy,
      mul_comm, ← Real.rpow_add_one (norm_ne_zero_iff.mpr hx), sub_add_cancel]

theorem AsymBound.dualPair (h : AsymBound l Q) (hp : 1 < p) (hf : p < ∞)
    (hq : 1 < q) (hqf : q < ∞) :
    DualPair (fixed l Q) (limKernel l (fun n => defect (q := q) (Q n))) := by
  obtain ⟨b, hb, ht⟩ := h
  have ha : AsymBound l Q := ⟨b,hb,ht⟩
  refine ⟨hf.ne, hqf.ne, ENNReal.HolderConjugate.toReal_of_ne_top hf.ne hqf.ne, ha.closed,
    limKernel_closed _ (ha.bounded.mono fun _ hn => norm_defect _ hn), ?_, ?_⟩
  · rintro f ⟨x, hx, he⟩
    obtain ⟨y, heq, hy, hxy⟩ := J_memLp hf.ne hqf.ne x
    refine ⟨y, ?_, heq.trans (he.mono fun _ e => congrArg (J p.toReal) e)⟩
    by_cases hz : x = 0
    · have hy' : y = 0 := by
        apply Lp.ext
        refine heq.trans ?_
        simp [hz, Function.comp_def]
        exact EventuallyEq.symm (Lp.coeFn_zero 𝕜 p volume)
      rw [hy']
      exact Submodule.zero_mem _
    let g (n : ℕ) := (representedFunctional y).comp (Q n)
    have hlim : Tendsto (fun n => g n x) l (𝓝 (pairing x y)) := by
      rw [← representedFunctional_apply]
      exact ((representedFunctional y).continuous.tendsto x).comp (mem_fixed.mp hx)
    have hb' (n) : ‖g n‖ ≤ ‖y‖ * b n := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      rw [norm_representedFunctional]
      exact mul_le_mul_of_nonneg_left (hb n) (norm_nonneg _)
    have hm := rep_unique hz hy hxy hp hf hb'
      (by simpa only [mul_one] using ht.const_mul ‖y‖) hlim
    exact tendsto_sub_nhds_zero_iff.mpr hm
  · rintro f ⟨x, hx, he⟩
    obtain ⟨y, heq, hy, hxy⟩ := J_memLp hqf.ne hf.ne x
    refine ⟨y, ?_, heq.trans (he.mono fun _ e => congrArg (J q.toReal) e)⟩
    by_cases hz : x = 0
    · have hy' : y = 0 := by
        apply Lp.ext
        refine heq.trans ?_
        simp [hz, Function.comp_def]
        exact EventuallyEq.symm (Lp.coeFn_zero 𝕜 p volume)
      rw [hy']
      exact Submodule.zero_mem _
    let g (n : ℕ) := representedFunctional (p := q) (Q n y)
    have hlim : Tendsto (fun n => g n x) l (𝓝 (pairing x y)) := by
      change Tendsto (fun n => defect (Q n) x) l (𝓝 0) at hx
      have hh := ((ContinuousLinearMap.apply 𝕜 𝕜 y).continuous.tendsto _).comp hx
      change Tendsto (fun n => representedFunctional x (Q n y) - representedFunctional x y)
        l (𝓝 (0:𝕜)) at hh
      simp only [g, representedFunctional_apply, PositiveBiorthogonal.pairing_comm x]
      simpa only [representedFunctional_apply] using tendsto_sub_nhds_zero_iff.mp hh
    have hb' (n) : ‖g n‖ ≤ b n * ‖y‖ := by
      unfold g
      rw [norm_representedFunctional]
      exact ((Q n).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hb n) (norm_nonneg _))
    have hm := rep_unique hz hy hxy hq hqf hb'
      (by simpa only [one_mul] using ht.mul_const ‖y‖) hlim
    rw [mem_fixed, tendsto_iff_norm_sub_tendsto_zero]
    have hn (n) : ‖g n - representedFunctional y‖ = ‖Q n y - y‖ := by
      rw [← norm_representedFunctional (p := q) (Q n y-y)]
      unfold g representedFunctional
      rw [map_sub]
    simpa only [hn] using tendsto_iff_norm_sub_tendsto_zero.mp hm

end Duality


structure Interior (p : ℝ≥0∞) : Prop where
  hp : 1 < p
  hf : p < ∞
  h2 : p.toReal ≠ 2

omit [Fact (1 ≤ p)] in
theorem Interior.conj (h : Interior p) :
    ∃ q, 1 < q ∧ q < ∞ ∧ ENNReal.HolderConjugate p q := by
  obtain ⟨q, hq⟩ := PositiveBiorthogonal.Basic.conjugate_exists h.hp.le
  let hc := PositiveBiorthogonal.Basic.conjugate_instance hq
  exact ⟨q, (ENNReal.HolderConjugate.lt_top_iff_one_lt p q).mp h.hf,
    (ENNReal.HolderConjugate.lt_top_iff_one_lt q p).mpr h.hp, hc⟩

namespace AsymBound
variable {Q : ℕ → L 𝕜 p →L[𝕜] L 𝕜 p} (h : AsymBound l Q)
  (hp : Interior p) {u v w : ℝ → 𝕜}
include h hp

theorem cut (hv : InSpace (fixed l Q) v)
    (hu : InSpace (fixed l Q) u) (hw : InSpace (fixed l Q) w) :
    InSpace (fixed l Q) (fun x => if ‖w x‖ < ‖u x‖ then v x else 0) := by
  obtain ⟨q, hq, hf, hc⟩ := hp.conj
  let : Fact (1 ≤ q) := ⟨hq.le⟩
  exact (h.dualPair hp.hp hp.hf hq hf).cut hp.h2 hv hu hw

theorem phase_mem (hu : InSpace (fixed l Q) u) (hw : InSpace (fixed l Q) w) :
    InSpace (fixed l Q) (fun x => ‖u x‖ • ph (w x)) := by
  obtain ⟨q, hq, hf, hc⟩ := hp.conj
  let : Fact (1 ≤ q) := ⟨hq.le⟩
  exact (h.dualPair hp.hp hp.hf hq hf).phase_mem hp.h2 hu hw

/-- A fixed piece of a vector killed by the limiting projection must vanish. -/
theorem no_part [l.NeBot] {x y : L 𝕜 p} (hx : x ∈ fixed l Q)
    (hy : Tendsto (fun n => Q n y) l (𝓝 0)) (he : ∀ᵐ t, x t = 0 ∨ x t = y t) :
    x = 0 := by
  obtain ⟨q, hq, hf, hc⟩ := hp.conj
  let : Fact (1 ≤ q) := ⟨hq.le⟩
  obtain ⟨z, heq, -, hpair⟩ := J_memLp hp.hf.ne hf.ne x
  have hh := (h.dualPair hp.hp hp.hf hq hf).fwd (InSpace.coe hx)
  have hz : Tendsto (fun n => defect (Q n) z) l (𝓝 0) := (hh.cong heq.symm).to_mem
  have he' : pairing x z = pairing y z := by
    apply integral_congr_ae
    filter_upwards [he, heq] with t ht ht'
    rcases ht with ht | ht
    · simp [ht', ht]
    · rw [ht]
  have hl := ((ContinuousLinearMap.apply 𝕜 𝕜 y).continuous.tendsto _).comp hz
  change Tendsto (fun n => representedFunctional z (Q n y) - representedFunctional z y)
    l (𝓝 (0:𝕜)) at hl
  have hu := ((representedFunctional z).continuous.tendsto _).comp hy
  have h0 := tendsto_nhds_unique (tendsto_sub_nhds_zero_iff.mp hl) hu
  rw [map_zero, representedFunctional_apply, ← he', hpair] at h0
  by_contra hn
  exact RCLike.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (norm_pos_iff.mpr hn) _).ne' h0

end AsymBound
