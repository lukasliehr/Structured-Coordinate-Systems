module

public import Lean_Code.Update.HilbertAssemblyBlocks

@[expose] public section

/-! Compactly supported targets and the finite-dimensional space from
previous visits. When a target is already spanned we can append a block
using a fresh unit interval. The error at that target remains zero. -/
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter StructuredBases
open scoped ENNReal Topology RealInnerProductSpace
namespace SCSUpdate.Hilbert

def window (r : ℝ) : Submodule ℝ X where
  carrier := {x | ∀ᵐ t : ℝ, r < |t| → x t = 0}
  zero_mem' := by
    filter_upwards [Lp.coeFn_zero (E := ℝ) (p := 2) (μ := (volume : Measure ℝ))]
      with t ht using fun _ => ht
  add_mem' {x y} hx hy := by
    filter_upwards [hx, hy, Lp.coeFn_add x y] with t h₁ h₂ h₃
    intro ht
    rw [h₃, Pi.add_apply, h₁ ht, h₂ ht, add_zero]
  smul_mem' a x hx := by
    filter_upwards [hx, Lp.coeFn_smul a x] with t h₁ h₂
    intro ht
    rw [h₂, Pi.smul_apply, h₁ ht, smul_zero]

theorem window_mono : Monotone window := by
  intro r s hrs f hf
  change ∀ᵐ t : ℝ, s < |t| → f t = 0
  filter_upwards [hf] with t ht using fun h => ht (hrs.trans_lt h)

theorem disjoint_orth {r : ℝ} {x y : X} (hx : x ∈ window r)
    (hy : ∀ᵐ t : ℝ, y t ≠ 0 → r < |t|) : ⟪x,y⟫ = 0 := by
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [hx, hy] with t ht ht'
  by_cases h : y t = 0
  · rw [h, inner_zero_right, Pi.zero_apply]
  · rw [ht (ht' h), inner_zero_left, Pi.zero_apply]

/-- A countable dense list of targets with bounded supports. -/
theorem targets : ∃ w : ℕ → X, DenseRange w ∧ ∀ k, ∃ r, w k ∈ window r := by
  let S : Set X := {x | ∃ r, x ∈ window r}
  have hd : Dense S := by
    rw [Metric.dense_iff]
    intro x ε hε
    obtain ⟨f, hf, he, _, hm⟩ :=
      (Lp.memLp x).exists_hasCompactSupport_eLpNorm_sub_le (by simp)
        (ENNReal.ofReal_pos.mpr (half_pos hε)).ne'
    obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hf.isCompact.isBounded
    refine ⟨hm.toLp f, ?_, r, ?_⟩
    · rw [Metric.mem_ball, dist_comm, Lp.dist_def]
      have h : (x : ℝ → ℝ) - (hm.toLp f : ℝ → ℝ) =ᵐ[volume] (x : ℝ → ℝ) - f :=
        EventuallyEq.rfl.sub hm.coeFn_toLp
      rw [eLpNorm_congr_ae h]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_lt
        ((ENNReal.toReal_ofReal (half_pos hε).le).trans_lt (half_lt_self hε))
    · filter_upwards [hm.coeFn_toLp] with t ht
      intro ht'
      rw [ht]
      by_contra hn
      have h := hr (subset_tsupport f (Function.mem_support.mpr hn))
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at h
      exact ht'.not_ge h
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  let : Nonempty S := ⟨⟨0, 0, (window _).zero_mem⟩⟩
  let u := TopologicalSpace.denseSeq S
  exact ⟨fun i => (u i).val, hd.denseRange_val.comp (TopologicalSpace.denseRange_denseSeq S)
    continuous_subtype_val, fun i => (u i).property⟩

structure State where
  E : Submodule ℝ X
  finite : FiniteDimensional ℝ E
  radius : ℝ
  pos : 0 ≤ radius
  support : E ≤ window radius

attribute [instance] State.finite

namespace State

def start : State := ⟨⊥, inferInstance, 0, le_rfl, bot_le⟩

def distSq (s : State) (w : X) : ℝ := ‖w - s.E.starProjection w‖ ^ 2

theorem distSq_le (s : State) (w : X) {x : X} (hx : x ∈ s.E) :
    s.distSq w ≤ ‖w - x‖ ^ 2 := by
  have he := ortho_sq (Submodule.starProjection_inner_eq_zero w _
    (s.E.sub_mem (s.E.starProjection_apply_mem w) hx))
  rw [sub_add_sub_cancel] at he
  unfold distSq
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans_eq he.symm

theorem distSq_anti {s t : State} (h : s.E ≤ t.E) (w : X) : t.distSq w ≤ s.distSq w :=
  t.distSq_le w (h (s.E.starProjection_apply_mem w))

theorem spare (s : State) : ∃ f : X, ‖f‖ = 1 ∧ f ∈ window (s.radius + 1) ∧
    ∀ x ∈ s.E, ⟪x,f⟫ = 0 := by
  let V := Set.Ioc s.radius (s.radius + 1)
  have hV : MeasurableSet V := measurableSet_Ioc
  have hf : volume V ≠ ∞ := measure_Ioc_lt_top.ne
  let f : X := indicatorConstLp 2 hV hf (1 : ℝ)
  have he : f =ᵐ[volume] V.indicator (fun _ => (1 : ℝ)) := indicatorConstLp_coeFn
  have hs : ∀ᵐ t : ℝ, f t ≠ 0 → t ∈ V := by
    filter_upwards [he] with t ht
    intro hn
    by_contra h
    exact hn (ht.trans (Set.indicator_of_notMem h _))
  refine ⟨f, ?_, ?_, fun x hx => disjoint_orth (s.support hx) ?_⟩
  · unfold f
    rw [norm_indicatorConstLp (by simp) (by simp), Real.volume_real_Ioc_of_le (by linarith)]
    simp
  · filter_upwards [hs] with t ht
    intro h
    by_contra hn
    have hu := ht hn
    rw [abs_of_pos (s.pos.trans_lt hu.1)] at h
    exact h.not_ge hu.2
  · filter_upwards [hs] with t ht using fun hn => (ht hn).1.trans_le (le_abs_self _)

theorem target (s : State) {w : X} (hw : ∃ r, w ∈ window r) (j : ℕ) :
    ∃ (R : ℕ) (f : X), 0 < R ∧ s.radius + j < R ∧ Target R f ∧
      (∀ x ∈ s.E, ⟪x,f⟫ = 0) ∧
      ‖w - s.E.starProjection w‖ • f = w - s.E.starProjection w := by
  obtain ⟨r, hr⟩ := hw
  obtain ⟨R, hR⟩ := exists_nat_gt (max (s.radius + j) (max r (s.radius + 1)))
  obtain ⟨hj, h⟩ := max_lt_iff.mp hR
  obtain ⟨hr', hs'⟩ := max_lt_iff.mp h
  have hp : 0 < R := by exact_mod_cast (show (0 : ℝ) < R by linarith [s.pos])
  let y := w - s.E.starProjection w
  by_cases hy : y = 0
  · obtain ⟨f, hf, hfs, ho⟩ := s.spare
    exact ⟨R, f, hp, hj, ⟨hf, window_mono hs'.le hfs⟩, ho, by change ‖y‖ • f = y; simp [hy]⟩
  have hn := norm_ne_zero_iff.mpr hy
  have hys : y ∈ window R := (window _).sub_mem (window_mono hr'.le hr)
    (window_mono (by linarith : s.radius ≤ R) (s.support (s.E.starProjection_apply_mem w)))
  refine ⟨R, ‖y‖⁻¹ • y, hp, hj, ⟨norm_smul_inv_norm hy, (window _).smul_mem _ hys⟩,
    fun x hx => ?_, smul_inv_smul₀ hn y⟩
  rw [real_inner_smul_right, real_inner_comm]
  unfold y
  rw [Submodule.starProjection_inner_eq_zero w x hx, mul_zero]

end State
end SCSUpdate.Hilbert
