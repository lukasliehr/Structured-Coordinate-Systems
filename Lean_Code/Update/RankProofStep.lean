module

public import Lean_Code.Update.RankProofFixed

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
namespace SCSUpdate.RankProof
variable {𝕜 : Type} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)] {l : Filter ℕ}

/-- The passage of one column for projections in a common moving frame. -/
structure Step (l : Filter ℕ) (Q R : ℕ → L 𝕜 p →L[𝕜] L 𝕜 p) (v : L 𝕜 p) : Prop where
  left : AsymBound l Q
  right : AsymBound l R
  sub : fixed l Q ≤ fixed l R
  old : Tendsto (fun n => Q n v) l (𝓝 0)
  new : v ∈ fixed l R
  jump : ∀ x ∈ fixed l R, ∃ s : 𝕜, x - s • v ∈ fixed l Q

namespace Step
variable [l.NeBot] {Q R : ℕ → L 𝕜 p →L[𝕜] L 𝕜 p} {v u w : L 𝕜 p}
  (S : Step l Q R v) (hp : Interior p)
include S hp

theorem pattern (hu : u ∈ fixed l Q) (hw : w ∈ fixed l Q) :
    (∀ᵐ t, v t ≠ 0 → ‖w t‖ < ‖u t‖) ∨ (∀ᵐ t, v t ≠ 0 → ‖u t‖ ≤ ‖w t‖) := by
  obtain ⟨x, hx, he⟩ := S.right.cut hp (InSpace.coe S.new)
    (InSpace.coe (S.sub hu)) (InSpace.coe (S.sub hw))
  obtain ⟨s, hs⟩ := S.jump x hx
  by_cases h : s = 1
  · rw [h, one_smul] at hs
    have hz : v - x = 0 := by
      apply S.left.no_part hp (by simpa using (fixed l Q).neg_mem hs) S.old
      filter_upwards [Lp.coeFn_sub v x, he] with t ht ht'
      rw [ht, Pi.sub_apply, ht']
      split <;> simp
    rw [← sub_eq_zero.mp hz] at he
    left
    filter_upwards [he] with t ht hv
    by_contra hn
    rw [ite_eq_right hn] at ht
    exact hv ht
  · have hm := S.left.cut hp (InSpace.coe hs) (InSpace.coe hu) (InSpace.coe hw)
    have hmem : (1-s) • x ∈ fixed l Q := by
      apply InSpace.to_mem
      apply hm.cong
      filter_upwards [Lp.coeFn_sub x (s • v), Lp.coeFn_smul s v, Lp.coeFn_smul (1-s) x, he]
        with t ha hb hc hd
      rw [ha, Pi.sub_apply, hb, Pi.smul_apply, hc, Pi.smul_apply, hd]
      split <;> simp [sub_mul]
    have hx' : x ∈ fixed l Q := by
      have hh := (fixed l Q).smul_mem (1-s)⁻¹ hmem
      rwa [inv_smul_smul₀ (sub_ne_zero.mpr (Ne.symm h))] at hh
    have hz : x = 0 := by
      apply S.left.no_part hp hx' S.old
      filter_upwards [he] with t ht
      rw [ht]
      split <;> simp
    rw [hz] at he
    right
    filter_upwards [he, Lp.coeFn_zero 𝕜 p volume] with t ht h0 hv
    by_contra! hn
    rw [ite_eq_left hn, h0] at ht
    exact hv ht.symm

theorem contains (hu : u ∈ fixed l Q) :
    (∀ᵐ t, v t ≠ 0 → u t ≠ 0) ∨ (∀ᵐ t, v t = 0 ∨ u t = 0) := by
  rcases S.pattern hp hu (fixed l Q).zero_mem with h | h
  · left
    filter_upwards [h] with t ht hv
    exact norm_pos_iff.mp ((norm_nonneg _).trans_lt (ht hv))
  · right
    filter_upwards [h, Lp.coeFn_zero 𝕜 p volume] with t ht h0
    exact or_iff_not_imp_left.mpr fun hv =>
      norm_le_zero_iff.mp (by simpa [h0] using ht hv)

end Step


open StructuredBases ShowcaseProofs
open ShowcaseProofs (translate translate_ae translate_zero translate_sub translate_add)

theorem compact_limit {X : Type} [TopologicalSpace X] {s : Set X} (hs : IsCompact s)
    {F : Ultrafilter ℕ} (f : ℕ → X) (hf : ∀ᶠ n in (F : Filter ℕ), f n ∈ s) :
    ∃ x ∈ s, Tendsto f (F : Filter ℕ) (𝓝 x) := by
  obtain ⟨x, hx, ht⟩ := hs.ultrafilter_le_nhds' (F.map f) hf
  exact ⟨x, hx, ht⟩

def shift (a : ℝ) : L 𝕜 p →L[𝕜] L 𝕜 p :=
  (Lp.compMeasurePreservingₗᵢ 𝕜 (fun x : ℝ => x-a)
    (measurePreserving_sub_right volume a)).toContinuousLinearMap

theorem shift_apply (a : ℝ) (x : L 𝕜 p) : shift a x = ShowcaseProofs.translate a x := rfl

theorem shift_norm (a : ℝ) (x : L 𝕜 p) : ‖shift a x‖ = ‖x‖ := norm_translate a x

@[simp] theorem shift_zero (x : L 𝕜 p) : shift 0 x = x := translate_zero x

theorem shift_trans (a b : ℝ) (x : L 𝕜 p) :
    shift a (shift b x) = shift (a+b) x := translate_add a b x

def center (b : B 𝕜 p) (c : ℕ → ℝ) (k : ℕ → ℕ) (m : ℕ) :=
  (shift (-c m)).comp ((b.proj (k m)).comp (shift (c m)))

theorem center_apply (b : B 𝕜 p) (c : ℕ → ℝ) (k : ℕ → ℕ) (m : ℕ) (x : L 𝕜 p) :
    center b c k m x = shift (-c m) (b.proj (k m) (shift (c m) x)) := rfl

theorem center_bound {b : B 𝕜 p} (ham : AM b) (c : ℕ → ℝ) {k : ℕ → ℕ}
    (hk : Tendsto k l atTop) : AsymBound l (center b c k) := by
  refine ⟨fun n => ‖b.proj (k n)‖, ?_, ham.comp hk⟩
  intro n
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  rw [center_apply, shift_norm]
  simpa only [shift_norm] using (b.proj (k n)).le_opNorm (shift (c n) x)

/-- A generator represented by the same Lp class at every index. -/
structure Orbit (b : B 𝕜 p) (a : ℕ → ℝ) (g : L 𝕜 p) : Prop where
  hp : Interior p
  am : AM b
  col : ∀ i, b i = shift (a i) g

namespace Orbit
variable {b : B 𝕜 p} {a : ℕ → ℝ} {g : L 𝕜 p} (O : Orbit b a g)
  {c : ℕ → ℝ} {i k : ℕ → ℕ} {t : ℝ}
include O

theorem nonzero : g ≠ 0 := by
  intro h
  exact basis_ne_zero b 0 (by rw [O.col, h, map_zero])

theorem equal (i : ℕ) : ‖b i‖ = ‖g‖ := by rw [O.col, shift_norm]

theorem column_lim (ht : Tendsto (fun m => a (i m) - c m) l (𝓝 t)) :
    Tendsto (fun m => shift (-c m) (b (i m))) l (𝓝 (shift t g)) := by
  simp only [O.col, shift_trans, ← sub_eq_neg_add]
  exact ((continuous_translate O.hp.hf.ne g).tendsto _).comp ht

theorem earlier (hk : Tendsto k l atTop) (hik : ∀ᶠ m in l, i m < k m)
    (ht : Tendsto (fun m => a (i m) - c m) l (𝓝 t)) :
    shift t g ∈ fixed l (center b c k) := by
  have hh := O.column_lim ht
  apply mem_fixed.mpr
  apply ((center_bound O.am c hk).vary_iff hh).mp
  apply hh.congr'
  filter_upwards [hik] with m hm
  rw [center_apply, shift_trans, add_neg_cancel, shift_zero, proj_apply_basis_of_lt _ hm]

theorem step {F : Ultrafilter ℕ} (hi : Tendsto i (F : Filter ℕ) atTop)
    (ht : Tendsto (fun m => a (i m) - c m) (F : Filter ℕ) (𝓝 t)) :
    Step F (center b c i) (center b c (fun m => i m + 1)) (shift t g) := by
  let k := fun m => i m + 1
  have hk : Tendsto k (F : Filter ℕ) atTop := (tendsto_add_atTop_nat 1).comp hi
  have hA := center_bound O.am c hi
  have hB := center_bound O.am c hk
  have hh := O.column_lim ht
  have hz : Tendsto (fun m => center b c i m (shift t g)) (F : Filter ℕ) (𝓝 0) := by
    apply (hA.vary_iff hh).mp
    apply tendsto_const_nhds.congr'
    exact Eventually.of_forall fun m => by
      dsimp only
      rw [center_apply, shift_trans, add_neg_cancel, shift_zero, proj_apply_basis_of_le _ le_rfl,
        map_zero]
  refine ⟨hA, hB, ?_, hz, O.earlier hk (Eventually.of_forall (fun _ => Nat.lt_succ_self _)) ht, ?_⟩
  · apply AsymBound.nested hB
    exact Eventually.of_forall fun m x => by
      rw [center_apply, center_apply, shift_trans, add_neg_cancel, shift_zero,
        SchauderBasis.proj_comp, min_eq_right (Nat.le_succ _)]
  · intro x hx
    let d (m : ℕ) := b.coord (i m) (shift (c m) x)
    have hbound (m) : ‖d m‖ ≤ (2*K b/‖g‖) * ‖x‖ := by
      have hb := norm_coord_le b (norm_pos_iff.mpr O.nonzero) (fun n => (O.equal n).ge)
        ((K_le_iff b _).mp le_rfl) (i m)
      have hd := ((b.coord (i m)).le_opNorm (shift (c m) x)).trans
        (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
      rwa [shift_norm] at hd
    obtain ⟨s, _, hs⟩ := compact_limit (isCompact_closedBall (0:𝕜) (2*K b/‖g‖ * ‖x‖)) (F := F)
      d (Eventually.of_forall fun m => by rw [Metric.mem_closedBall, dist_zero_right]; exact hbound m)
    refine ⟨s, mem_fixed.mpr ?_⟩
    have hu : Tendsto (fun m => center b c i m x) (F : Filter ℕ) (𝓝 (x-s • shift t g)) := by
      apply ((mem_fixed.mp hx).sub (hs.smul hh)).congr'
      refine Eventually.of_forall fun m => ?_
      dsimp only [k, d]
      rw [center_apply, center_apply, ← map_smul, ← map_sub, SchauderBasis.proj_apply,
        Finset.sum_range_succ, add_sub_cancel_right, SchauderBasis.proj_apply]
    have hv := hu.sub (hz.const_smul s)
    rw [smul_zero, sub_zero] at hv
    simpa only [map_sub, map_smul] using hv

end Orbit
end SCSUpdate.RankProof
