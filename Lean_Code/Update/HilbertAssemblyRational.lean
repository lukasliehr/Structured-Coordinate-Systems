module

public import Lean_Code.Update.HilbertAssemblyEdit
public import Lean_Code.Update.Integration

@[expose] public section

/-! Half of the perturbation budget is reserved for rational shifts.
Both corrections use the same reference coordinates. -/
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter StructuredBases ShowcaseProofs
open scoped ENNReal Topology
namespace SCSUpdate.Hilbert

def budget (ρ : ℝ) (i : ℕ) := ρ / 2 / 2 / 2 ^ i

theorem budget_pos {ρ : ℝ} (hρ : 0 < ρ) (i : ℕ) : 0 < budget ρ i := by
  unfold budget
  positivity

theorem sum_edits {ρ : ℝ} {b : B ℝ 2} {T : ℕ → Op}
    (hn : ∀ i, ‖T i‖ ≤ budget ρ i) (hs : ∀ i, Stable b (T i)) :
    Summable T ∧ ‖∑' i, T i‖ ≤ ρ / 2 ∧ Stable b (∑' i, T i) := by
  have hb : HasSum (budget ρ) (ρ / 2) := hasSum_geometric_two' (ρ / 2)
  have ht := hb.summable.of_nonneg_of_le (fun i => norm_nonneg (T i)) hn
  exact ⟨ht.of_norm, (norm_tsum_le_tsum_norm ht).trans
    ((ht.tsum_le_tsum hn hb.summable).trans_eq hb.tsum_eq), Stable.tsum hs ht⟩

theorem rational_edit {ρ : ℝ} (hρ : 0 < ρ) (b : B ℝ 2) (u : X)
    {a : ℕ → ℝ} (ha : Gaps a) :
    ∃ (q : ℕ → ℝ) (A : Op), RationalShifts q ∧ Gaps q ∧ Stable b A ∧ ‖A‖ ≤ ρ / 2 ∧
      ∀ n, A (b n) = translateClass (q n) u - translateClass (a n) u := by
  let T (i : ℕ) (t : ℝ) : Op :=
    (b.coord i).smulRight (translateClass t u - translateClass (a i) u)
  have pick (i : ℕ) : ∃ t : ℝ, (∃ r : ℚ, t = r) ∧ |t - a i| ≤ 1 ∧ ‖T i t‖ ≤ budget ρ i := by
    have hc : Continuous (T i) :=
      (ContinuousLinearMap.smulRightL ℝ X X (b.coord i)).continuous.comp
        ((continuous_translate (by simp : (2 : ℝ≥0∞) ≠ ∞) u).sub continuous_const)
    obtain ⟨r, hr, h⟩ := Metric.continuousAt_iff.mp
      (hc.continuousAt (x := a i)) _ (budget_pos hρ i)
    obtain ⟨t, ht, q, hq⟩ := Metric.dense_iff.mp (Rat.denseRange_cast (𝕜 := ℝ)) (a i)
      (min r 1) (lt_min hr one_pos)
    rw [Metric.mem_ball, lt_min_iff] at ht
    have hv := h ht.1
    have hz : T i (a i) = 0 := by simp [T]
    rw [hz, dist_zero_right] at hv
    exact ⟨t, ⟨q, hq.symm⟩, (Real.dist_eq _ _).symm.trans_le ht.2.le, hv.le⟩
  choose q hq hclose hnorm using pick
  obtain ⟨hs, hn, hst⟩ := sum_edits (T := fun i => T i (q i)) hnorm
    (fun i => Stable.atom b i _)
  refine ⟨q, _, hq, ha.of_bounded_edit 1 hclose, hst, hn, fun n => ?_⟩
  have hm := (ContinuousLinearMap.apply ℝ X (b n)).map_tsum hs
  change (∑' i, T i (q i)) (b n) = ∑' i, T i (q i) (b n) at hm
  rw [hm, tsum_eq_single n]
  · simp [T, coord_apply_basis]
  · intro j hj
    simp [T, coord_apply_basis, hj]

/-- Add both corrections, transport the real basis and undo the normalization. -/
theorem finish {b : B ℝ 2} (hb : AM b) {g : X} (hg : g ≠ 0)
    {a : ℕ → ℝ} (ha : Gaps a) {C ρ ε : ℝ} (hρ₀ : 0 < ρ)
    (hC : ∀ n, ‖b.proj n‖ ≤ C) (hρ : ρ < 1)
    (hε : C * (1 + ρ) / (1 - ρ) < 1 + ε)
    (D : Op) (hD : Stable b D) (hn : ‖D‖ ≤ ρ / 2)
    (hDb : ∀ n, D (b n) = translateClass (a n) (‖g‖⁻¹ • g) - b n) :
    ∃ q, RationalShifts q ∧ Gaps q ∧
      (∃ b : B ℝ 2, Shifts b g q ∧ AM b ∧ K b < 1 + ε) ∧
      (∃ b : B ℂ 2, Shifts b (fun x => (g x : ℂ)) q ∧ AM b ∧ K b < 1 + ε) := by
  obtain ⟨q, A, hq, hgap, hA, hnA, hAb⟩ := rational_edit hρ₀ b (‖g‖⁻¹ • g) ha
  have htotal : ‖D + A‖ ≤ ρ := by linarith [norm_add_le D A]
  obtain ⟨b', h', hm, hk⟩ := perturb hb hC hρ hε (D + A) htotal (hD.add hA)
  have hb' (i : ℕ) : b' i = translateClass (q i) (‖g‖⁻¹ • g) := by
    rw [h', add_apply, hDb, hAb]
    abel
  let d := rescale b' (fun _ => ‖g‖) (fun _ => norm_ne_zero_iff.mpr hg)
  have hd (i : ℕ) : d i = ShowcaseProofs.translate (q i) g := by
    rw [show d i = ‖g‖ • b' i from rfl, hb']
    let T : X →ₗ[ℝ] X := Lp.compMeasurePreservingₗ ℝ (fun x : ℝ => x - q i)
      (measurePreserving_sub_right volume (q i))
    change ‖g‖ • T (‖g‖⁻¹ • g) = T g
    rw [map_smul, smul_inv_smul₀ (norm_ne_zero_iff.mpr hg)]
  have he (n : ℕ) : d.proj n = b'.proj n := rescale_proj _ _ _ n
  obtain ⟨_, hr, hc⟩ := ShowcaseProofs.D.commonTranslateBasis g q d hd
  have hmd : AM d := by simpa only [AM, he] using hm
  have hkd : K d < 1 + ε := by
    unfold K d
    rwa [nnnormProjBound_rescale]
  refine ⟨q, hq, hgap, ⟨d, hr, hmd, hkd⟩, ShowcaseProofs.D.complexBasis d, hc, ?_, ?_⟩
  · simpa only [AM, norm_proj_complex] using hmd
  · exact lt_of_le_of_lt ((K_le_iff _ _).mpr fun n => (norm_proj_complex d n).trans_le
      (d.norm_proj_le_nnnormProjBound n)) hkd

end SCSUpdate.Hilbert
