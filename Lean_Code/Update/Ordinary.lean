module

public import Lean_Code.Update.OrdinaryBounds

@[expose] public section

/-! Assemble a sequence of translates from the unrestricted finite families.
The error estimate is applied to an entire block of coefficients at once. -/

noncomputable section
open MeasureTheory Filter StructuredBases ShowcaseProofs ShowcaseProofs.D Set
open PositiveBiorthogonal (cut coeFn_cut cut_norm_le cut_eq_zero cut_eq_self cut_cut_of_subset
  LocalizedOperator disjoint_operator_sum norm_rpow_sum_of_disjoint)
open scoped ENNReal Topology
namespace SCSUpdate.Ordinary
variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : ℝ} {S : Set ℝ} {g : RealLp p}
variable {e : ℕ → ℝ}
namespace Run
variable (H : Run g S C e)

def shift (n : ℕ) : ℝ :=
  let v := (blockIndexEquiv H.hn).symm n
  (H.A v.1).F.a v.2

theorem shift_apply (s : ℕ) (i : Fin (H.size s)) :
    H.shift (blockIndexEquiv H.hn ⟨s,i⟩) = (H.A s).F.a i := by
  rw [shift, Equiv.symm_apply_apply]

theorem shift_mem (n : ℕ) : H.shift n ∈ S := (H.shifts _ _).1

theorem cross_gap {s t : ℕ} (hst : s < t) (i : Fin (H.size s)) (k : Fin (H.size t)) :
    (t : ℝ) < |(H.A s).F.a i - (H.A t).F.a k| := by
  rw [abs_sub_comm]
  apply lt_of_lt_of_le _ (abs_sub_abs_le_abs_sub _ _)
  have h := (H.shifts s i).2.2.trans (H.mono.monotone hst)
  linarith [(H.shifts t k).2.1]

theorem index_le {m s : ℕ} (i : Fin (H.size s))
    (h : blockOffset H.size m ≤ blockIndexEquiv H.hn ⟨s,i⟩) : m ≤ s := by
  by_contra! hsm
  have he : blockOffset H.size (s+1) ≤ blockIndexEquiv H.hn ⟨s,i⟩ :=
    ((blockOffset_strictMono H.hn).monotone hsm).trans h
  rw [blockOffset_succ] at he
  exact i.isLt.not_ge (Nat.le_of_add_le_add_left he)

theorem gaps : Gaps H.shift := by
  intro r
  obtain ⟨m, hm⟩ := exists_nat_gt r
  refine ⟨blockOffset H.size m, ?_⟩
  intro a ha b hb hab
  obtain ⟨⟨s,i⟩, rfl⟩ := (blockIndexEquiv H.hn).surjective a
  obtain ⟨⟨t,k⟩, rfl⟩ := (blockIndexEquiv H.hn).surjective b
  rw [H.shift_apply, H.shift_apply]
  have hs : r < (s:ℝ) := hm.trans_le (Nat.cast_le.mpr (H.index_le i ha))
  have ht : r < (t:ℝ) := hm.trans_le (Nat.cast_le.mpr (H.index_le k hb))
  rcases lt_trichotomy s t with h | rfl | h
  · exact ht.trans (H.cross_gap h i k)
  · exact hs.trans (H.gap _ _ _ (by rintro rfl; exact hab rfl))
  · rw [abs_sub_comm]
    exact hs.trans (H.cross_gap h k i)

theorem normalized (hf : p ≠ ∞) (hC : 0 < C) (he : ∀ s, 0 ≤ e s)
    (hs : HasSum e (1 / (4 * wholeBound C))) :
    ∃ b : B ℝ p, ∀ n, b n = translateClass (H.shift n) (‖g‖⁻¹ • g) := by
  obtain ⟨ref, href, hblock⟩ := H.reference hf hC
  let E := blockIndexEquiv H.hn
  let v := ‖g‖⁻¹ • g
  let a (n : ℕ) := translateClass (H.shift n) v
  refine basisOfRelativeSynthesis ref a (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num) ?_
  intro c
  obtain ⟨m, hm⟩ := exists_blockSum_eq (X := RealLp p) E c
  let b (s : ℕ) (i : Fin (H.size s)) := c (E ⟨s,i⟩)
  have hsum (s : ℕ) :
      ∑ i, b s i • ref (E ⟨s,i⟩) = H.graph s (b s) := by
    unfold E
    simp_rw [href]
    exact H.graph_columns _ _
  let f := ∑ s ∈ Finset.range m, H.graph s (b s)
  have hsynth : Finsupp.linearCombination ℝ (fun n => ref n) c = f := by
    rw [hm]
    exact Finset.sum_congr rfl fun s _ => hsum s
  rw [hsynth, hm]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ s ∈ Finset.range m, e s * (2 * wholeBound C * ‖f‖) := by
      refine Finset.sum_le_sum fun s hsm => ?_
      change ‖∑ i, b s i • (a (E ⟨s,i⟩) - ref (E ⟨s,i⟩))‖ ≤ _
      simp_rw [smul_sub, Finset.sum_sub_distrib, hsum]
      have h := H.error s (b s)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left ((H.norm_syn_le s (b s)).trans
        (hblock m b s (Finset.mem_range.mp hsm))) (he s))
      simp only [a, E, H.shift_apply]
      exact h
    _ ≤ (1 / (4 * wholeBound C)) * (2 * wholeBound C * ‖f‖) := by
      rw [← Finset.sum_mul, ← hs.tsum_eq]
      have := wholeBound_pos hC
      exact mul_le_mul_of_nonneg_right
        (hs.summable.sum_le_tsum _ (fun s _ => he s)) (by positivity)
    _ = 1/2 * ‖f‖ := by
      have := (wholeBound_pos hC).ne'
      field_simp
      ring

theorem both (hf : p ≠ ∞) (hC : 0 < C) (hg : g ≠ 0) (he : ∀ s, 0 ≤ e s)
    (hs : HasSum e (1 / (4 * wholeBound C))) : Both p g H.shift := by
  obtain ⟨b, hb⟩ := H.normalized hf hC he hs
  have hn := norm_ne_zero_iff.mpr hg
  let b' := rescale b (fun _ => ‖g‖) (fun _ => hn)
  have hb' (i : ℕ) : b' i = ShowcaseProofs.translate (H.shift i) g := by
    rw [show b' i = ‖g‖ • b i from rfl, hb]
    let T := Lp.compMeasurePreservingₗᵢ (p := p) (E := ℝ) ℝ
      _ (measurePreserving_sub_right volume (H.shift i))
    change ‖g‖ • T (‖g‖⁻¹ • g) = T g
    rw [← map_smul, smul_inv_smul₀ hn]
  obtain ⟨-, hr, hc⟩ := commonTranslateBasis g H.shift b' hb'
  exact ⟨⟨b',hr⟩, ⟨complexBasis b',hc⟩⟩

end Run
end SCSUpdate.Ordinary

open SCSUpdate.Ordinary SCSUpdate.Ordinary.Run in
theorem SCSUpdate.ordinaryAssembly :
    ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], 1 < p → p < ∞ → ∀ (g : L ℝ p), g ≠ 0 →
      ∀ S C, 2 ≤ C → Supply g S C false →
        ∃ a : ℕ → ℝ, (∀ n, a n ∈ S) ∧ Gaps a ∧ Both p g a := by
  intro p _ _ hf g hg S C hC supply
  have hc : 0 < C := by linarith
  let d := 1 / (4 * wholeBound C)
  let e (s : ℕ) := d / 2 / 2 ^ s
  have he (s : ℕ) : 0 < e s := by
    have := wholeBound_pos hc
    unfold e d
    positivity
  obtain ⟨H⟩ := exists_run hf.ne (by linarith : 1 ≤ C) supply he
  exact ⟨H.shift, H.shift_mem, H.gaps, H.both hf.ne hc hg (fun s => (he s).le)
    (hasSum_geometric_two' d)⟩
