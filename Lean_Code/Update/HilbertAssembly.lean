module

public import Lean_Code.Update.HilbertAssemblyVisits

@[expose] public section

/-! The Hilbert assembly theorem. Repeated contractions force the closed
span to contain the dense list of targets. This lets us apply the orthogonal
block criterion, then the compact perturbation and complexification lemmas. -/
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter StructuredBases
open scoped ENNReal Topology
namespace SCSUpdate
namespace Hilbert

/-- A positive lower bound for all squared distances would force a finite
initial distance to dominate an unbounded harmonic sum. -/
theorem contracts (i : ℕ) {c : ℝ} (hc : 0 < c) (d : ℕ → ℝ)
    (step : ∀ k, d (k+1) * (1 + c * (↑(i+k+1) : ℝ)⁻¹) ≤ d k)
    (δ : ℝ) (hδ : 0 < δ) : ∃ k, d k < δ := by
  by_contra! h
  have bound (k : ℕ) : d k + δ*c * (harmonic (i+k) : ℝ) ≤ d 0 + δ*c * (harmonic i : ℝ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc, harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
      have h' := mul_le_mul_of_nonneg_right (h (k+1)) (show 0 ≤ c * (↑(i+k+1) : ℝ)⁻¹ by positivity)
      linarith [step k]
  have ht : Tendsto (fun k : ℕ => δ*c * (harmonic (i+k) : ℝ)) atTop atTop := by
    apply Tendsto.const_mul_atTop (mul_pos hδ hc)
    apply tendsto_atTop_mono fun k => log_add_one_le_harmonic (i+k)
    apply Real.tendsto_log_atTop.comp
    apply tendsto_natCast_atTop_atTop.comp
    exact tendsto_atTop_mono (fun k => by dsimp; omega) tendsto_id
  obtain ⟨k, hk⟩ := (ht.eventually (eventually_gt_atTop (d 0 + δ*c * (harmonic i : ℝ)))).exists
  linarith [bound k, h k]

namespace Run
variable {g : X} {w : ℕ → X} {j : ℕ} {ρ : ℝ} {S : ℕ → State} {P : ℕ → Packet}
    (h : Run g w j ρ S P)

include h

theorem contraction (hj : 0 < j) (i k : ℕ) :
    (S (Nat.pair i (k+1))).distSq (w i) *
      (1 + (1 / (4 * (j : ℝ)^2)) * (↑(i+k+1) : ℝ)⁻¹) ≤
      (S (Nat.pair i k)).distSq (w i) := by
  have hgain := (h.next (Nat.pair i k)).gain
  rw [Nat.unpair_pair, round_pair, scale_sq hj (Nat.succ_pos _)] at hgain
  have ht : Nat.pair i k + 1 ≤ Nat.pair i (k+1) :=
    Nat.pair_lt_pair_right _ (Nat.lt_succ_self _)
  exact (mul_le_mul_of_nonneg_right (State.distSq_anti (h.mono ht) (w i))
    (by positivity)).trans hgain

theorem dense (hj : 0 < j) (hd : DenseRange w) :
    Dense (Submodule.span ℝ (Set.range (atom P)) : Set X) := by
  let V := (Submodule.span ℝ (Set.range (atom P)) : Set X)
  have hc : Set.range w ⊆ closure V := by
    rintro _ ⟨i,rfl⟩
    rw [Metric.mem_closure_iff]
    intro δ hδ
    obtain ⟨k,hk⟩ := contracts i (by positivity : 0 < 1 / (4 * (j : ℝ)^2))
      (fun l => (S (Nat.pair i l)).distSq (w i)) (h.contraction hj i) (δ^2) (by positivity)
    let n := Nat.pair i k
    refine ⟨_, h.subset_span n ((S n).E.starProjection_apply_mem (w i)), ?_⟩
    rw [dist_eq_norm]
    exact (sq_lt_sq₀ (norm_nonneg _) hδ.le).mp hk
  exact fun x => closure_minimal hc isClosed_closure (hd x)

end Run
end Hilbert

open Hilbert in
/-- Finite Hilbert families suffice for simultaneous real and complex bases
of rational translates with the prescribed uniform and limiting bounds. -/
theorem hilbertAssembly : HilbertAssembly := by
  intro g hg H ε hε
  obtain ⟨j,ρ,hj,hρ,hρ',hsmall⟩ := parameters hε
  have hj' : 0 < j := by omega
  obtain ⟨w,hd,hw⟩ := targets
  obtain ⟨S,P,h⟩ := run H hj hρ hw
  obtain ⟨b,hb,hm,hC⟩ := reference h.orthogonal (cost_one j) (cost_le_cap hj')
    (cost_tendsto hj') (fun n => (h.next n).cuts) (h.dense hj' hd)
  obtain ⟨D,hD,hn,hDb⟩ := block_edit hb hC hρ (‖g‖⁻¹ • g) (fun n => (h.next n).error)
  exact finish hm hg h.gaps hρ hC hρ' hsmall D hD hn hDb

end SCSUpdate
