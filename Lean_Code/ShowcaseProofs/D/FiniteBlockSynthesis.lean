module

public import Lean_Code.ShowcaseProofs.C.Schedule
public import Lean_Code.ShowcaseProofs.D.LimitGenerator
public import Lean_Code.ShowcaseProofs.D.Complexification

@[expose] public section

/-! Flatten chronological blocks for the relative perturbation theorem. -/

noncomputable section

open Filter MeasureTheory Finset
open scoped ENNReal Topology

namespace ShowcaseProofs.D

/-- Every finitely supported coefficient vector is covered by a finite
initial block segment, with the same coefficients at the corresponding positions. -/
theorem exists_blockSum_eq {X : Type*} [AddCommMonoid X] [Module ℝ X]
    {N : ℕ → ℕ} (e : (Σ j, Fin (N j)) ≃ ℕ) (c : ℕ →₀ ℝ) :
    ∃ n, ∀ a : ℕ → X, Finsupp.linearCombination ℝ a c =
      ∑ j ∈ range n, ∑ i : Fin (N j), c (e ⟨j, i⟩) • a (e ⟨j, i⟩) := by
  classical
  let n := c.support.sup (fun i => (e.symm i).1) + 1
  let s := (range n).sigma (fun j => (univ : Finset (Fin (N j))))
  have hs : c.support ⊆ s.map e.toEmbedding := by
    intro i hi
    apply Finset.mem_map.mpr
    refine ⟨e.symm i, mem_sigma.mpr ⟨mem_range.mpr ?_, mem_univ _⟩, e.apply_symm_apply i⟩
    exact Nat.lt_succ_of_le (le_sup (f := fun k => (e.symm k).1) hi)
  refine ⟨n, fun a => ?_⟩
  rw [Finsupp.linearCombination_apply, c.sum_of_support_subset hs (fun i b => b • a i) (fun _ _ => zero_smul _ _),
    sum_map, sum_sigma']
  rfl

private theorem synthesis_eq_sum_columns {X : Type*} [AddCommMonoid X] [Module ℝ X]
    {N : ℕ} (Φ : (Fin N → ℝ) →ₗ[ℝ] X) (c : Fin N → ℝ) :
    ∑ i, c i • Φ (Pi.single i 1) = Φ c := by
  rw [← Finset.sum_congr rfl (fun i _ => Φ.map_smul (c i) (Pi.single i 1)), ← map_sum Φ]
  congr 1
  funext j
  rw [Finset.sum_apply, sum_eq_single j]
  · simp
  · intro i _ h
    simp [Pi.single_apply, h.symm]
  · simp

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Assemble the common translated bases once the infinite construction has
supplied the reference Schauder basis and its block extraction bound. -/
theorem exists_translateBasis_of_referenceBlocks {ε K : ℝ}
    (hε : 0 < ε) (hε₁ : ε < 1) (hK : 0 < K)
    (v : ℕ → RealLp p) (N : ℕ → ℕ) (hN : ∀ j, 0 < N j)
    (shifts : ∀ j, Fin (N j) → ℝ) (Φ : ∀ j, (Fin (N j) → ℝ) →ₗ[ℝ] RealLp p)
    (ref : SchauderBasis ℝ (RealLp p))
    (href : ∀ j i, ref (blockIndexEquiv hN ⟨j, i⟩) = Φ j (Pi.single i 1))
    (c₀ : ℕ → ℝ) (hc₀ : ∀ j, 0 ≤ c₀ j)
    (hcoeff : ∀ j (b : Fin (N j) → ℝ), ∑ i, |b i| ≤ c₀ j * ‖Φ j b‖)
    (hstep : ∀ j, ‖v (j + 1) - v j‖ ≤ stageTolerance ε K c₀ j)
    (hstage : ∀ j (b : Fin (N j) → ℝ),
      ‖(∑ i, b i • translate (shifts j i) (v (j + 1))) - Φ j b‖ ≤
        stageTolerance ε K c₀ j * ‖Φ j b‖)
    (hblock : ∀ n (b : ∀ j, Fin (N j) → ℝ) j, j < n →
      ‖Φ j (b j)‖ ≤ 2 * K * ‖∑ i ∈ range n, Φ i (b i)‖) :
    ∃ (g : ℝ → ℝ) (lam : ℕ → ℝ), MemLp g p ∧
      (∃ b : SchauderBasis ℝ (RealLp p), IsTranslateBasis b g lam) ∧
      (∃ b : SchauderBasis ℂ (LebesgueLp ℂ p), IsTranslateBasis b (fun x => (g x : ℂ)) lam) := by
  obtain ⟨g, _, herr⟩ := limitGenerator_blockError hε hK v N shifts
    (fun j => Φ j) c₀ hc₀ hcoeff hstep hstage hblock
  let e := blockIndexEquiv hN
  let lam (n : ℕ) := shifts (e.symm n).1 (e.symm n).2
  let a (n : ℕ) := translate (lam n) g
  have hrel (c : ℕ →₀ ℝ) :
      ‖Finsupp.linearCombination ℝ (fun n => a n - ref n) c‖ ≤
        (ε / 4) * ‖Finsupp.linearCombination ℝ (fun n => ref n) c‖ := by
    obtain ⟨n, hn⟩ := exists_blockSum_eq (X := RealLp p) e c
    let b (j : ℕ) (i : Fin (N j)) : ℝ := c (e ⟨j, i⟩)
    rw [hn (fun n => a n - ref n), hn (fun n => ref n)]
    have he (j : ℕ) (i : Fin (N j)) : a (e ⟨j, i⟩) = translate (shifts j i) g := by
      unfold a lam
      rw [e.symm_apply_apply]
    have href' (j : ℕ) (i : Fin (N j)) : ref (e ⟨j, i⟩) = Φ j (Pi.single i 1) := href j i
    simp_rw [he, href', smul_sub, sum_sub_distrib, synthesis_eq_sum_columns]
    exact herr n b
  obtain ⟨b, hb⟩ := basisOfRelativeSynthesis ref a (by positivity : 0 ≤ ε / 4) (by linarith) hrel
  obtain ⟨hg, hr, hc⟩ := commonTranslateBasis g lam b hb
  exact ⟨g, lam, hg, ⟨b, hr⟩, ⟨complexBasis b, hc⟩⟩

end ShowcaseProofs.D
