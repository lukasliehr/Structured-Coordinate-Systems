module

public import Mathlib
public import Lean_Code.Basis.Criterion

@[expose] public section

/-! Shared predicates and operations for the two Showcase proofs. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace ShowcaseProofs

abbrev LebesgueLp (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) := Lp 𝕜 p (volume : Measure ℝ)

section Basis

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

abbrev IsGreedySet (b : SchauderBasis 𝕜 X) (x : X) (A : Finset ℕ) : Prop :=
  ∀ i ∈ A, ∀ j ∉ A, ‖b.coord j x‖ ≤ ‖b.coord i x‖

abbrev IsQuasiGreedy (b : SchauderBasis 𝕜 X) : Prop :=
  ∃ Q : ℝ, 1 ≤ Q ∧ ∀ (x : X) (A : Finset ℕ), IsGreedySet b x A →
    ‖GeneralSchauderBasis.proj b A x‖ ≤ Q * ‖x‖

theorem coord_finset_sum (b : SchauderBasis 𝕜 X) (s : Finset ℕ) (a : ℕ → 𝕜) (j : ℕ) :
    b.coord j (∑ i ∈ s, a i • b i) = if j ∈ s then a j else 0 := by
  classical
  simp only [map_sum, map_smul, StructuredBases.coord_apply_basis]
  by_cases hj : j ∈ s
  · rw [ite_eq_left hj, Finset.sum_eq_single_of_mem j hj]
    · simp
    · intro i _ hi
      simp [Ne.symm hi]
  · rw [ite_eq_right hj]
    apply Finset.sum_eq_zero
    intro i hi
    have hji : j ≠ i := fun h => hj (h ▸ hi)
    simp [hji]

theorem coord_proj (b : SchauderBasis 𝕜 X) (s : Finset ℕ) (x : X) (j : ℕ) :
    b.coord j (GeneralSchauderBasis.proj b s x) = if j ∈ s then b.coord j x else 0 := by
  rw [GeneralSchauderBasis.proj_apply, coord_finset_sum]

end Basis

section Translation

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞}

abbrev IsTranslateBasis [Fact (1 ≤ p)] (b : SchauderBasis 𝕜 (LebesgueLp 𝕜 p))
    (f : ℝ → 𝕜) (lam : ℕ → ℝ) : Prop :=
  ∀ n, b n =ᵐ[volume] fun x => f (x - lam n)

/-- Pull back the Lebesgue class by subtraction of the shift. -/
def translate (a : ℝ) (g : LebesgueLp 𝕜 p) : LebesgueLp 𝕜 p :=
  Lp.compMeasurePreserving (fun x : ℝ => x - a) (measurePreserving_sub_right volume a) g

theorem translate_ae (a : ℝ) (g : LebesgueLp 𝕜 p) :
    translate a g =ᵐ[volume] fun x => g (x - a) :=
  Lp.coeFn_compMeasurePreserving g (measurePreserving_sub_right volume a)

theorem translate_ae_congr (a : ℝ) (g : LebesgueLp 𝕜 p) {f : ℝ → 𝕜}
    (hf : g =ᵐ[volume] f) : translate a g =ᵐ[volume] fun x => f (x - a) :=
  (translate_ae a g).trans ((measurePreserving_sub_right volume a).quasiMeasurePreserving.ae_eq_comp hf)

theorem norm_translate (a : ℝ) (g : LebesgueLp 𝕜 p) : ‖translate a g‖ = ‖g‖ :=
  Lp.norm_compMeasurePreserving g (measurePreserving_sub_right volume a)

theorem translate_zero (g : LebesgueLp 𝕜 p) : translate 0 g = g := by
  apply Lp.ext
  simpa only [sub_zero] using translate_ae 0 g

theorem translate_sub (a : ℝ) (g h : LebesgueLp 𝕜 p) :
    translate a (g - h) = translate a g - translate a h :=
  map_sub (Lp.compMeasurePreserving (fun x : ℝ => x - a)
    (measurePreserving_sub_right volume a)) g h

theorem translate_add (a b : ℝ) (g : LebesgueLp 𝕜 p) :
    translate a (translate b g) = translate (a + b) g := by
  apply Lp.ext
  have h := translate_ae_congr a (translate b g) (translate_ae b g)
  exact h.trans (by simpa only [sub_add_eq_sub_sub] using (translate_ae (a + b) g).symm)

theorem continuous_translate [Fact (1 ≤ p)] (hp : p ≠ ∞) (g : LebesgueLp 𝕜 p) :
    Continuous fun a => translate a g := by
  let subMap : C(ℝ × ℝ, ℝ) := ⟨fun x => x.2 - x.1, continuous_snd.sub continuous_fst⟩
  exact Continuous.compMeasurePreservingLp continuous_const subMap.curry.continuous
    (measurePreserving_sub_right volume) hp

theorem isTranslateBasis_iff [Fact (1 ≤ p)] {b : SchauderBasis 𝕜 (LebesgueLp 𝕜 p)}
    {g : LebesgueLp 𝕜 p} {lam : ℕ → ℝ} :
    IsTranslateBasis b g lam ↔ ∀ n, b n = translate (lam n) g := by
  constructor
  · intro h n
    exact Lp.ext ((h n).trans (translate_ae (lam n) g).symm)
  · intro h n
    simpa only [h n] using translate_ae (lam n) g

end Translation

end ShowcaseProofs
