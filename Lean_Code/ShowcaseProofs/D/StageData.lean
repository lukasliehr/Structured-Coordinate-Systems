module

public import Lean_Code.ShowcaseProofs.Basic

@[expose] public section

/-! The uniform finite-stage interface (Showcase-D, prop:stage). -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace ShowcaseProofs.D

abbrev RealLp (p : ℝ≥0∞) := LebesgueLp ℝ p

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Support of a class is expressed up to Lebesgue null sets. -/
def supportedSubmodule (s : Set ℝ) : Submodule ℝ (RealLp p) where
  carrier := {f | ∀ᵐ x ∂volume, x ∉ s → f x = 0}
  zero_mem' := by
    filter_upwards [Lp.coeFn_zero ℝ p (volume : Measure ℝ)] with x hx using fun _ => hx
  add_mem' := by
    intro f g hf hg
    filter_upwards [hf, hg, Lp.coeFn_add f g] with x h₁ h₂ h₃
    intro hx
    change (f + g) x = 0
    rw [h₃, Pi.add_apply, h₁ hx, h₂ hx, add_zero]
  smul_mem' := by
    intro a f hf
    filter_upwards [hf, Lp.coeFn_smul a f] with x h₁ h₂
    intro hx
    simp [h₂, h₁ hx]

def HasBoundedSupport (f : RealLp p) : Prop :=
  ∃ a b : ℝ, f ∈ supportedSubmodule (Set.Icc a b)

/-- Coefficients of index less than the prefix length, extended by zero. -/
def truncate {N : ℕ} (k : ℕ) (b : Fin N → ℝ) : Fin N → ℝ :=
  fun i => if i.val < k then b i else 0

/-- All witnesses of one stage. The range condition identifies the same
reference synthesis used in the prefix and perturbation inequalities. -/
structure StageResult (C : ℝ) (I : Set ℝ) (v h : RealLp p) (ε cutoff : ℝ) where
  left : ℝ
  right : ℝ
  interval_nonempty : left < right
  contains : I ⊆ Set.Ioo left right
  next : RealLp p
  next_support : HasBoundedSupport next
  next_close : ‖next - v‖ ≤ ε
  size : ℕ
  size_ge : 2 ≤ size
  shift : Fin size → ℝ
  shift_injective : Function.Injective shift
  shift_large : ∀ i, cutoff < |shift i|
  shellSpace : Submodule ℝ (RealLp p)
  shell_supported : shellSpace ≤ supportedSubmodule (Set.Ioo left right \ I)
  shell_finite : Module.Finite ℝ shellSpace
  shell_dim : Module.finrank ℝ shellSpace = size - 1
  project : supportedSubmodule (p := p) (Set.Ioo left right \ I) →L[ℝ] shellSpace
  project_id : ∀ y (hy : y ∈ shellSpace), project ⟨y, shell_supported hy⟩ = ⟨y, hy⟩
  project_bound : ‖project‖ ≤ C
  synth : (Fin size → ℝ) →ₗ[ℝ] RealLp p
  synth_injective : Function.Injective synth
  synth_range : LinearMap.range synth = ℝ ∙ h ⊔ shellSpace
  prefix_bound : ∀ k, k ≤ size → ∀ b, ‖synth (truncate k b)‖ ≤ C * ‖synth b‖
  translate_error : ∀ b, ‖∑ i, b i • translate (shift i) next - synth b‖ ≤ ε * ‖synth b‖

/-- The constant is selected once for the exponent, before any of the stage inputs. -/
def UniformStage (p : ℝ≥0∞) [Fact (1 ≤ p)] : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (a b : ℝ) (v h : RealLp p) (ε cutoff : ℝ),
    a < b → HasBoundedSupport v → 1 / 2 ≤ ‖v‖ → ‖v‖ ≤ 2 →
    h ∈ supportedSubmodule (Set.Ioo a b) → ‖h‖ = 1 →
    0 < ε → 0 < cutoff → Nonempty (StageResult C (Set.Ioo a b) v h ε cutoff)


/-- The finite inverse synthesis supplies a uniform bound on the coordinates of
one fixed block, as used in the denominator of eq:epsj. -/
theorem StageResult.exists_coefficientBound {C ε cutoff : ℝ} {I : Set ℝ}
    {v h : RealLp p} (R : StageResult C I v h ε cutoff) :
    ∃ K : ℝ, 0 < K ∧ ∀ (b : Fin R.size → ℝ) (i : Fin R.size),
      |b i| ≤ K * ‖R.synth b‖ := by
  let e := LinearEquiv.ofInjective R.synth R.synth_injective
  let T := e.symm.toLinearMap.toContinuousLinearMap
  refine ⟨‖T‖ + 1, by positivity, fun b i => ?_⟩
  have he : T (e b) = b := e.symm_apply_apply b
  have hnorm : ‖e b‖ = ‖R.synth b‖ := rfl
  calc
    |b i| = ‖b i‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖b‖ := norm_le_pi_norm _ _
    _ = ‖T (e b)‖ := by rw [he]
    _ ≤ ‖T‖ * ‖e b‖ := T.le_opNorm _
    _ ≤ _ := by rw [hnorm]; gcongr; linarith

end ShowcaseProofs.D
