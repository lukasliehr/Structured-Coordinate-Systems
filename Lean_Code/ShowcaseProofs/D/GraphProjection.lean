module

public import Mathlib

@[expose] public section

/-! Assemble the graph decoder from the phase and resolvent multipliers
(Showcase-D, lem:graph). The uniform multiplier estimates are separate inputs. -/

noncomputable section

open ContinuousLinearMap

namespace ShowcaseProofs.D

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The two multiplier identities yield the graph decoder and its estimate. -/
theorem graph_decoder_of_resolvent (D R : X →L[ℝ] X) (V : X ≃L[ℝ] X) {z : ℝ} (hz : 0 < z)
    (hVD : ∀ f, z • V (D (R f)) = f - R f)
    (hleft : ∀ y, R (y + z • V (D y)) = y) :
    ∃ P : X × X →L[ℝ] X, (∀ g, P (g, z • D g) = g) ∧
      (∀ f g, ‖P (f, g)‖ + z * ‖D (P (f, g))‖ ≤
        (‖R‖ + ‖(V.symm : X →L[ℝ] X)‖ * (1 + ‖R‖)) *
          (‖f‖ + ‖(V : X →L[ℝ] X)‖ * ‖g‖)) ∧
      (∀ f g, P (f, g) = R (f + V g)) := by
  let P : X × X →L[ℝ] X := R.comp (fst ℝ X X + (V : X →L[ℝ] X).comp (snd ℝ X X))
  have hP (f g : X) : P (f, g) = R (f + V g) := rfl
  refine ⟨P, fun y => ?_, fun f g => ?_, hP⟩
  · rw [hP, map_smul, hleft]
  · let x := f + V g
    have hD : z • D (R x) = V.symm (x - R x) := by
      rw [← hVD x, map_smul, V.symm_apply_apply]
    have hnorm : z * ‖D (R x)‖ = ‖V.symm (x - R x)‖ := by
      rw [← hD, norm_smul, Real.norm_eq_abs, abs_of_pos hz]
    rw [hP]
    change ‖R x‖ + z * ‖D (R x)‖ ≤ _
    rw [hnorm]
    have hx : ‖x‖ ≤ ‖f‖ + ‖(V : X →L[ℝ] X)‖ * ‖g‖ :=
      (norm_add_le _ _).trans (add_le_add le_rfl ((V : X →L[ℝ] X).le_opNorm g))
    have hr : ‖R x‖ ≤ ‖R‖ * ‖x‖ := R.le_opNorm x
    have hsub : ‖x - R x‖ ≤ (1 + ‖R‖) * ‖x‖ := by
      rw [add_mul, one_mul]
      exact (norm_sub_le _ _).trans (add_le_add le_rfl hr)
    calc
      _ ≤ ‖R‖ * ‖x‖ + ‖(V.symm : X →L[ℝ] X)‖ * ((1 + ‖R‖) * ‖x‖) :=
        add_le_add hr (((V.symm : X →L[ℝ] X).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left hsub (norm_nonneg _)))
      _ = (‖R‖ + ‖(V.symm : X →L[ℝ] X)‖ * (1 + ‖R‖)) * ‖x‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hx (by positivity)

end ShowcaseProofs.D
