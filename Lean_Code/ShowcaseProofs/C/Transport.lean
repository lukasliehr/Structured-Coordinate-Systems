module

public import Lean_Code.ShowcaseProofs.Basic
public import Lean_Code.Basis.RealScalars
public import Lean_Code.Basis.Transport

@[expose] public section

/-!
# Transport and restriction of quasi-greedy bases
-/

noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal

namespace ShowcaseProofs

section Perturbation

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- A summable coordinate-weighted perturbation of size less than one is implemented
by a single automorphism with prescribed images of the basis vectors. -/
theorem exists_automorphism_of_summable_perturbation [CompleteSpace X]
    (b : SchauderBasis 𝕜 X) (v : ℕ → X)
    (hs : Summable fun n => ‖b.coord n‖ * ‖v n - b n‖)
    (hδ : (∑' n, ‖b.coord n‖ * ‖v n - b n‖) < 1) :
    ∃ U : X ≃L[𝕜] X, (∀ n, U (b n) = v n) ∧
      ‖(U : X →L[𝕜] X)‖ ≤ 1 + (∑' n, ‖b.coord n‖ * ‖v n - b n‖) ∧
      ‖(U.symm : X →L[𝕜] X)‖ ≤ (1 - (∑' n, ‖b.coord n‖ * ‖v n - b n‖))⁻¹ := by
  classical
  let δ := ∑' n, ‖b.coord n‖ * ‖v n - b n‖
  change δ < 1 at hδ
  have hδ0 : 0 ≤ δ := tsum_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  let T : ℕ → X →L[𝕜] X := fun n => (b.coord n).smulRight (v n - b n)
  have hnorm (n : ℕ) : ‖T n‖ = ‖b.coord n‖ * ‖v n - b n‖ :=
    ContinuousLinearMap.norm_smulRight_apply _ _
  have hsT : Summable fun n => ‖T n‖ := by
    simpa only [hnorm] using hs
  let H : X →L[𝕜] X := ∑' n, T n
  have hH : ‖H‖ ≤ δ := by
    calc
      ‖H‖ ≤ ∑' n, ‖T n‖ := norm_tsum_le_tsum_norm hsT
      _ = δ := by simp only [hnorm, δ]
  have hu : IsUnit (1 + H) := by
    simpa using isUnit_one_sub_of_norm_lt_one
      (x := -H) (by simpa using hH.trans_lt hδ)
  let U : X ≃L[𝕜] X := ContinuousLinearEquiv.unitsEquiv 𝕜 X hu.unit
  have hU (x : X) : U x = x + H x := by
    change (hu.unit : X →L[𝕜] X) x = x + H x
    rw [hu.unit_spec]
    rfl
  have hHb (m : ℕ) : H (b m) = v m - b m := by
    have hmap := (ContinuousLinearMap.apply 𝕜 X (b m)).map_tsum hsT.of_norm
    change (∑' n, T n) (b m) = ∑' n, T n (b m) at hmap
    change (∑' n, T n) (b m) = v m - b m
    rw [hmap]
    have hterm (n : ℕ) : T n (b m) = if n = m then v m - b m else 0 := by
      simp only [T, ContinuousLinearMap.smulRight_apply, StructuredBases.coord_apply_basis]
      split <;> simp_all
    simp only [hterm]
    exact tsum_ite_eq m (fun _ => v m - b m)
  have hbound (x : X) : ‖H x‖ ≤ δ * ‖x‖ :=
    (H.le_opNorm x).trans (mul_le_mul_of_nonneg_right hH (norm_nonneg _))
  have hpos : 0 < 1 - δ := sub_pos.mpr hδ
  refine ⟨U, fun m => ?_, ?_, ?_⟩
  · rw [hU, hHb]
    abel
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    rw [ContinuousLinearEquiv.coe_coe, hU]
    calc
      ‖x + H x‖ ≤ ‖x‖ + ‖H x‖ := norm_add_le _ _
      _ ≤ ‖x‖ + δ * ‖x‖ := add_le_add le_rfl (hbound x)
      _ = (1 + δ) * ‖x‖ := by ring
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
    rw [ContinuousLinearEquiv.coe_coe, ← div_eq_inv_mul, le_div_iff₀ hpos, mul_comm]
    have hreverse (x : X) : (1 - δ) * ‖x‖ ≤ ‖U x‖ := by
      have htriangle := norm_sub_norm_le x (-(H x))
      rw [norm_neg, sub_neg_eq_add] at htriangle
      rw [hU]
      linarith [hbound x]
    simpa only [U.apply_symm_apply] using hreverse (U.symm y)

end Perturbation

section Transport

variable {𝕜 X Y : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup X] [NormedSpace 𝕜 X]
variable [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- Transport multiplies the greedy projection bound by the product of the operator
norms of the equivalence and its inverse. -/
theorem norm_transport_greedy_proj_le
    (b : SchauderBasis 𝕜 X) (U : X ≃L[𝕜] Y) {Q : ℝ}
    (hQ : ∀ (x : X) (A : Finset ℕ), IsGreedySet b x A →
      ‖GeneralSchauderBasis.proj b A x‖ ≤ Q * ‖x‖)
    (hQ0 : 0 ≤ Q) (y : Y) (A : Finset ℕ)
    (hA : IsGreedySet (StructuredBases.transport b U) y A) :
    ‖GeneralSchauderBasis.proj (StructuredBases.transport b U) A y‖ ≤
      (Q * ‖(U : X →L[𝕜] Y)‖ * ‖(U.symm : Y →L[𝕜] X)‖) * ‖y‖ := by
  have hgreedy : IsGreedySet b (U.symm y) A := by
    simpa only [IsGreedySet, StructuredBases.transport_coord_apply] using hA
  have hproj :
      GeneralSchauderBasis.proj (StructuredBases.transport b U) A y =
        U (GeneralSchauderBasis.proj b A (U.symm y)) := by
    simp only [GeneralSchauderBasis.proj_apply, StructuredBases.transport_coord_apply,
      StructuredBases.transport_apply, map_sum, map_smul]
  rw [hproj]
  calc
    ‖U (GeneralSchauderBasis.proj b A (U.symm y))‖ ≤
        ‖(U : X →L[𝕜] Y)‖ * ‖GeneralSchauderBasis.proj b A (U.symm y)‖ :=
      (U : X →L[𝕜] Y).le_opNorm _
    _ ≤ ‖(U : X →L[𝕜] Y)‖ * (Q * ‖U.symm y‖) :=
      mul_le_mul_of_nonneg_left (hQ _ A hgreedy) (norm_nonneg _)
    _ ≤ ‖(U : X →L[𝕜] Y)‖ * (Q * (‖(U.symm : Y →L[𝕜] X)‖ * ‖y‖)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left ((U.symm : Y →L[𝕜] X).le_opNorm y) hQ0) (norm_nonneg _)
    _ = _ := by ring

/-- Transport of a quasi-greedy basis along a continuous linear equivalence. -/
theorem isQuasiGreedy_transport (b : SchauderBasis 𝕜 X) (U : X ≃L[𝕜] Y)
    (hb : IsQuasiGreedy b) : IsQuasiGreedy (StructuredBases.transport b U) := by
  obtain ⟨Q, hQ1, hQ⟩ := hb
  refine ⟨max 1 (Q * ‖(U : X →L[𝕜] Y)‖ * ‖(U.symm : Y →L[𝕜] X)‖),
    le_max_left _ _, fun y A hA => ?_⟩
  exact (norm_transport_greedy_proj_le b U hQ (zero_le_one.trans hQ1) y A hA).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

end Transport

section RealScalars

open StructuredBases

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Restricting to the real basis preserves the bound for every greedy projection. -/
theorem norm_realBasis_greedy_proj_le
    (b : SchauderBasis ℂ (Lp ℂ p μ)) (w : ℕ → Lp ℝ p μ)
    (hw : ∀ n, complexifyLp p μ (w n) = b n) {Q : ℝ}
    (hQ : ∀ (x : Lp ℂ p μ) (A : Finset ℕ), IsGreedySet b x A →
      ‖GeneralSchauderBasis.proj b A x‖ ≤ Q * ‖x‖)
    (x : Lp ℝ p μ) (A : Finset ℕ) (hA : IsGreedySet (realBasis b w hw) x A) :
    ‖GeneralSchauderBasis.proj (realBasis b w hw) A x‖ ≤ Q * ‖x‖ := by
  have hcoord (n : ℕ) : ‖b.coord n (complexifyLp p μ x)‖ =
      ‖(realBasis b w hw).coord n x‖ := by
    rw [← ofReal_realBasis_coord b w hw, Complex.norm_real]
  have hgreedy : IsGreedySet b (complexifyLp p μ x) A := by
    simpa only [IsGreedySet, hcoord] using hA
  have hproj : complexifyLp p μ (GeneralSchauderBasis.proj (realBasis b w hw) A x) =
      GeneralSchauderBasis.proj b A (complexifyLp p μ x) := by
    rw [GeneralSchauderBasis.proj_apply, GeneralSchauderBasis.proj_apply, map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [map_smul, ← ofReal_smul_Lp, ofReal_realBasis_coord]
    rw [show realBasis b w hw n = w n from rfl, hw]
  rw [← norm_complexifyLp (GeneralSchauderBasis.proj (realBasis b w hw) A x), hproj,
    ← norm_complexifyLp x]
  exact hQ _ _ hgreedy

/-- The real restriction of a quasi-greedy complex basis with real columns is
quasi-greedy with the same constant. -/
theorem isQuasiGreedy_realBasis
    (b : SchauderBasis ℂ (Lp ℂ p μ)) (w : ℕ → Lp ℝ p μ)
    (hw : ∀ n, complexifyLp p μ (w n) = b n) (hb : IsQuasiGreedy b) :
    IsQuasiGreedy (realBasis b w hw) := by
  obtain ⟨Q, hQ1, hQ⟩ := hb
  exact ⟨Q, hQ1, norm_realBasis_greedy_proj_le b w hw hQ⟩

end RealScalars

/-- A single measurable representative works for every translate in both scalar fields. -/
theorem exists_common_translate_representative {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (G : Lp ℝ p (volume : Measure ℝ)) :
    ∃ g : ℝ → ℝ, Measurable g ∧ MemLp g p ∧
      ∀ a : ℝ, (translate a G : ℝ → ℝ) =ᵐ[volume] (fun x => g (x - a)) ∧
        (StructuredBases.complexifyLp p volume (translate a G) : ℝ → ℂ) =ᵐ[volume]
          (fun x => (g (x - a) : ℂ)) := by
  let hg := Lp.aestronglyMeasurable G
  refine ⟨hg.mk G, hg.measurable_mk, (Lp.memLp G).ae_eq hg.ae_eq_mk, fun a => ?_⟩
  have hreal : (translate a G : ℝ → ℝ) =ᵐ[volume] fun x => hg.mk G (x - a) :=
    (translate_ae a G).trans
      ((measurePreserving_sub_right volume a).quasiMeasurePreserving.ae_eq_comp hg.ae_eq_mk)
  exact ⟨hreal, (StructuredBases.complexifyLp_ae (translate a G)).trans
    (hreal.fun_comp Complex.ofReal)⟩

end ShowcaseProofs
