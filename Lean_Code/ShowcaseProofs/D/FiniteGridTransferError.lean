module

public import Lean_Code.ShowcaseProofs.D.FiniteGridTiles
public import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section

/-! Compare periodic convolution and convolution of the finite truncation at interior sites. -/

noncomputable section
open Finset Filter
open scoped Topology

namespace ShowcaseProofs.D

def finiteGridCycleConvolve {k L : ℕ} (K : (Fin k → ℤ) → ℂ)
    (a : (Fin k → ZMod L) → ℂ) (v : Fin k → ZMod L) : ℂ :=
  ∑' j : Fin k → ℤ, a (v - finiteGridResidue L j) * K j

theorem finiteGridCycleConvolve_norm_bound_summable {k L : ℕ} [NeZero L]
    {K : (Fin k → ℤ) → ℂ} (hK : Summable (fun j => ‖K j‖))
    (a : (Fin k → ZMod L) → ℂ) (v : Fin k → ZMod L) :
    Summable (fun j : Fin k → ℤ => ‖a (v - finiteGridResidue L j) * K j‖) := by
  let A := ∑ z, ‖a z‖
  refine (hK.mul_left A).of_nonneg_of_le (fun j => norm_nonneg _) fun j => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right
    (single_le_sum (f := fun z => ‖a z‖) (fun _ _ => norm_nonneg _) (mem_univ _))
    (norm_nonneg _)

theorem norm_finiteGridTruncation_error {k L : ℕ} [NeZero L]
    {K : (Fin k → ℤ) → ℂ} (hK : Summable (fun j => ‖K j‖))
    (a : (Fin k → ZMod L) → ℂ) (J D : Finset (Fin k → ℤ)) (l : Fin k → ℤ)
    (hJD : ∀ j ∈ D, l - j ∈ J) :
    ‖finiteGridCycleConvolve K a (finiteGridResidue L l) -
      ∑ j ∈ J, a (finiteGridResidue L j) * K (l - j)‖ ≤
      (∑ z, ‖a z‖) * (∑' j : {j // j ∉ D}, ‖K j‖) := by
  classical
  let f (j : Fin k → ℤ) := a (finiteGridResidue L l - finiteGridResidue L j) * K j
  let e : (Fin k → ℤ) ≃ (Fin k → ℤ) := Equiv.subLeft l
  let T := J.map e.toEmbedding
  have hDT : D ⊆ T := by
    intro j hj
    exact mem_map.mpr ⟨l-j, hJD j hj, by simp [e]⟩
  have hs : (∑ j ∈ J, a (finiteGridResidue L j) * K (l - j)) = ∑ j ∈ T, f j := by
    rw [sum_map]
    apply sum_congr rfl
    intro j hj
    simp only [f, e, Equiv.coe_toEmbedding, Equiv.subLeft_apply, finiteGridResidue_sub, sub_sub_cancel]
  have hfn : Summable (fun j => ‖f j‖) :=
    finiteGridCycleConvolve_norm_bound_summable hK a (finiteGridResidue L l)
  have he : finiteGridCycleConvolve K a (finiteGridResidue L l) -
      (∑ j ∈ T, f j) = ∑' j : {j // j ∉ T}, f j := by
    change (∑' j, f j) - (∑ j ∈ T, f j) = _
    exact sub_eq_iff_eq_add'.mpr (hfn.of_norm.sum_add_tsum_compl (s := T)).symm
  rw [hs, he]
  refine (norm_tsum_le_tsum_norm (hfn.subtype _)).trans ?_
  let A := ∑ z, ‖a z‖
  have hn (j : Fin k → ℤ) : ‖f j‖ ≤ A * ‖K j‖ := by
    rw [show ‖f j‖ = ‖a (finiteGridResidue L l - finiteGridResidue L j)‖ * ‖K j‖ by
      exact norm_mul _ _]
    exact mul_le_mul_of_nonneg_right
      (single_le_sum (f := fun z => ‖a z‖) (fun _ _ => norm_nonneg _) (mem_univ _))
      (norm_nonneg _)
  have hb := Summable.tsum_le_tsum (L := SummationFilter.unconditional {j // j ∉ T})
    (f := fun j : {j // j ∉ T} => ‖f j‖) (g := fun j : {j // j ∉ T} => A * ‖K j‖)
    (fun j => hn j) (hfn.subtype {j | j ∉ T}) ((hK.mul_left A).subtype {j | j ∉ T})
  refine hb.trans ?_
  rw [tsum_mul_left]
  apply mul_le_mul_of_nonneg_left _ (sum_nonneg fun _ _ => norm_nonneg _)
  exact (hK.subtype {j | j ∉ T}).tsum_le_tsum_of_inj (fun j : {j // j ∉ T} => (⟨j.val, fun h => j.property (hDT h)⟩ : {j // j ∉ D}))
    (fun _ _ he => Subtype.ext (congrArg (fun j : {j // j ∉ D} => j.val) he)) (fun _ _ => norm_nonneg _)
    (fun _ => le_rfl) (hK.subtype _)

end ShowcaseProofs.D
