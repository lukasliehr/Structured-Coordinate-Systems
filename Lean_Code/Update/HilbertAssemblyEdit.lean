module

public import Lean_Code.Update.HilbertAssemblyComplex
public import Lean_Code.Update.Semantics
public import Lean_Code.Basis.Transport

@[expose] public section

/-! Compact corrections from a summable family of finite sums of coordinate
operators. Dominated convergence applies directly to the commutators, so
the proof does not need a separate shrinking-basis theorem. -/
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter StructuredBases ShowcaseProofs
open scoped ENNReal Topology
namespace SCSUpdate.Hilbert

abbrev Op := X →L[ℝ] X

def comm (b : B ℝ 2) (n : ℕ) : Op →L[ℝ] Op :=
  (ContinuousLinearMap.compL ℝ X X X).flip (b.proj n) -
    ContinuousLinearMap.compL ℝ X X X (b.proj n)

theorem comm_apply (b : B ℝ 2) (n : ℕ) (A : Op) :
    comm b n A = A.comp (b.proj n) - (b.proj n).comp A := rfl

/-- A compact edit which commutes asymptotically with the reference prefixes. -/
structure Stable (b : B ℝ 2) (A : Op) : Prop where
  compact : IsCompactOperator A
  commute : Tendsto (fun n => comm b n A) atTop (𝓝 0)

namespace Stable

variable {b : B ℝ 2} {A D : Op}

theorem atom (b : B ℝ 2) (i : ℕ) (z : X) : Stable b ((b.coord i).smulRight z) := by
  have hc : IsCompactOperator (id : ℝ → ℝ) :=
    (isCompactOperator_id_iff_finiteDimensional (𝕜 := ℝ)).mpr inferInstance
  refine ⟨(hc.comp_clm (b.coord i)).continuous_comp (g := fun a : ℝ => a • z)
    (by fun_prop), ?_⟩
  let L := ContinuousLinearMap.smulRightL ℝ X X (b.coord i)
  have ht := (L.continuous.tendsto z).comp (b.tendsto_proj z)
  have h : Tendsto (fun n => L z - L (b.proj n z)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, sub_self] using (tendsto_const_nhds (x := L z)).sub ht
  apply h.congr'
  filter_upwards [eventually_gt_atTop i] with n hn
  ext x : 1
  change b.coord i x • z - b.coord i x • (b.proj n z) =
    b.coord i (b.proj n x) • z - b.proj n (b.coord i x • z)
  rw [map_smul, SchauderBasis.proj_apply b n x, coord_finset_sum, ite_eq_left (Finset.mem_range.mpr hn)]

theorem add (h : Stable b A) (h' : Stable b D) : Stable b (A + D) := by
  refine ⟨h.compact.add h'.compact, ?_⟩
  simpa only [map_add, add_zero] using h.commute.add h'.commute

theorem sum {ι : Type*} (s : Finset ι) (T : ι → Op) (h : ∀ i ∈ s, Stable b (T i)) :
    Stable b (∑ i ∈ s, T i) := by
  constructor
  · change ∑ i ∈ s, T i ∈ compactOperator (RingHom.id ℝ) X X
    exact Submodule.sum_mem _ (fun i hi => (h i hi).compact)
  · simpa only [map_sum, Finset.sum_const_zero] using
      (tendsto_finsetSum (f := fun i n => comm b n (T i)) (a := fun _ => 0) s
        (fun i hi => (h i hi).commute))

theorem tsum {T : ℕ → Op} (h : ∀ i, Stable b (T i)) (hT : Summable fun i => ‖T i‖) :
    Stable b (∑' i, T i) := by
  constructor
  · apply isCompactOperator_of_tendsto hT.of_norm.hasSum.tendsto_sum_nat
    exact Eventually.of_forall fun n => (sum (Finset.range n) T (fun i _ => h i)).compact
  have ht : Tendsto (fun n => ∑' i, comm b n (T i)) atTop (𝓝 (∑' _ : ℕ, (0 : Op))) := by
    apply tendsto_tsum_of_dominated_convergence (hT.mul_left (2 * K b)) (fun i => (h i).commute)
    refine Eventually.of_forall fun n i => ?_
    have hp : ‖b.proj n‖ ≤ K b := b.norm_proj_le_nnnormProjBound _
    rw [comm_apply]
    calc
      _ ≤ ‖(T i).comp (b.proj n)‖ + ‖(b.proj n).comp (T i)‖ := norm_sub_le _ _
      _ ≤ ‖T i‖ * ‖b.proj n‖ + ‖b.proj n‖ * ‖T i‖ :=
        add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) (ContinuousLinearMap.opNorm_comp_le _ _)
      _ ≤ 2 * K b * ‖T i‖ := by nlinarith [mul_le_mul_of_nonneg_right hp (norm_nonneg (T i))]
  simp only [tsum_zero] at ht
  exact ht.congr (fun n => ((comm b n).map_tsum hT.of_norm).symm)

end Stable

/-- The projections after transport differ in operator norm by a null sequence. -/
theorem Stable.transport {b : B ℝ 2} {A : Op} (hc : Stable b A)
    (U : X ≃L[ℝ] X) (hU : ∀ x, U x = x + A x) :
    Tendsto (fun n => (StructuredBases.transport b U).proj n - b.proj n) atTop (𝓝 0) := by
  let D := (ContinuousLinearMap.compL ℝ X X X).flip (U.symm : Op)
  have h := (D.continuous.tendsto 0).comp hc.commute
  rw [map_zero] at h
  refine h.congr fun n => ?_
  ext x : 1
  change A (b.proj n (U.symm x)) - b.proj n (A (U.symm x)) =
    (StructuredBases.transport b U).proj n x - b.proj n x
  have hx : U.symm x + A (U.symm x) = x := (hU _).symm.trans (U.apply_symm_apply x)
  have he := congrArg (b.proj n) hx
  rw [map_add] at he
  rw [transport_proj_apply, hU]
  conv_rhs => rhs; rw [← he]
  abel

theorem transport_am {b : B ℝ 2} {A : Op} (hb : AM b) (hc : Stable b A)
    (U : X ≃L[ℝ] X) (hU : ∀ x, U x = x + A x) : AM (transport b U) := by
  have h : Tendsto (fun n => ‖(transport b U).proj n‖ - ‖b.proj n‖) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => ?_) (tendsto_zero_iff_norm_tendsto_zero.mp (hc.transport U hU))
    rw [Real.norm_eq_abs]
    exact abs_norm_sub_norm_le _ _
  unfold AM at *
  simpa only [sub_add_cancel, zero_add] using h.add hb

/-- A single correction map, including the final rational changes, suffices. -/
theorem perturb {b : B ℝ 2} (hb : AM b) {C ρ ε : ℝ} (hC : ∀ n, ‖b.proj n‖ ≤ C)
    (hρ : ρ < 1) (hε : C * (1 + ρ) / (1 - ρ) < 1 + ε)
    (A : Op) (hn : ‖A‖ ≤ ρ) (hs : Stable b A) :
    ∃ b' : B ℝ 2, (∀ n, b' n = b n + A (b n)) ∧ AM b' ∧ K b' < 1 + ε := by
  have hρ₀ := (norm_nonneg A).trans hn
  have hC₀ := (norm_nonneg _).trans (hC 0)
  have hρ' : 0 < 1 - ρ := by linarith
  let U := ContinuousLinearEquiv.ofUnit
    (Units.oneSub (-A) (by rw [norm_neg]; exact hn.trans_lt hρ))
  have hU (x : X) : U x = x + A x := by
    change (1 - -A) x = _
    rw [sub_neg_eq_add]
    rfl
  have hUn : ‖(U : Op)‖ ≤ 1 + ρ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro x
    change ‖U x‖ ≤ _
    rw [hU, add_mul, one_mul]
    exact (norm_add_le _ _).trans (add_le_add le_rfl
      ((A.le_opNorm _).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))))
  have hInv : ‖(U.symm : Op)‖ ≤ 1 / (1 - ρ) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro y
    change ‖U.symm y‖ ≤ _
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hρ']
    have h₁ := (A.le_opNorm (U.symm y)).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
    have h₂ : U.symm y = y - A (U.symm y) := eq_sub_iff_add_eq.mpr
      ((hU _).symm.trans (U.apply_symm_apply y))
    have h₃ := (congrArg norm h₂).trans_le (norm_sub_le _ _)
    linarith
  refine ⟨transport b U, fun i => hU _, transport_am hb hs U hU, ?_⟩
  apply lt_of_le_of_lt ((K_le_iff _ _).mpr ?_) hε
  intro n
  refine (norm_transport_proj_le_of_le b U hC n).trans ?_
  calc
    _ ≤ (1 + ρ) * (C * (1 / (1 - ρ))) :=
      mul_le_mul hUn (mul_le_mul_of_nonneg_left hInv hC₀) (by positivity) (by positivity)
    _ = _ := by ring

end SCSUpdate.Hilbert
