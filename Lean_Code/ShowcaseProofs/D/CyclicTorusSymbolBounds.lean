module

public import Lean_Code.ShowcaseProofs.D.CyclicTorusSymbols
public import Lean_Code.ShowcaseProofs.D.FiniteGridMixedAxis
public import Lean_Code.ShowcaseProofs.D.FiniteGridSymbolDerivatives

@[expose] public section

/-! Transport the uniform cyclic derivative estimates to the product multiplier interface. -/

noncomputable section
open Finset
open scoped ComplexConjugate

namespace ShowcaseProofs.D

private theorem gridDerivativeWeight_eq_count {k : ℕ} (w : Fin k → ℝ) (I : List (Fin k)) :
    gridDerivativeWeight w I = ∏ i, w i ^ I.count i := by
  rw [gridDerivativeWeight, Finset.prod_list_map_count]
  exact prod_subset (subset_univ _) fun i _ hi => by
    rw [List.count_eq_zero_of_not_mem (mt List.mem_toFinset.mpr hi), pow_zero]

private theorem gridAxisDerivs_clm {k : ℕ} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (I : List (Fin k)) {f : BandEuclidean k → E}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) :
    gridAxisDerivs I (L ∘ f) = L ∘ gridAxisDerivs I f := by
  induction I with
  | nil => rfl
  | cons i I ih =>
    funext x
    change gridAxisDeriv i (gridAxisDerivs I (L ∘ f)) x =
      L (gridAxisDeriv i (gridAxisDerivs I f) x)
    rw [ih]
    unfold gridAxisDeriv
    have hf' := ((gridAxisDerivs_smooth hf I).differentiable (by simp) x).hasFDerivAt
    rw [(L.hasFDerivAt.comp x hf').fderiv, ContinuousLinearMap.comp_apply]

private theorem gridAxisDerivs_eq_count {k : ℕ} (I : List (Fin k)) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : BandEuclidean k → E}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) :
    gridAxisDerivs I f = gridAxisDerivs (bandDerivativeList I.count) f := by
  apply gridAxisDerivs_perm _ hf
  exact List.perm_iff_count.mpr fun i => (count_bandDerivativeList I.count i).symm

private theorem gridAxisDerivs_one {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ → F) (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (I : List (Fin 1))
    (x : BandEuclidean 1) :
    gridAxisDerivs I (fun y => f (y 0)) x = iteratedDeriv (I.count 0) f (x 0) := by
  have hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y : BandEuclidean 1 => f (y 0)) :=
    hf.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
  rw [gridAxisDerivs_eq_count I hs, gridAxisDerivs_bandDerivativeList _ _ _ hs]
  rfl

theorem exists_gridDerivativeBound_one
    (f : ∀ (N : ℕ), [NeZero N] → ℝ → ℂ)
    (hs : ∀ (N : ℕ) [NeZero N], ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f N))
    (hb : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) [NeZero N], 2 ≤ N →
      ∀ v : ℝ, |v| ≤ 3 / 4 → |v| ^ n * ‖iteratedDeriv n (f N) v‖ ≤ C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) [NeZero N], 2 ≤ N →
      finiteGridMixedDerivativeBound (fun x : BandEuclidean 1 => f N (x 0)) C := by
  choose A hA hbound using hb
  let C := ∑ n ∈ range 9, A n
  refine ⟨C, sum_nonneg fun _ _ => hA _, ?_⟩
  intro N _ hN I hI x hx _
  rw [gridDerivativeWeight_eq_count, Fin.prod_univ_one, gridAxisDerivs_one (f N) (hs N)]
  exact (hbound (I.count 0) N hN (x 0) (hx 0)).trans
    (single_le_sum (f := A) (fun _ _ => hA _) (mem_range.mpr (Nat.lt_succ_of_le (hI 0))))

theorem exists_gridDerivativeBound_cyclicPhase (θ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) [NeZero N], 2 ≤ N →
      finiteGridMixedDerivativeBound (cyclicPhaseTorus N θ ∘ finiteGridTorusMap) C :=
  exists_gridDerivativeBound_one (fun N _ => cyclicPhase N θ) (fun N => cyclicPhase_smooth N θ)
    (fun n => weighted_iteratedDeriv_cyclicPhase_le n θ)

theorem exists_gridDerivativeBound_conjCyclicPhase (θ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) [NeZero N], 2 ≤ N →
      finiteGridMixedDerivativeBound (conjCyclicPhaseTorus N θ ∘ finiteGridTorusMap) C :=
  exists_gridDerivativeBound_one (fun N _ v => conj (cyclicPhase N θ v))
    (fun N => conj_cyclicPhase_smooth N θ)
    (fun n => weighted_iteratedDeriv_conj_cyclicPhase_le n θ)

theorem exists_gridDerivativeBound_cyclicReciprocal (k : ℕ) (θ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) [NeZero N], 2 ≤ N → ∀ z : ℝ, 0 < z →
      finiteGridMixedDerivativeBound (cyclicReciprocalTorus k N θ z ∘ finiteGridTorusMap) C := by
  choose A hA hbound using fun r => weighted_mixedAxisDeriv_cyclicReciprocal_le k r θ
  let U := Fintype.piFinset (fun _ : Fin k => Icc 0 8)
  let C := ∑ r ∈ U, A r
  refine ⟨C, sum_nonneg fun _ _ => hA _, ?_⟩
  intro N _ hN z hz I hI x hx _
  let f (y : BandEuclidean k) := cyclicReciprocal k N θ z y.ofLp
  have hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f := cyclicReciprocal_pullback_smooth k N θ hz
  have he : cyclicReciprocalTorus k N θ z ∘ finiteGridTorusMap = Complex.ofRealCLM ∘ f :=
    funext (cyclicReciprocalTorus_pullback k N θ hz)
  rw [he, gridDerivativeWeight_eq_count, gridAxisDerivs_clm Complex.ofRealCLM I hf]
  change (∏ i, |x i| ^ I.count i) * ‖((gridAxisDerivs I f x : ℝ) : ℂ)‖ ≤ C
  rw [Complex.norm_real, gridAxisDerivs_eq_count I hf, gridAxisDerivs_bandDerivativeList _ _ _ hf,
    gridMixedDeriv_real]
  exact (hbound I.count N hN z hz x.ofLp hx).trans
    (single_le_sum (f := A) (fun _ _ => hA _)
      (Fintype.mem_piFinset.mpr fun i => mem_Icc.mpr ⟨Nat.zero_le _, hI i⟩))

end ShowcaseProofs.D
