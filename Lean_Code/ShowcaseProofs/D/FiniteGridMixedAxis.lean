module

public import Lean_Code.ShowcaseProofs.D.FiniteGridDerivatives
public import Lean_Code.ShowcaseProofs.D.ProductChainRule

@[expose] public section

/-! Identify the ordered coordinate derivatives with the recursive mixed derivative formula. -/

noncomputable section
open scoped ENNReal

namespace ShowcaseProofs.D

private def gridJoinL (k : ℕ) : ℝ × BandEuclidean k →L[ℝ] BandEuclidean (k + 1) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (k+1) => ℝ)).symm.toContinuousLinearMap ∘L
    (ContinuousLinearMap.fst ℝ ℝ (BandEuclidean k)).finCons
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k => ℝ)).toContinuousLinearMap ∘L
        ContinuousLinearMap.snd ℝ ℝ (BandEuclidean k))

private def gridTailL (k : ℕ) : BandEuclidean k →L[ℝ] BandEuclidean (k + 1) :=
  gridJoinL k ∘L (0 : BandEuclidean k →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (BandEuclidean k))

private def gridHeadL (k : ℕ) : ℝ →L[ℝ] BandEuclidean (k + 1) :=
  gridJoinL k ∘L (ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] BandEuclidean k)

private theorem gridJoinL_apply {k : ℕ} (a : ℝ) (x : BandEuclidean k) :
    gridJoinL k (a, x) = WithLp.toLp 2 (Fin.cons a x.ofLp) := rfl

private theorem gridTailL_single {k : ℕ} (i : Fin k) :
    gridTailL k (EuclideanSpace.single i (1 : ℝ)) = EuclideanSpace.single i.succ (1 : ℝ) := by
  change gridJoinL k (0, EuclideanSpace.single i (1 : ℝ)) = _
  rw [gridJoinL_apply]
  ext j
  refine Fin.cases ?_ (fun l => ?_) j
  · simp
  · simp [PiLp.single_apply, Pi.single_apply]

private theorem gridHeadL_one (k : ℕ) :
    gridHeadL k 1 = EuclideanSpace.single 0 (1 : ℝ) := by
  change gridJoinL k (1, 0) = _
  rw [gridJoinL_apply]
  ext j
  refine Fin.cases ?_ (fun l => ?_) j <;> simp [PiLp.single_apply]

private theorem gridJoinL_add {k : ℕ} (u : ℝ) (x : BandEuclidean k) :
    gridJoinL k (u, x) = gridTailL k x + gridHeadL k u := by
  change gridJoinL k (u, x) = gridJoinL k (0, x) + gridJoinL k (u, 0)
  rw [← map_add]
  simp

section
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

private theorem gridAxisDeriv_tail (i : Fin k) {f : BandEuclidean (k+1) → F}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (u : ℝ) :
    gridAxisDeriv i (fun x => f (gridJoinL k (u, x))) =
      fun x => gridAxisDeriv i.succ f (gridJoinL k (u, x)) := by
  funext x
  have hslice : HasFDerivAt (fun y => gridJoinL k (u, y)) (gridTailL k) x := by
    simpa only [gridJoinL_add] using (gridTailL k).hasFDerivAt.add_const (gridHeadL k u)
  have hd := ((hf.differentiable (by simp) _).hasFDerivAt.comp x hslice).fderiv
  unfold gridAxisDeriv
  rw [show fderiv ℝ (fun y => f (gridJoinL k (u, y))) x = _ from hd,
    ContinuousLinearMap.comp_apply, gridTailL_single]

private theorem gridAxisDerivs_tail (I : List (Fin k)) {f : BandEuclidean (k+1) → F}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (u : ℝ) :
    gridAxisDerivs I (fun x => f (gridJoinL k (u, x))) =
      fun x => gridAxisDerivs (I.map Fin.succ) f (gridJoinL k (u, x)) := by
  induction I with
  | nil => rfl
  | cons i I ih =>
    change gridAxisDeriv i (gridAxisDerivs I _) = fun x =>
      gridAxisDeriv i.succ (gridAxisDerivs (I.map Fin.succ) f) (gridJoinL k (u, x))
    rw [ih, gridAxisDeriv_tail i (gridAxisDerivs_smooth hf _) u]

private theorem deriv_gridHeadTrace {f : BandEuclidean (k+1) → F}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (x : BandEuclidean k) :
    deriv (fun u => f (gridJoinL k (u, x))) =
      fun u => gridAxisDeriv 0 f (gridJoinL k (u, x)) := by
  funext u
  have hh : HasDerivAt (fun z => gridJoinL k (z, x)) (EuclideanSpace.single 0 (1 : ℝ)) u := by
    rw [← gridHeadL_one k]
    have hd : HasDerivAt (gridHeadL k) (gridHeadL k 1) u :=
      (gridHeadL k).hasFDerivAt.hasDerivAt
    simpa only [gridJoinL_add, add_comm] using hd.const_add (gridTailL k x)
  exact ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt u hh).deriv

private theorem iteratedDeriv_gridHeadTrace (n : ℕ) {f : BandEuclidean (k+1) → F}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (x : BandEuclidean k) :
    iteratedDeriv n (fun u => f (gridJoinL k (u, x))) =
      fun u => gridAxisDerivs (List.replicate n 0) f (gridJoinL k (u, x)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iteratedDeriv_succ, ih, deriv_gridHeadTrace (gridAxisDerivs_smooth hf _)]
    rfl

def gridMixedDeriv : (k : ℕ) → (Fin k → ℕ) →
    ((Fin k → ℝ) → F) → (Fin k → ℝ) → F
  | 0, _, f, v => f v
  | k + 1, r, f, v => iteratedDeriv (r 0)
      (fun u => gridMixedDeriv k (fun i => r i.succ) (fun w => f (Fin.cons u w))
        (fun i => v i.succ)) (v 0)

theorem gridMixedDeriv_real (k : ℕ) (r : Fin k → ℕ) (f : (Fin k → ℝ) → ℝ)
    (v : Fin k → ℝ) : gridMixedDeriv k r f v = mixedAxisDeriv k r f v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold gridMixedDeriv mixedAxisDeriv
    simp_rw [ih]

private theorem bandDerivativeList_succ (k : ℕ) (r : Fin (k+1) → ℕ) :
    bandDerivativeList r = List.replicate (r 0) 0 ++
      (bandDerivativeList (fun i => r i.succ)).map Fin.succ := by
  simp only [bandDerivativeList, List.finRange_succ, List.flatMap_cons,
    List.flatMap_map, List.map_flatMap, List.map_replicate, Function.comp_def]

theorem gridAxisDerivs_bandDerivativeList (k : ℕ) (r : Fin k → ℕ)
    (f : BandEuclidean k → F) (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (x : BandEuclidean k) :
    gridAxisDerivs (bandDerivativeList r) f x =
      gridMixedDeriv k r (fun v => f (WithLp.toLp 2 v)) x.ofLp := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let R := bandDerivativeList (fun i : Fin k => r i.succ)
    let z : BandEuclidean k := WithLp.toLp 2 (fun i => x i.succ)
    have htrace (u : ℝ) :
        gridMixedDeriv k (fun i : Fin k => r i.succ)
          (fun w => f (WithLp.toLp 2 (Fin.cons u w))) z.ofLp =
            gridAxisDerivs (R.map Fin.succ) f (gridJoinL k (u, z)) := by
      have hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => gridJoinL k (u, y)) := by
        simp_rw [gridJoinL_add]
        exact (gridTailL k).contDiff.add contDiff_const
      exact (ih (fun i => r i.succ) (fun y => f (gridJoinL k (u, y))) (hf.comp hs) z).symm.trans
        (congrFun (gridAxisDerivs_tail R hf u) z)
    rw [bandDerivativeList_succ, gridAxisDerivs_append]
    change _ = iteratedDeriv (r 0) (fun u =>
      gridMixedDeriv k (fun i : Fin k => r i.succ)
        (fun w => f (WithLp.toLp 2 (Fin.cons u w))) z.ofLp) (x 0)
    simp_rw [htrace]
    rw [iteratedDeriv_gridHeadTrace _ (gridAxisDerivs_smooth hf _) z]
    have he : gridJoinL k (x 0, z) = x := by
      rw [gridJoinL_apply]
      ext i
      refine Fin.cases ?_ (fun j => ?_) i <;> rfl
    dsimp only
    rw [he]

end

end ShowcaseProofs.D
