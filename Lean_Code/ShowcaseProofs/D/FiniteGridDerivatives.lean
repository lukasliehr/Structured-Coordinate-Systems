module

public import Lean_Code.ShowcaseProofs.D.ProductBandLocalizedCoefficients
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

@[expose] public section

/-! Coordinate derivatives for the smooth periodic symbol before it is cut off. -/

noncomputable section
open Filter
open scoped SchwartzMap LineDeriv Topology

namespace ShowcaseProofs.D

section Derivatives

variable {k : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

def gridAxisDeriv (i : Fin k) (f : BandEuclidean k → F) (x : BandEuclidean k) : F :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

def gridAxisDerivs (I : List (Fin k)) (f : BandEuclidean k → F) : BandEuclidean k → F :=
  I.foldr gridAxisDeriv f

theorem gridAxisDerivs_append (I J : List (Fin k)) (f : BandEuclidean k → F) :
    gridAxisDerivs (I ++ J) f = gridAxisDerivs I (gridAxisDerivs J f) := by
  simp only [gridAxisDerivs, List.foldr_append]

theorem gridAxisDeriv_smooth {f : BandEuclidean k → F}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (i : Fin k) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (gridAxisDeriv i f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

theorem gridAxisDerivs_smooth {f : BandEuclidean k → F}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (I : List (Fin k)) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (gridAxisDerivs I f) := by
  induction I with
  | nil => exact hf
  | cons i I ih => exact gridAxisDeriv_smooth ih i

theorem gridAxisDerivs_eventuallyEq (I : List (Fin k)) {f g : BandEuclidean k → F}
    {x : BandEuclidean k} (h : f =ᶠ[𝓝 x] g) :
    gridAxisDerivs I f =ᶠ[𝓝 x] gridAxisDerivs I g := by
  induction I with
  | nil => exact h
  | cons i I ih => exact (ih.fderiv (𝕜 := ℝ)).mono fun _ he => congrFun (congrArg DFunLike.coe he) _

theorem gridAxisDerivs_add (I : List (Fin k)) {f g : BandEuclidean k → F}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) :
    gridAxisDerivs I (fun x => f x + g x) = fun x => gridAxisDerivs I f x + gridAxisDerivs I g x := by
  induction I with
  | nil => rfl
  | cons i I ih =>
    funext x
    change gridAxisDeriv i (gridAxisDerivs I (fun x => f x + g x)) x = _
    rw [ih]
    unfold gridAxisDeriv
    rw [fderiv_fun_add ((gridAxisDerivs_smooth hf I).differentiable (by simp) x)
      ((gridAxisDerivs_smooth hg I).differentiable (by simp) x)]
    rfl

private theorem gridAxisDeriv_swap (i j : Fin k) {f : BandEuclidean k → F}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) :
    gridAxisDeriv i (gridAxisDeriv j f) = gridAxisDeriv j (gridAxisDeriv i f) := by
  funext x
  simp only [gridAxisDeriv]
  have hd := (hf.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)).differentiable
    (by simp) x
  unfold gridAxisDeriv
  rw [fderiv_clm_apply hd (differentiableAt_const _), fderiv_clm_apply hd (differentiableAt_const _)]
  simp
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simpa using (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)))) _ _

theorem gridAxisDerivs_perm {I J : List (Fin k)} (h : I.Perm J)
    {f : BandEuclidean k → F} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) :
    gridAxisDerivs I f = gridAxisDerivs J f := by
  induction h with
  | nil => rfl
  | cons i _ ih =>
    exact congrArg (gridAxisDeriv i) ih
  | swap i j I => exact gridAxisDeriv_swap j i (gridAxisDerivs_smooth hf I)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end Derivatives

theorem gridAxisDerivs_schwartz {k : ℕ} (I : List (Fin k)) (f : 𝓢(BandEuclidean k, ℂ)) :
    gridAxisDerivs I f = bandLineDerivatives I f := by
  induction I with
  | nil => rfl
  | cons i I ih =>
    funext x
    change gridAxisDeriv i (gridAxisDerivs I f) x = (∂_{EuclideanSpace.single i (1 : ℝ)}
      (bandLineDerivatives I f)) x
    rw [ih, SchwartzMap.lineDerivOp_apply_eq_fderiv]
    rfl

end ShowcaseProofs.D
