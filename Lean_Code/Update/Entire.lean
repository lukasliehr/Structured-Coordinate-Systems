module

public import Lean_Code.Update.EntireResidual
public import Lean_Code.Update.EntireCyclic
public import Lean_Code.Update.EntireEdit

@[expose] public section

/-! Complete parameter spaces of positive entire generators. Stationary
paths give the cyclic centers. At every center the next update may include
the prescribed principal and auxiliary translations. -/

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace SCSUpdate.Density.Entire
variable {s : ℝ} {D : Set ℝ} {even : Bool} {n m : ℕ}

theorem Ray.templates (A : Ray s D even) : HasTemplates s D even := by
  refine ⟨A.Path, inferInstance, inferInstance, inferInstance, Ray.Path.real,
    fun x r hr => x.mem hr, fun J hJ hD x ε he => x.uniform hJ hD he, ?_, A.residual_good⟩
  rintro U hU ⟨x,hx⟩
  obtain ⟨n,hn⟩ := x.cylinder_image (hU.mem_nhds hx)
  let T := x.val n
  obtain ⟨y,hy,hy'⟩ := hn T (edit_self _ _ _)
  refine ⟨y,hy,?_⟩
  rw [hy']
  refine ⟨T.center,T.cyclic,T.symm,?_,?_⟩
  · intro h t ht hts J hJ hj
    subst even
    refine T.accepts n ht.le (hts.le.trans (A.exp_ge n)) hJ ?_ hn
    intro p hp
    obtain ⟨k,hk⟩ := A.cofinal p (hj hp)
    exact (A.one_lt k).le.trans hk
  · intro h
    subst even
    have h2 : 2 ≤ A.exp n := (A.hilbert rfl) ▸ A.exp_ge n
    exact T.accepts n one_le_two h2 isCompact_singleton (by simp) hn

end SCSUpdate.Density.Entire

namespace SCSUpdate.Density
open Entire

theorem entireSpaces : EntireSpaces :=
  ⟨fun _ hs => ⟨(closedRay hs (by simp)).templates, (openRay hs).templates⟩,
    (closedRay one_lt_two (fun _ => rfl)).templates⟩

end SCSUpdate.Density
