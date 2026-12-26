module

public import Lean_Code.Update.LatticeBankLayout

@[expose] public section

/-! Exterior readings occupy disjoint axes. Extension by zero and
restriction to a subcollection of these coordinates are contractions. -/
noncomputable section
set_option autoImplicit false

open Finset
open scoped ENNReal Topology
namespace SCSUpdate.Lattice
open Density Channels
open Classical

variable {r m : ℕ}

namespace Bank
section Embed

variable {I J : Type} {e : I → J} (he : Function.Injective e)

def push {e : I → J} (he : Function.Injective e) : Op I J where
  toFun x := Function.extend e x 0
  map_add' x y := by
    funext j
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i,rfl⟩ := hj
      simp only [he.extend_apply, Pi.add_apply]
    · simp [Function.extend_apply' _ _ _ hj]
  map_smul' t x := by
    funext j
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i,rfl⟩ := hj
      simp only [he.extend_apply, Pi.smul_apply, RingHom.id_apply]
    · simp [Function.extend_apply' _ _ _ hj]

theorem push_apply (x : I → ℝ) (i : I) : push he x (e i) = x i := he.extend_apply _ _ _

theorem push_zero (x : I → ℝ) {j : J} (hj : j ∉ Set.range e) : push he x j = 0 :=
  Function.extend_apply' _ _ _ hj

def pull (e : I → J) : Op J I := LinearMap.funLeft ℝ ℝ e

theorem pull_apply (e : I → J) (x : J → ℝ) (i : I) : pull e x i = x (e i) := rfl

variable [Fintype I] [Fintype J] {p : ℝ}

theorem countNorm_push (hp : 0 < p) (x : I → ℝ) : countNorm p (push he x) = countNorm p x := by
  unfold countNorm
  congr 1
  symm
  refine Fintype.sum_of_injective e he _ _ ?_ (fun i => by rw [push_apply])
  intro j hj
  rw [push_zero he x hj, norm_zero, Real.zero_rpow hp.ne']

include he in
theorem countNorm_pull (hp : 0 < p) (x : J → ℝ) : countNorm p (pull e x) ≤ countNorm p x := by
  unfold countNorm
  apply Real.rpow_le_rpow (by positivity) _ (by positivity)
  have he' : Set.InjOn e ↑(univ : Finset I) := he.injOn
  simp only [pull_apply]
  rw [← sum_image (f := fun j => ‖x j‖ ^ p) he']
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)

theorem sum_push {E : Type} [AddCommGroup E] [Module ℝ E] (x : I → ℝ) (v : J → E) :
    ∑ j, push he x j • v j = ∑ i, x i • v (e i) := by
  symm
  refine Fintype.sum_of_injective e he _ _ ?_ (fun i => by rw [push_apply])
  intro j hj
  rw [push_zero he x hj, zero_smul]

end Embed

variable (P : Bank r m) (j : Fin m)

def obsL : Op (Fin P.n) (Fin r × P.G) where
  toFun := P.obs j
  map_add' x y := by
    funext a
    simp only [obs, Pi.add_apply, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  map_smul' t x := by
    funext a
    simp only [obs, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    split_ifs <;> ring

def includeRow (v : P.Row) : Fin r × P.G := (v.1,v.2.val)

theorem row_inj : Function.Injective P.includeRow := by
  intro u v he
  have h := Prod.mk.inj (show (u.1,u.2.val) = (v.1,v.2.val) from he)
  exact Prod.ext h.1 (Subtype.ext h.2)

def exterior : Op (Fin P.n) P.Site :=
  (push (P.axis_inj j)).comp ((pull P.includeRow).comp (P.obsL j))

def readAxes : Op P.Site (Fin r × P.G) :=
  (push P.row_inj).comp (pull (P.axis j))

theorem exterior_norm {p : ℝ} (hp : 0 < p) (x : Fin P.n → ℝ) :
    countNorm p (P.exterior j x) ≤ countNorm p (P.obs j x) := by
  rw [exterior, LinearMap.comp_apply, countNorm_push _ hp, LinearMap.comp_apply]
  exact countNorm_pull P.row_inj hp _

theorem read_norm {p : ℝ} (hp : 0 < p) (y : P.Site → ℝ) :
    countNorm p (P.readAxes j y) ≤ countNorm p y := by
  rw [readAxes, LinearMap.comp_apply, countNorm_push _ hp]
  exact countNorm_pull (P.axis_inj j) hp _

theorem read_exterior (x : Fin P.n → ℝ) (l : Fin r) (z : P.G) (hz : z ≠ 0) :
    P.readAxes j (P.exterior j x) (l,z) = P.obs j x (l,z) := by
  let v : P.Row := (l,⟨z,hz⟩)
  change push P.row_inj _ (P.includeRow v) = _
  rw [push_apply, pull_apply, exterior, LinearMap.comp_apply, push_apply]
  rfl

theorem exterior_sum {E : Type} [AddCommGroup E] [Module ℝ E] (x : Fin P.n → ℝ)
    (f : P.Grid → ℝ) (T : ℝ → Fin r → E) :
    ∑ z, P.exterior j x z • T (f z.val) (P.tag j z) =
      ∑ l : Fin r, ∑ u : {g : P.G // g ≠ 0}, P.obs j x (l,u.val) •
        T (f (Pi.single (j,l) u.val)) l := by
  rw [exterior, LinearMap.comp_apply, sum_push, Fintype.sum_prod_type]
  simp only [tag_axis]
  rfl

end Bank
end SCSUpdate.Lattice
