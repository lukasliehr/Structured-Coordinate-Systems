module

public import Lean_Code.Update.LatticeDecoderCore

@[expose] public section

/-! Lift a single face decoder to the passive coordinate. All estimates
use the counting norm on the whole array. -/
noncomputable section
set_option autoImplicit false

open Finset
namespace SCSUpdate.Lattice
namespace Decode

open Setup
variable {F : Scale} {s ε p H B C : ℝ} {r : ℕ} (P : Setup F s ε)

variable {I J R : Type}

def trial (D : RawPair I →ₗ[ℝ] (J → ℝ)) (R : Type) :
    RawPair (I × R) →ₗ[ℝ] (J × R → ℝ) where
  toFun x j := D ((fun i => x.1 (i,j.2)),(fun i => x.2 (i,j.2))) j.1
  map_add' x y := by
    funext j
    exact congrFun (D.map_add ((fun i => x.1 (i,j.2)),(fun i => x.2 (i,j.2)))
      ((fun i => y.1 (i,j.2)),(fun i => y.2 (i,j.2)))) _
  map_smul' t x := by
    funext j
    exact congrFun (D.map_smul t ((fun i => x.1 (i,j.2)),(fun i => x.2 (i,j.2)))) _

theorem two_bound [Fintype I] [Fintype J] [Fintype R] {K : ℝ} (hp : 1 ≤ p) (hK : 0 ≤ K)
    (x : J × R → ℝ) (y z : I × R → ℝ)
    (h : ∀ t, countNorm p (fun j => x (j,t)) ≤
      K * (countNorm p (fun i => y (i,t)) + countNorm p (fun i => z (i,t)))) :
    countNorm p x ≤ K * (countNorm p y + countNorm p z) := by
  have hp0 := zero_lt_one.trans_le hp
  let a (t : R) := countNorm p (fun i => y (i,t))
  let b (t : R) := countNorm p (fun i => z (i,t))
  rw [countNorm_prod_right hp0 x, countNorm_prod_right hp0 y, countNorm_prod_right hp0 z]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (countNorm_add_le hp a b) hK)
  rw [← Real.norm_of_nonneg hK, ← countNorm_smul hp0]
  apply countNorm_mono hp0
  intro t
  rw [Real.norm_of_nonneg (countNorm_nonneg _ _), Pi.smul_apply, smul_eq_mul, Pi.add_apply,
    Real.norm_of_nonneg (mul_nonneg hK (add_nonneg (countNorm_nonneg _ _) (countNorm_nonneg _ _)))]
  exact h t

theorem left_right [Fintype I] [Fintype R] (A : Op I J) (Q : Op R R) (x : I × R → ℝ) :
    left A R (right I Q x) = right J Q (left A R x) := by
  exact LinearMap.congr_fun (pair_comp (LinearMap.id : Op J J) Q A
    (LinearMap.id : Op R R)).symm x

def rowBound (p : ℝ) (x : P.Input r → ℝ) (C : ℝ) : Prop :=
  (∀ U, countNorm p (left (P.face p U) (Fin r) x) ≤ C) ∧
  ∀ j U, countNorm p (left (P.guard p j U) (Fin r) x) ≤ C

def Multi (r : ℕ) (p w K : ℝ) (T : Finset P.Dims) (l : P.Dims) : Prop :=
  ∃ D : RawPair (P.Output r) →ₗ[ℝ] (P.Input r → ℝ),
    (∀ x, D (w • left (P.face p T) (Fin r) x, left (P.guard p l T) (Fin r) x) =
      left (returnMap P T) (Fin r) x) ∧
    (∀ y z U, w * countNorm p (left (P.face p U) (Fin r) (D (y,z))) ≤
      K * (countNorm p y + countNorm p z)) ∧
    (∀ y z j U, countNorm p (left (P.guard p j U) (Fin r) (D (y,z))) ≤
      K * (countNorm p y + countNorm p z)) ∧
    (T ≠ univ → ∀ y z, left (P.face p univ) (Fin r) (D (y,z)) = 0)

theorem multiple {T : Finset P.Dims} {l : P.Dims} {w K : ℝ} (hp : 1 ≤ p)
    (hK : 0 ≤ K) (hw : 0 ≤ w) (h : Rebuild P p w K T l) : Multi P r p w K T l := by
  obtain ⟨D,hi,hf,hg,hz⟩ := h
  refine ⟨trial D (Fin r), ?_, ?_, ?_, ?_⟩
  · intro x
    funext j
    exact congrFun (hi (fun i => x (i,j.2))) j.1
  · intro y z U
    rw [← Real.norm_of_nonneg hw, ← countNorm_smul (zero_lt_one.trans_le hp)]
    apply two_bound hp hK
    intro t
    change countNorm p (w • P.face p U (D ((fun i => y (i,t)),(fun i => z (i,t))))) ≤ _
    rw [countNorm_smul (zero_lt_one.trans_le hp), Real.norm_of_nonneg hw]
    exact hf _ _ U
  · intro y z j U
    exact two_bound hp hK _ _ _ fun t => hg (fun i => y (i,t)) (fun i => z (i,t)) j U
  · intro hT y z
    funext j
    exact congrFun (hz hT (fun i => y (i,j.2)) (fun i => z (i,j.2))) j.1

theorem W_of_rows {σ : Fin r → ℝ} {x : P.Input r → ℝ} (h : rowBound P p x C)
    (hpen : countNorm p (right P.Rows (Penalty.penalty σ H)
      (left (P.face p univ) (Fin r) x)) ≤ C) : P.W σ p H x ≤ C := by
  apply P.W_le.mpr
  intro i
  cases i with
  | face T => exact h.1 T
  | guard l T => exact h.2 l T
  | penalty =>
    rw [← left_right] at hpen
    exact hpen

theorem W_noPenalty (σ : Fin r → ℝ) (H : ℝ) (hp : 0 < p) (hc : 0 ≤ C)
    {x : P.Input r → ℝ} (h : rowBound P p x C)
    (hz : left (P.face p univ) (Fin r) x = 0) : P.W σ p H x ≤ C :=
  W_of_rows P h (by rw [hz, map_zero, countNorm_zero hp]; exact hc)

theorem W_along [NeZero r] {σ : Fin r → ℝ} (hs : ∀ i, |σ i| = 1) (H : ℝ)
    (hp : 1 < p) (hc : 0 ≤ C) {x : P.Input r → ℝ} (h : rowBound P p x C) :
    P.W σ p H (right P.Array (Penalty.along σ) x) ≤ C := by
  have hp0 := zero_lt_one.trans hp
  have hu (y : P.Output r → ℝ) : countNorm p (right P.Rows (Penalty.along σ) y) ≤ countNorm p y :=
    (right_bound hp0 zero_le_one _ (fun t => (Penalty.along_bound σ p hs hp t).trans_eq
      (one_mul _).symm) y).trans_eq (one_mul _)
  have he (y : Fin r → ℝ) : Penalty.penalty σ H (Penalty.along σ y) = 0 := by
    rw [Penalty.along_dual σ p, map_smul, Penalty.penalty_direction σ H hs p, smul_zero]
  apply W_of_rows
  · constructor
    · intro U
      rw [left_right]
      exact (hu _).trans (h.1 U)
    · intro j U
      rw [left_right]
      exact (hu _).trans (h.2 j U)
  · rw [left_right]
    have hz (y : P.Output r → ℝ) :
        right P.Rows (Penalty.penalty σ H) (right P.Rows (Penalty.along σ) y) = 0 := by
      funext j
      exact congrFun (he (fun i => y (j.1,i))) j.2
    rw [hz, countNorm_zero hp0]
    exact hc

theorem W_penalty [NeZero r] {σ : Fin r → ℝ} (hs : ∀ i, |σ i| = 1)
    (hH : 1 ≤ H) (hp : 1 < p) (hc : 0 ≤ C) {x : P.Input r → ℝ}
    (hf : ∀ U, H * countNorm p (left (P.face p U) (Fin r) x) ≤ C)
    (hg : ∀ j U, countNorm p (left (P.guard p j U) (Fin r) x) ≤ C) : P.W σ p H x ≤ 2*C := by
  apply W_of_rows
  · constructor
    · intro U
      exact (le_mul_of_one_le_left (countNorm_nonneg _ _) hH).trans
        ((hf U).trans (by linarith))
    · intro j U
      exact (hg j U).trans (by linarith)
  · have hh := zero_le_one.trans hH
    exact (right_bound (zero_lt_one.trans hp) (by positivity : 0 ≤ 2 * H)
      _ (Penalty.penalty_bound σ H p hs hp hh) _).trans (by rw [mul_assoc]; gcongr; exact hf _)

end Decode
end SCSUpdate.Lattice
