module

public import Mathlib

@[expose] public section

/-! Norm and eigenvector identities for the ordered tensor-coordinate products. -/

noncomputable section
open Finset

namespace ShowcaseProofs.D

section
variable {𝕜 X ι : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

def orderedOperatorProduct (I : List ι) (T : ι → X →L[𝕜] X) : X →L[𝕜] X :=
  (I.map T).prod

theorem orderedOperatorProduct_norm_le (I : List ι) (T : ι → X →L[𝕜] X)
    {A : ℝ} (hA : 0 ≤ A) (h : ∀ i ∈ I, ‖T i‖ ≤ A) :
    ‖orderedOperatorProduct I T‖ ≤ A ^ I.length := by
  induction I with
  | nil =>
    change ‖ContinuousLinearMap.id 𝕜 X‖ ≤ A ^ 0
    rw [pow_zero]
    exact ContinuousLinearMap.norm_id_le
  | cons i I ih =>
    change ‖T i * orderedOperatorProduct I T‖ ≤ A ^ (I.length + 1)
    rw [pow_succ']
    exact (norm_mul_le _ _).trans (mul_le_mul (h i (List.mem_cons_self ..))
      (ih fun j hj => h j (List.mem_cons_of_mem i hj)) (norm_nonneg _) hA)

theorem orderedOperatorProduct_eigen (I : List ι) (T : ι → X →L[𝕜] X)
    (x : X) (c : ι → 𝕜) (h : ∀ i ∈ I, T i x = c i • x) :
    orderedOperatorProduct I T x = (I.map c).prod • x := by
  induction I with
  | nil => simp [orderedOperatorProduct]
  | cons i I ih =>
    change T i (orderedOperatorProduct I T x) = (c i * (I.map c).prod) • x
    rw [ih (fun j hj => h j (List.mem_cons_of_mem i hj)), map_smul,
      h i (List.mem_cons_self ..), smul_smul, mul_comm]

def coordinateOperatorProduct (n : ℕ) (T : Fin n → X →L[𝕜] X) : X →L[𝕜] X :=
  orderedOperatorProduct (List.finRange n) T

theorem coordinateOperatorProduct_norm_le (n : ℕ) (T : Fin n → X →L[𝕜] X)
    {A : ℝ} (hA : 0 ≤ A) (h : ∀ i, ‖T i‖ ≤ A) :
    ‖coordinateOperatorProduct n T‖ ≤ A ^ n := by
  simpa only [coordinateOperatorProduct, List.length_finRange] using
    orderedOperatorProduct_norm_le (List.finRange n) T hA (fun i _ => h i)

theorem coordinateOperatorProduct_eigen (n : ℕ) (T : Fin n → X →L[𝕜] X)
    (x : X) (c : Fin n → 𝕜) (h : ∀ i, T i x = c i • x) :
    coordinateOperatorProduct n T x = (∏ i, c i) • x := by
  rw [coordinateOperatorProduct, orderedOperatorProduct_eigen _ T x c (fun i _ => h i),
    ← List.ofFn_id, List.map_ofFn, Function.comp_id, List.prod_ofFn]

theorem orderedOperatorProduct_commute {S : X →L[𝕜] X} (I : List ι)
    (T : ι → X →L[𝕜] X) (h : ∀ i ∈ I, Commute S (T i)) :
    Commute S (orderedOperatorProduct I T) := by
  induction I with
  | nil => exact Commute.one_right S
  | cons i I ih =>
    exact (h i (List.mem_cons_self ..)).mul_right (ih fun j hj => h j (List.mem_cons_of_mem i hj))

end

end ShowcaseProofs.D
