module

public import Lean_Code.ShowcaseProofs.D.ProductBandLocalization

@[expose] public section

/-! Mixed Leibniz and scaling rules for the localized Schwartz symbol. -/

noncomputable section
open Finset
open scoped SchwartzMap LineDeriv

namespace ShowcaseProofs.D

def bandRectangleDilation {k : ℕ} (j : Fin k → ℤ) : BandEuclidean k ≃L[ℝ] BandEuclidean k where
  toFun := bandRectangleRescale j
  invFun := bandRectangleRescale (fun i => -j i)
  left_inv x := by
    ext i
    change (2 : ℝ) ^ (-j i) * ((2 : ℝ) ^ j i * x i) = x i
    rw [← mul_assoc, ← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero, one_mul]
  right_inv x := by
    ext i
    change (2 : ℝ) ^ (j i) * ((2 : ℝ) ^ (-j i) * x i) = x i
    rw [← mul_assoc, ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero, one_mul]
  map_add' x y := by
    ext i
    exact mul_add _ _ _
  map_smul' c x := by
    ext i
    change (2 : ℝ) ^ j i * (c * x i) = c * ((2 : ℝ) ^ j i * x i)
    ring
  continuous_toFun := (contDiff_bandRectangleRescale j).continuous
  continuous_invFun := (contDiff_bandRectangleRescale (fun i => -j i)).continuous

private theorem bandRectangleDilation_single {k : ℕ} (j : Fin k → ℤ) (i : Fin k) :
    bandRectangleDilation j (EuclideanSpace.single i (1 : ℝ)) =
      (2 : ℝ) ^ j i • EuclideanSpace.single i (1 : ℝ) := by
  ext a
  change (2 : ℝ) ^ j a * (EuclideanSpace.single i (1 : ℝ)) a =
    (2 : ℝ) ^ j i * (EuclideanSpace.single i (1 : ℝ)) a
  by_cases h : a = i <;> simp [PiLp.single_apply, h]

theorem bandLineDerivatives_rescale {k : ℕ} (I : List (Fin k)) (j : Fin k → ℤ)
    (m : 𝓢(BandEuclidean k, ℂ)) :
    bandLineDerivatives I (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (bandRectangleDilation j) m) =
      (I.map (fun i => (2 : ℝ) ^ j i)).prod •
        SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (bandRectangleDilation j) (bandLineDerivatives I m) := by
  induction I with
  | nil => simp [bandLineDerivatives]
  | cons i rest ih =>
    let e := bandRectangleDilation j
    let T : 𝓢(BandEuclidean k, ℂ) →L[ℝ] 𝓢(BandEuclidean k, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℝ e
    let d : BandEuclidean k := EuclideanSpace.single i 1
    change ∂_{d} (bandLineDerivatives rest (T m)) =
      ((2 : ℝ) ^ j i * (rest.map fun a => (2 : ℝ) ^ j a).prod) • T (∂_{d} (bandLineDerivatives rest m))
    rw [ih, LineDerivSMul.lineDerivOp_smul,
      SchwartzMap.lineDerivOp_compCLMOfContinuousLinearEquiv, bandRectangleDilation_single,
      LineDerivLeftSMul.lineDerivOp_left_smul, map_smul, smul_smul, mul_comm]

def bandSchwartzMul {k : ℕ} (f g : 𝓢(BandEuclidean k, ℂ)) : 𝓢(BandEuclidean k, ℂ) :=
  SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) f g

@[simp] theorem bandSchwartzMul_apply {k : ℕ} (f g : 𝓢(BandEuclidean k, ℂ)) (x : BandEuclidean k) :
    bandSchwartzMul f g x = f x * g x := by
  rw [bandSchwartzMul, SchwartzMap.pairing_apply_apply, ContinuousLinearMap.mul_apply']

theorem lineDeriv_bandSchwartzMul {k : ℕ} (d : BandEuclidean k) (f g : 𝓢(BandEuclidean k, ℂ)) :
    ∂_{d} (bandSchwartzMul f g) = bandSchwartzMul (∂_{d} f) g + bandSchwartzMul f (∂_{d} g) := by
  ext x
  have h : ((bandSchwartzMul f g : 𝓢(BandEuclidean k, ℂ)) : BandEuclidean k → ℂ) =
      (fun u => f u * g u) := funext (bandSchwartzMul_apply f g)
  simp only [SchwartzMap.lineDerivOp_apply_eq_fderiv, h, add_apply,
    bandSchwartzMul_apply]
  rw [fderiv_fun_mul f.differentiableAt g.differentiableAt]
  simp [add_comm, mul_comm]

theorem bandLineDerivatives_append {k : ℕ} (I J : List (Fin k)) (f : 𝓢(BandEuclidean k, ℂ)) :
    bandLineDerivatives (I ++ J) f = bandLineDerivatives I (bandLineDerivatives J f) := by
  simp only [bandLineDerivatives, List.foldr_append]

theorem bandLineDerivatives_add {k : ℕ} (I : List (Fin k)) (f g : 𝓢(BandEuclidean k, ℂ)) :
    bandLineDerivatives I (f + g) = bandLineDerivatives I f + bandLineDerivatives I g := by
  induction I with
  | nil => rfl
  | cons i rest ih =>
    change ∂_{EuclideanSpace.single i (1 : ℝ)} (bandLineDerivatives rest (f + g)) = _
    rw [ih, LineDerivAdd.lineDerivOp_add]
    rfl

/-- The mixed Leibniz formula has at most two choices per differentiation. -/
theorem norm_bandLineDerivatives_mul_le {k : ℕ} (I : List (Fin k)) (f g : 𝓢(BandEuclidean k, ℂ))
    (x : BandEuclidean k) {B : ℝ}
    (h : ∀ U V : List (Fin k), U.Sublist I → V.Sublist I →
      ‖bandLineDerivatives U f x‖ * ‖bandLineDerivatives V g x‖ ≤ B) :
    ‖bandLineDerivatives I (bandSchwartzMul f g) x‖ ≤ (2 : ℝ) ^ I.length * B := by
  induction I using List.reverseRecOn generalizing f g with
  | nil =>
    simpa only [bandLineDerivatives, List.foldr_nil, bandSchwartzMul_apply, norm_mul,
      List.length_nil, pow_zero, one_mul] using h [] [] (List.Sublist.refl []) (List.Sublist.refl [])
  | append_singleton rest i ih =>
    let d : BandEuclidean k := EuclideanSpace.single i 1
    have h₁ (U V : List (Fin k)) (hU : U.Sublist rest) (hV : V.Sublist rest) :
        ‖bandLineDerivatives U (∂_{d} f) x‖ * ‖bandLineDerivatives V g x‖ ≤ B := by
      change ‖bandLineDerivatives U (bandLineDerivatives [i] f) x‖ * _ ≤ _
      rw [← bandLineDerivatives_append]
      exact h _ _ (hU.append (List.Sublist.refl [i])) (hV.trans (List.sublist_append_left _ _))
    have h₂ (U V : List (Fin k)) (hU : U.Sublist rest) (hV : V.Sublist rest) :
        ‖bandLineDerivatives U f x‖ * ‖bandLineDerivatives V (∂_{d} g) x‖ ≤ B := by
      change ‖bandLineDerivatives U f x‖ * ‖bandLineDerivatives V (bandLineDerivatives [i] g) x‖ ≤ _
      rw [← bandLineDerivatives_append]
      exact h _ _ (hU.trans (List.sublist_append_left _ _)) (hV.append (List.Sublist.refl [i]))
    rw [bandLineDerivatives_append]
    change ‖bandLineDerivatives rest (∂_{d} (bandSchwartzMul f g)) x‖ ≤ _
    rw [lineDeriv_bandSchwartzMul, bandLineDerivatives_add, add_apply]
    refine (norm_add_le _ _).trans ((add_le_add (ih _ _ h₁) (ih _ _ h₂)).trans_eq ?_)
    simp only [List.length_append, List.length_singleton, pow_succ]
    ring

end ShowcaseProofs.D
