module

public import Lean_Code.ShowcaseProofs.D.FiniteGridDerivatives
public import Lean_Code.ShowcaseProofs.D.FiniteGridSymbol

@[expose] public section

/-! Weighted Leibniz bounds for the fixed grid compensation. -/

noncomputable section
open Finset Filter
open scoped SchwartzMap Topology

namespace ShowcaseProofs.D

private theorem gridAxisDeriv_mul {k : ℕ} (i : Fin k) {f g : BandEuclidean k → ℂ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) :
    gridAxisDeriv i (fun x => f x * g x) =
      fun x => gridAxisDeriv i f x * g x + f x * gridAxisDeriv i g x := by
  funext x
  unfold gridAxisDeriv
  rw [fderiv_fun_mul (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  simp [add_comm, mul_comm]

def gridDerivativeWeight {k : ℕ} (w : Fin k → ℝ) (I : List (Fin k)) : ℝ :=
  (I.map w).prod

theorem gridDerivativeWeight_nonneg {k : ℕ} {w : Fin k → ℝ} (hw : ∀ i, 0 ≤ w i)
    (I : List (Fin k)) : 0 ≤ gridDerivativeWeight w I :=
  List.prod_nonneg (List.forall_mem_map.mpr fun i _ => hw i)

@[simp] theorem gridDerivativeWeight_append_singleton {k : ℕ} (w : Fin k → ℝ)
    (I : List (Fin k)) (i : Fin k) :
    gridDerivativeWeight w (I ++ [i]) = gridDerivativeWeight w I * w i := by
  simp [gridDerivativeWeight]

private theorem weighted_gridAxisDerivs_mul_le {k : ℕ} (I : List (Fin k))
    {f g : BandEuclidean k → ℂ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g)
    (x : BandEuclidean k) {w : Fin k → ℝ} (hw : ∀ i, 0 < w i) {B : ℝ}
    (h : ∀ U V : List (Fin k), U.Sublist I → V.Sublist I →
      (gridDerivativeWeight w U * ‖gridAxisDerivs U f x‖) *
        (gridDerivativeWeight w V * ‖gridAxisDerivs V g x‖) ≤ B) :
    gridDerivativeWeight w I * ‖gridAxisDerivs I (fun y => f y * g y) x‖ ≤ 2 ^ I.length * B := by
  induction I using List.reverseRecOn generalizing f g B with
  | nil =>
    simpa [gridAxisDerivs, gridDerivativeWeight, norm_mul] using
      h [] [] (List.Sublist.refl []) (List.Sublist.refl [])
  | append_singleton rest i ih =>
    have h₁ (U V : List (Fin k)) (hU : U.Sublist rest) (hV : V.Sublist rest) :
        (gridDerivativeWeight w U * ‖gridAxisDerivs U (gridAxisDeriv i f) x‖) *
          (gridDerivativeWeight w V * ‖gridAxisDerivs V g x‖) ≤ B / w i := by
      apply (le_div_iff₀ (hw i)).mpr
      have H := h _ _ (hU.append (List.Sublist.refl [i])) (hV.trans (List.sublist_append_left _ _))
      rw [gridDerivativeWeight_append_singleton, gridAxisDerivs_append] at H
      rw [show gridAxisDerivs [i] f = gridAxisDeriv i f from rfl] at H
      refine le_trans (le_of_eq ?_) H
      ring
    have h₂ (U V : List (Fin k)) (hU : U.Sublist rest) (hV : V.Sublist rest) :
        (gridDerivativeWeight w U * ‖gridAxisDerivs U f x‖) *
          (gridDerivativeWeight w V * ‖gridAxisDerivs V (gridAxisDeriv i g) x‖) ≤ B / w i := by
      apply (le_div_iff₀ (hw i)).mpr
      have H := h _ _ (hU.trans (List.sublist_append_left _ _)) (hV.append (List.Sublist.refl [i]))
      rw [gridDerivativeWeight_append_singleton, gridAxisDerivs_append] at H
      rw [show gridAxisDerivs [i] g = gridAxisDeriv i g from rfl] at H
      refine le_trans (le_of_eq ?_) H
      ring
    let f' := gridAxisDeriv i f
    let g' := gridAxisDeriv i g
    rw [gridDerivativeWeight_append_singleton, gridAxisDerivs_append]
    change (gridDerivativeWeight w rest * w i) *
      ‖gridAxisDerivs rest (gridAxisDeriv i (fun y => f y * g y)) x‖ ≤ _
    rw [gridAxisDeriv_mul i hf hg]
    rw [gridAxisDerivs_add rest ((gridAxisDeriv_smooth hf i).mul hg)
      (hf.mul (gridAxisDeriv_smooth hg i))]
    let X := gridAxisDerivs rest (fun y => f' y * g y) x
    let Y := gridAxisDerivs rest (fun y => f y * g' y) x
    let W := gridDerivativeWeight w rest
    have hW : 0 ≤ W := gridDerivativeWeight_nonneg (fun i => (hw i).le) rest
    change W * w i * ‖X + Y‖ ≤ _
    have hsum := add_le_add (ih (gridAxisDeriv_smooth hf i) hg h₁)
      (ih hf (gridAxisDeriv_smooth hg i) h₂)
    change W * ‖X‖ + W * ‖Y‖ ≤ _ at hsum
    calc
      _ ≤ W * w i * (‖X‖ + ‖Y‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (mul_nonneg hW (hw i).le)
      _ = w i * (W * ‖X‖ + W * ‖Y‖) := by ring
      _ ≤ w i * ((2 : ℝ) ^ rest.length * (B / w i) + 2 ^ rest.length * (B / w i)) :=
        mul_le_mul_of_nonneg_left hsum (hw i).le
      _ = _ := by
        simp only [List.length_append, List.length_singleton, pow_succ]
        field_simp [(hw i).ne']
        ring

def finiteGridMixedDerivativeBound {k : ℕ} (m : BandEuclidean k → ℂ) (B : ℝ) : Prop :=
  ∀ I : List (Fin k), (∀ i, I.count i ≤ 8) → ∀ x : BandEuclidean k,
    (∀ i, |x i| ≤ 3 / 4) → (∀ i, x i ≠ 0) →
    gridDerivativeWeight (fun i => |x i|) I * ‖gridAxisDerivs I m x‖ ≤ B

theorem exists_finiteGridSymbolDerivativeBound (k : ℕ) [NeZero k] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : BandEuclidean k → ℂ)
      (hm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) m) {B : ℝ}, 0 ≤ B →
      finiteGridMixedDerivativeBound m B →
      bandMixedDerivativeBound (finiteGridSymbol m hm) (C * B) := by
  classical
  let χ := finiteGridCompensatorSchwartz k
  let U := Finset.biUnion (Finset.range (8 * k + 1)) (fun n =>
    (Finset.univ : Finset (Fin n → Fin k)).image fun f => List.ofFn f)
  let A := ∑ I ∈ U, ‖(bandLineDerivatives I χ).toBoundedContinuousFunction‖
  have hA : 0 ≤ A := sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨(2 : ℝ) ^ (8 * k) * A, by positivity, ?_⟩
  intro m hm B hB hmB I hI x hx
  have hlen : I.length ≤ 8 * k := by
    have he : ∑ i : Fin k, I.count i = I.length := by
      clear hI
      induction I with
      | nil => simp
      | cons a I ih =>
        have he (b : Fin k) : (a == b) = true ↔ b = a := by
          rw [beq_iff_eq]
          exact eq_comm
        simp only [List.count_cons, List.length_cons, he, sum_add_distrib, ih,
          Finset.sum_ite_eq', mem_univ, ite_true]
    rw [← he]
    calc
      _ ≤ ∑ _i : Fin k, 8 := sum_le_sum fun i _ => hI i
      _ = _ := by simp [Nat.mul_comm]
  let w (i : Fin k) := |x i|
  have hw (i : Fin k) : 0 < w i := abs_pos.mpr (hx i)
  change gridDerivativeWeight w I * ‖bandLineDerivatives I (finiteGridSymbol m hm) x‖ ≤ _
  rw [← gridAxisDerivs_schwartz I (finiteGridSymbol m hm)]
  change gridDerivativeWeight w I * ‖gridAxisDerivs I (fun y => m y * χ y) x‖ ≤ _
  have hh (U₁ U₂ : List (Fin k)) (h₁ : U₁.Sublist I) (h₂ : U₂.Sublist I) :
      (gridDerivativeWeight w U₁ * ‖gridAxisDerivs U₁ m x‖) *
        (gridDerivativeWeight w U₂ * ‖gridAxisDerivs U₂ χ x‖) ≤ A * B := by
    by_cases hxC : ∀ i, |x i| ≤ (3 : ℝ) / 4
    · have hU₂ : U₂ ∈ U := by
        refine mem_biUnion.mpr ⟨U₂.length, mem_range.mpr ?_, mem_image.mpr ?_⟩
        · exact Nat.lt_succ_of_le (h₂.length_le.trans hlen)
        · exact ⟨U₂.get, mem_univ _, List.ofFn_get _⟩
      have hχ : ‖gridAxisDerivs U₂ χ x‖ ≤ A := by
        rw [gridAxisDerivs_schwartz]
        exact (BoundedContinuousFunction.norm_coe_le_norm
          (bandLineDerivatives U₂ χ).toBoundedContinuousFunction x).trans
            (single_le_sum (f := fun I => ‖(bandLineDerivatives I χ).toBoundedContinuousFunction‖)
              (fun _ _ => norm_nonneg _) hU₂)
      have hW (V : List (Fin k)) : gridDerivativeWeight w V ≤ 1 := by
        induction V with
        | nil => simp [gridDerivativeWeight]
        | cons i V ih =>
          change w i * gridDerivativeWeight w V ≤ 1
          exact (mul_le_of_le_one_left (gridDerivativeWeight_nonneg (fun i => (hw i).le) V)
            (by dsimp [w]; linarith [hxC i])).trans ih
      have hb₁ := hmB U₁ (fun i => (h₁.count_le i).trans (hI i)) x hxC hx
      have hb₂ : gridDerivativeWeight w U₂ * ‖gridAxisDerivs U₂ χ x‖ ≤ A :=
        ((mul_le_mul_of_nonneg_right (hW U₂) (norm_nonneg _)).trans_eq (one_mul _)).trans hχ
      exact (mul_le_mul hb₁ hb₂ (mul_nonneg (gridDerivativeWeight_nonneg (fun i => (hw i).le) U₂) (norm_nonneg _)) hB).trans_eq (mul_comm B A)
    · push Not at hxC
      obtain ⟨i, hi⟩ := hxC
      have ho : IsOpen {y : BandEuclidean k | (2 : ℝ) / 3 < |y i|} :=
        isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.abs
      have he : (χ : BandEuclidean k → ℂ) =ᶠ[𝓝 x] (0 : BandEuclidean k → ℂ) := by
        filter_upwards [ho.mem_nhds (show (2 : ℝ) / 3 < |x i| by linarith)] with y hy
        change finiteGridCompensator y = 0
        exact div_eq_zero_iff.mpr (Or.inl (by
          exact_mod_cast finiteGridPartitionProduct_zero i (show (2 : ℝ) / 3 < |y i| from hy).le))
      have hz (V : List (Fin k)) : gridAxisDerivs V (0 : BandEuclidean k → ℂ) = 0 := by
        induction V with
        | nil => rfl
        | cons i V ih =>
          change gridAxisDeriv i (gridAxisDerivs V 0) = 0
          rw [ih]
          funext y
          simp [gridAxisDeriv, fderiv_const]
      rw [(gridAxisDerivs_eventuallyEq U₂ he).eq_of_nhds, hz U₂]
      simpa using mul_nonneg hA hB
  refine (weighted_gridAxisDerivs_mul_le I hm (finiteGridCompensator_smooth k) x hw hh).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hlen) (mul_nonneg hA hB)

end ShowcaseProofs.D
