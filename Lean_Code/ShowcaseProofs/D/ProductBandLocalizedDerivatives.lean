module

public import Lean_Code.ShowcaseProofs.D.ProductBandLeibniz
public import Mathlib.Data.List.Sublists

@[expose] public section

/-! Uniform derivative bounds on the fixed support of the localized symbols. -/

noncomputable section
open Finset Set
open scoped SchwartzMap

namespace ShowcaseProofs.D

def bandRectangleCutoff (k : ℕ) : 𝓢(BandEuclidean k, ℂ) :=
  (hasCompactSupport_localizedBandSymbol (fun _ : BandEuclidean k => 1) (fun _ => 0)).toSchwartzMap
    (contDiff_localizedBandSymbol contDiff_const (fun _ => 0))

@[simp] theorem bandRectangleCutoff_apply {k : ℕ} (x : BandEuclidean k) :
    bandRectangleCutoff k x = ∏ i, (dyadicAnnular (x i) : ℂ) := by
  simp [bandRectangleCutoff, localizedBandSymbol]

def bandRectangleAnnulus (k : ℕ) : Set (BandEuclidean k) :=
  {x | ∀ i, (1 : ℝ) / 2 ≤ |x i| ∧ |x i| ≤ 2}

theorem tsupport_bandRectangleCutoff_subset (k : ℕ) :
    tsupport (bandRectangleCutoff k : BandEuclidean k → ℂ) ⊆ bandRectangleAnnulus k := by
  apply closure_minimal
  · intro x hx i
    change bandRectangleCutoff k x ≠ 0 at hx
    have hz (hi : |x i| ≤ 1 / 2 ∨ 2 ≤ |x i|) : bandRectangleCutoff k x = 0 := by
      rw [bandRectangleCutoff_apply]
      exact prod_eq_zero (mem_univ i) (by simp [dyadicAnnular_eq_zero hi])
    exact ⟨le_of_not_gt fun h => hx (hz (Or.inl h.le)), le_of_not_gt fun h => hx (hz (Or.inr h.le))⟩
  · rw [show bandRectangleAnnulus k =
      ⋂ i : Fin k, {x : BandEuclidean k | (1 : ℝ) / 2 ≤ |x i| ∧ |x i| ≤ 2} by
      ext x
      simp only [bandRectangleAnnulus, mem_setOf_eq, mem_iInter]]
    apply isClosed_iInter
    intro i
    have h : Continuous (fun x : BandEuclidean k => |x i|) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.abs
    exact (isClosed_le continuous_const h).inter (isClosed_le h continuous_const)

def localizedBandSchwartz {k : ℕ} (m : 𝓢(BandEuclidean k, ℂ)) (j : Fin k → ℤ) :
    𝓢(BandEuclidean k, ℂ) :=
  bandSchwartzMul (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (bandRectangleDilation j) m)
    (bandRectangleCutoff k)

@[simp] theorem localizedBandSchwartz_apply {k : ℕ} (m : 𝓢(BandEuclidean k, ℂ))
    (j : Fin k → ℤ) (x : BandEuclidean k) :
    localizedBandSchwartz m j x = localizedBandSymbol m j x := by
  simp only [localizedBandSchwartz, bandSchwartzMul_apply, bandRectangleCutoff_apply, localizedBandSymbol]
  rfl

def bandMixedDerivativeBound {k : ℕ} (m : 𝓢(BandEuclidean k, ℂ)) (B : ℝ) : Prop :=
  ∀ (I : List (Fin k)), (∀ i, I.count i ≤ 8) →
    ∀ x : BandEuclidean k, (∀ i, x i ≠ 0) →
      (I.map (fun i => |x i|)).prod * ‖bandLineDerivatives I m x‖ ≤ B

private theorem norm_bandLineDerivatives_rescale_le {k : ℕ} {m : 𝓢(BandEuclidean k, ℂ)}
    {B : ℝ} (hm : bandMixedDerivativeBound m B) (I : List (Fin k)) (hI : ∀ i, I.count i ≤ 8)
    (j : Fin k → ℤ) {x : BandEuclidean k} (hx : x ∈ bandRectangleAnnulus k) :
    ‖bandLineDerivatives I (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (bandRectangleDilation j) m) x‖ ≤
      (2 : ℝ) ^ I.length * B := by
  let u := bandRectangleDilation j x
  let D := (I.map (fun i => (2 : ℝ) ^ j i)).prod
  have hD : 0 ≤ D := List.prod_nonneg (List.forall_mem_map.mpr fun i _ => by positivity)
  have hu0 (i : Fin k) : u i ≠ 0 := by
    have hxi := (hx i).1
    have hxn : x i ≠ 0 := abs_pos.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hxi)
    exact mul_ne_zero (zpow_ne_zero _ (by norm_num)) hxn
  have he (J : List (Fin k)) :
      (J.map (fun i => |u i|)).prod =
        (J.map (fun i => (2 : ℝ) ^ j i)).prod * (J.map (fun i => |x i|)).prod := by
    induction J with
    | nil => simp
    | cons i tail ih =>
      have hi : |u i| = (2 : ℝ) ^ j i * |x i| := by
        change |(2 : ℝ) ^ j i * x i| = _
        rw [abs_mul, abs_of_pos (by positivity)]
      simp only [List.map_cons, List.prod_cons, hi, ih]
      ring
  have hl (J : List (Fin k)) :
      ((1 : ℝ) / 2) ^ J.length ≤ (J.map (fun i => |x i|)).prod := by
    induction J with
    | nil => simp
    | cons i tail ih =>
      simp only [List.length_cons, pow_succ', List.map_cons, List.prod_cons]
      exact mul_le_mul (hx i).1 ih (by positivity) (abs_nonneg _)
  have h := hm I hI u hu0
  rw [he] at h
  have h' : ((1 : ℝ) / 2) ^ I.length * (D * ‖bandLineDerivatives I m u‖) ≤ B := by
    refine (mul_le_mul_of_nonneg_right (hl I) (mul_nonneg hD (norm_nonneg _))).trans ?_
    simpa only [D, mul_left_comm, mul_assoc] using h
  rw [bandLineDerivatives_rescale, smul_apply, norm_smul, Real.norm_of_nonneg hD]
  have hc : 0 < ((1 : ℝ) / 2) ^ I.length := by positivity
  have hmul : ((1 : ℝ) / 2) ^ I.length * (D * ‖bandLineDerivatives I m u‖) ≤
      ((1 : ℝ) / 2) ^ I.length * ((2 : ℝ) ^ I.length * B) := by
    rw [← mul_assoc _ ((2 : ℝ) ^ I.length) B, ← mul_pow,
      show (1 : ℝ) / 2 * 2 = 1 by norm_num, one_pow, one_mul]
    exact h'
  exact le_of_mul_le_mul_left hmul hc

/-- For each derivative list, the localized estimates are uniform in the
dyadic scale of every coordinate. -/
theorem localizedBandSchwartz_derivative_bound (k : ℕ) (I : List (Fin k))
    (hI : ∀ i, I.count i ≤ 8) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (m : 𝓢(BandEuclidean k, ℂ)) {B : ℝ}, 0 ≤ B →
      bandMixedDerivativeBound m B → ∀ (j : Fin k → ℤ) (x : BandEuclidean k),
        ‖bandLineDerivatives I (localizedBandSchwartz m j) x‖ ≤ M * B := by
  classical
  let U := I.sublists.toFinset
  let p := bandRectangleCutoff k
  let S := ∑ J ∈ U, ‖(bandLineDerivatives J p).toBoundedContinuousFunction‖
  have hS : 0 ≤ S := sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨(2 : ℝ) ^ I.length * ((2 : ℝ) ^ I.length * S), by positivity, ?_⟩
  intro m B hB hm j x
  let f := SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (bandRectangleDilation j) m
  have hh (U₁ U₂ : List (Fin k)) (h₁ : U₁.Sublist I) (h₂ : U₂.Sublist I) :
      ‖bandLineDerivatives U₁ f x‖ * ‖bandLineDerivatives U₂ p x‖ ≤ (2 : ℝ) ^ I.length * S * B := by
    by_cases hx : x ∈ tsupport (p : BandEuclidean k → ℂ)
    · have hb := norm_bandLineDerivatives_rescale_le hm U₁
        (fun i => (h₁.count_le i).trans (hI i)) j (tsupport_bandRectangleCutoff_subset k hx)
      have hb₁ : ‖bandLineDerivatives U₁ f x‖ ≤ (2 : ℝ) ^ I.length * B :=
        hb.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h₁.length_le) hB)
      have hn₂ : ‖(bandLineDerivatives U₂ p).toBoundedContinuousFunction‖ ≤ S :=
        single_le_sum (f := fun J => ‖(bandLineDerivatives J p).toBoundedContinuousFunction‖)
          (fun _ _ => norm_nonneg _) (List.mem_toFinset.mpr (List.mem_sublists.mpr h₂))
      have hb₂ : ‖bandLineDerivatives U₂ p x‖ ≤ S :=
        (BoundedContinuousFunction.norm_coe_le_norm (bandLineDerivatives U₂ p).toBoundedContinuousFunction x).trans hn₂
      exact (mul_le_mul hb₁ hb₂ (norm_nonneg _) (by positivity)).trans_eq (by ring)
    · have hz : bandLineDerivatives U₂ p x = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => hx (tsupport_bandLineDerivatives_subset U₂ p h))
      simp only [hz, norm_zero, mul_zero]
      positivity
  exact (norm_bandLineDerivatives_mul_le I f p x hh).trans_eq (by ring)

end ShowcaseProofs.D
