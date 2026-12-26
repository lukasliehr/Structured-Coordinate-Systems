module

public import Lean_Code.ShowcaseProofs.D.ProductBandLocalizedDerivatives
public import Lean_Code.ShowcaseProofs.D.ProductBandCoefficientDecay

@[expose] public section

/-! Coefficients of the localized symbols have a uniform summable majorant. -/

noncomputable section
open MeasureTheory Set Finset
open scoped FourierTransform SchwartzMap

namespace ShowcaseProofs.D

theorem count_bandDerivativeList {k : ℕ} (r : Fin k → ℕ) (i : Fin k) :
    (bandDerivativeList r).count i = r i := by
  classical
  have h (J : List (Fin k)) :
      (J.flatMap fun a => List.replicate (r a) a).count i =
        (J.map fun a => if a = i then r a else 0).sum := by
    induction J with
    | nil => simp
    | cons a J ih => simp [List.count_replicate, ih]
  rw [bandDerivativeList, h, ← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]
  simp


private def bandRectangleBox (k : ℕ) : Set (BandEuclidean k) :=
  {u | ∀ i, |u i| ≤ 2}

private theorem isCompact_bandRectangleBox (k : ℕ) : IsCompact (bandRectangleBox k) := by
  let U : Set (Fin k → ℝ) := Set.pi univ (fun _ => Set.Icc (-2) 2)
  have hU : IsCompact U := isCompact_univ_pi fun _ => isCompact_Icc
  have he : bandRectangleBox k = WithLp.toLp 2 '' U := by
    ext x
    constructor
    · intro h
      exact ⟨x.ofLp, fun i _ => abs_le.mp (h i), WithLp.toLp_ofLp 2 x⟩
    · rintro ⟨y, hy, rfl⟩ i
      exact abs_le.mpr (hy i (mem_univ i))
  rw [he]
  exact hU.image (PiLp.continuous_toLp 2 _)

private theorem tsupport_localizedBandSchwartz_subset {k : ℕ}
    (m : 𝓢(BandEuclidean k, ℂ)) (j : Fin k → ℤ) :
    tsupport (localizedBandSchwartz m j : BandEuclidean k → ℂ) ⊆ bandRectangleBox k := by
  refine closure_minimal ?_ (isCompact_bandRectangleBox k).isClosed
  intro x hx i
  exact le_of_not_gt fun hi => hx (by
    rw [localizedBandSchwartz_apply]
    exact localizedBandSymbol_eq_zero m j i (Or.inr hi.le))

theorem localizedBandSchwartz_derivative_integral_bound (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : 𝓢(BandEuclidean k, ℂ)) {B : ℝ}, 0 ≤ B →
      bandMixedDerivativeBound m B → ∀ (j : Fin k → ℤ) (r : Fin k → ℕ), (∀ i, r i ≤ 8) →
        (∫ x, ‖bandLineDerivatives (bandDerivativeList r) (localizedBandSchwartz m j) x‖) ≤ C * B := by
  classical
  let Q := bandRectangleBox k
  have hQ := isCompact_bandRectangleBox k
  have hQvol : volume Q ≠ ⊤ := hQ.measure_lt_top.ne
  choose M hM₀ hM using fun r : Fin k → Fin 9 =>
    localizedBandSchwartz_derivative_bound k (bandDerivativeList fun i => (r i : ℕ))
      (fun i => by rw [count_bandDerivativeList]; exact Nat.le_of_lt_succ (r i).isLt)
  let S := ∑ r : Fin k → Fin 9, M r
  have hS : 0 ≤ S := sum_nonneg fun _ _ => hM₀ _
  refine ⟨volume.real Q * S, mul_nonneg measureReal_nonneg hS, ?_⟩
  intro m B hB hm j r hr
  let ρ (i : Fin k) : Fin 9 := ⟨r i, Nat.lt_succ_of_le (hr i)⟩
  let g := bandLineDerivatives (bandDerivativeList r) (localizedBandSchwartz m j)
  have hbound (x : BandEuclidean k) : ‖g x‖ ≤ S * B :=
    (hM ρ m hB hm j x).trans
      (mul_le_mul_of_nonneg_right (single_le_sum (f := M) (fun _ _ => hM₀ _) (mem_univ ρ)) hB)
  have hs : (∫ x in Q, ‖g x‖) = ∫ x, ‖g x‖ := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [norm_eq_zero]
    exact image_eq_zero_of_notMem_tsupport fun h => hx
      (tsupport_localizedBandSchwartz_subset m j (tsupport_bandLineDerivatives_subset _ _ h))
  change (∫ x, ‖g x‖) ≤ _
  rw [← hs]
  calc
    _ ≤ ∫ _ in Q, S * B :=
      setIntegral_mono_on g.integrable.norm.integrableOn (integrableOn_const hQvol) hQ.isClosed.measurableSet
        (fun x _ => hbound x)
    _ = _ := by rw [setIntegral_const, smul_eq_mul, mul_assoc]

theorem localizedBandSchwartz_fourierCoeff_bound (k : ℕ) {P : ℝ} (hP : 0 < P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : 𝓢(BandEuclidean k, ℂ)) {B : ℝ}, 0 ≤ B →
      bandMixedDerivativeBound m B → ∀ (j n : Fin k → ℤ),
        ‖(𝓕 (localizedBandSchwartz m j)) (WithLp.toLp 2 (fun i => (n i : ℝ) / P))‖ ≤
          (C * B) * ∏ i, bandDecayWeight 8 (n i) := by
  obtain ⟨A, hA₀, hA⟩ := localizedBandSchwartz_derivative_integral_bound k
  let C := max 1 (P / Real.pi) ^ (8 * k) * A
  have hC : 0 ≤ C := mul_nonneg (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _) hA₀
  refine ⟨C, hC, ?_⟩
  intro m B hB hm j n
  have h := norm_bandFourierCoeff_le (localizedBandSchwartz m j) (hA m hB hm j) hP n
  simpa only [C, mul_assoc] using h

end ShowcaseProofs.D
