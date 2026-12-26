module

public import Lean_Code.ShowcaseProofs.D.ProductMultiplierMajorant
public import Lean_Code.ShowcaseProofs.D.ProductBandLimit

@[expose] public section

/-! Sum the localized pairings and pass to the full Euclidean multiplier. -/

noncomputable section
open MeasureTheory Finset Filter
open scoped ENNReal FourierTransform SchwartzMap ComplexConjugate Topology

namespace ShowcaseProofs.D

private theorem hasSum_finiteSum {I J : Type*} (s : Finset J)
    (a : J → I → ℂ) (L : J → ℂ) (h : ∀ j ∈ s, HasSum (a j) (L j)) :
    HasSum (fun i => ∑ j ∈ s, a j i) (∑ j ∈ s, L j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using (hasSum_zero : HasSum (fun _ : I => (0 : ℂ)) 0)
  | @insert j s hj ih =>
    simp only [sum_insert hj]
    exact (h j (mem_insert_self ..)).add (ih fun a ha => h a (mem_insert_of_mem ha))

private theorem productBandWindow_sum {k : ℕ} (N : ℕ) (x : BandEuclidean k) :
    (productBandWindow N x : ℂ) = ∑ j : Fin k → symmetricBandIndices N,
      ∏ i, (dyadicAnnular ((2 : ℝ) ^ (-(j i : ℤ)) * x i) : ℂ) := by
  unfold productBandWindow
  push_cast
  simp_rw [(symmetricBandIndices N).sum_subtype (fun _ => Iff.rfl)]
  rw [Fintype.prod_sum]

private theorem integrable_schwartzFourierPair {k : ℕ} (f g : 𝓢(BandEuclidean k, ℂ)) :
    Integrable (fun x => (𝓕 f) x * conj ((𝓕 g) x)) :=
  ((𝓕 f : 𝓢(BandEuclidean k, ℂ)).memLp 2 volume).integrable_mul
    ((𝓕 g : 𝓢(BandEuclidean k, ℂ)).memLp 2 volume).star

private def bandWindowTerm {k : ℕ} (j : Fin k → ℤ) (x : BandEuclidean k) : ℂ :=
  ∏ i, (dyadicAnnular ((2 : ℝ) ^ (-j i) * x i) : ℂ)

private theorem bandWindowTerm_integrable {k : ℕ} (m : 𝓢(BandEuclidean k, ℂ))
    (j : Fin k → ℤ) {v : BandEuclidean k → ℂ} (hv : Integrable v) :
    Integrable (fun x => (m x * bandWindowTerm j x) * v x) := by
  have hbm : Measurable (bandWindowTerm j) := Finset.measurable_prod _ fun i _ =>
    Complex.continuous_ofReal.measurable.comp (dyadicAnnular_contDiff.continuous.measurable.comp
      (measurable_const.mul (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable))
  refine hv.bdd_mul (c := ‖m.toBoundedContinuousFunction‖) (m.continuous.measurable.mul hbm).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  have hb : ‖bandWindowTerm j x‖ ≤ 1 := by
    dsimp only [bandWindowTerm]
    rw [norm_prod]
    refine (prod_le_prod₀ (g := fun _ => (1 : ℝ)) (fun _ _ => norm_nonneg _) ?_).trans_eq
      (prod_const_one (s := (univ : Finset (Fin k))))
    intro i _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (dyadicAnnular_nonneg _)]
    exact (sub_le_self _ (dyadicLowPass_bounds _).1).trans (dyadicLowPass_bounds _).2
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hb).trans
    (BoundedContinuousFunction.norm_coe_le_norm m.toBoundedContinuousFunction x)

private theorem integral_productBandWindow_eq_sum {k : ℕ} (N : ℕ) (m : 𝓢(BandEuclidean k, ℂ))
    {v : BandEuclidean k → ℂ} (hv : Integrable v) :
    (∫ x, (productBandWindow N x : ℂ) * (m x * v x)) =
      ∑ j : Fin k → symmetricBandIndices N, ∫ x, (m x * bandWindowTerm (fun i => (j i : ℤ)) x) * v x := by
  rw [← integral_finsetSum univ (fun j _ => bandWindowTerm_integrable m (fun i => (j i : ℤ)) hv)]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    dsimp only
    rw [productBandWindow_sum, sum_mul]
    apply sum_congr rfl
    intro j _
    unfold bandWindowTerm
    ring

private theorem hasSum_productBandPairingAt {k : ℕ} {P : ℝ} (hP : 8 < P)
    (m : 𝓢(BandEuclidean k, ℂ)) {B : ℝ} (hB : 0 ≤ B) (hm : bandMixedDerivativeBound m B)
    (f g : 𝓢(BandEuclidean k, ℂ)) (N : ℕ) :
    HasSum (productBandPairingAt P m (fun _ => symmetricBandIndices N) f g)
      (∫ x, (productBandWindow N x : ℂ) * (m x * ((𝓕 f) x * conj ((𝓕 g) x)))) := by
  let v : BandEuclidean k → ℂ := fun x => (𝓕 f) x * conj ((𝓕 g) x)
  have hv : Integrable v := integrable_schwartzFourierPair f g
  rw [integral_productBandWindow_eq_sum N m hv]
  unfold productBandPairingAt
  apply hasSum_finiteSum
  intro j _
  exact hasSum_integral_localizedBandExpansion hP m hB hm (fun i => (j i : ℤ)) hv

theorem productMultiplier_fourier_pairing_bound (k : ℕ) {p q : ℝ} (hpq : p.HolderConjugate q) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (m : 𝓢(BandEuclidean k, ℂ)) {B : ℝ}, 0 ≤ B →
      bandMixedDerivativeBound m B → ∀ f g : 𝓢(BandEuclidean k, ℂ),
        ‖∫ x, m x * ((𝓕 f) x * conj ((𝓕 g) x))‖ ≤
          M * B * lpNorm f (ENNReal.ofReal p) volume * lpNorm g (ENNReal.ofReal q) volume := by
  let P : ℝ := 20
  have hP : 8 < P := by norm_num [P]
  obtain ⟨M, hM, hmajor⟩ := exists_productBandPairingAt_bound k hP hpq
  let S := ∑' n : Fin k → ℤ, ∏ i, bandDecayWeight 5 (n i)
  have hS : 0 ≤ S := tsum_nonneg fun _ => prod_nonneg fun _ _ => bandDecayWeight_nonneg _ _
  refine ⟨M * S, mul_nonneg hM hS, ?_⟩
  intro m B hB hm f g
  let D := M * B * lpNorm f (ENNReal.ofReal p) volume * lpNorm g (ENNReal.ofReal q) volume
  have hD : 0 ≤ D :=
    mul_nonneg (mul_nonneg (mul_nonneg hM hB) lpNorm_nonneg) lpNorm_nonneg
  let v (x : BandEuclidean k) := m x * ((𝓕 f) x * conj ((𝓕 g) x))
  have hv : Integrable v := (integrable_schwartzFourierPair f g).bdd_mul
    m.continuous.aestronglyMeasurable
    (Eventually.of_forall (BoundedContinuousFunction.norm_coe_le_norm m.toBoundedContinuousFunction))
  have ht := tendsto_integral_productBandWindow hv
  have hb (N : ℕ) : ‖∫ x, (productBandWindow N x : ℂ) * v x‖ ≤ D * S := by
    let R := productBandPairingAt P m (fun _ => symmetricBandIndices N) f g
    have hR := hasSum_productBandPairingAt hP m hB hm f g N
    have hmaj := (summable_productBandDecayWeight k (by decide : 1 < 5)).mul_left D
    have hpoint (n : Fin k → ℤ) : ‖R n‖ ≤ D * ∏ i, bandDecayWeight 5 (n i) :=
      hmajor m hB hm _ f g n
    have habs := hmaj.of_nonneg_of_le (fun _ => norm_nonneg _) hpoint
    rw [← hR.tsum_eq]
    exact (norm_tsum_le_tsum_norm habs).trans ((Summable.tsum_le_tsum hpoint habs hmaj).trans_eq
      (tsum_mul_left))
  have hlim : ‖∫ x, v x‖ ≤ D * S :=
    le_of_tendsto ((continuous_norm.tendsto _).comp ht) (Eventually.of_forall hb)
  refine hlim.trans_eq ?_
  dsimp only [D]
  ring

end ShowcaseProofs.D
