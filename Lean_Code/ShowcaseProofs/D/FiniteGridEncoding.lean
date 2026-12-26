module

public import Lean_Code.ShowcaseProofs.D.FiniteGridBump
public import Lean_Code.SchauderTranslates.Lp.DisjointNorm
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

@[expose] public section

/-! Encode finitely supported lattice sequences by disjoint translates. -/

noncomputable section
open MeasureTheory Finset
open scoped ENNReal FourierTransform SchwartzMap RealInnerProductSpace

namespace ShowcaseProofs.D

def integerGridPoint {k : ℕ} (j : Fin k → ℤ) : BandEuclidean k :=
  WithLp.toLp 2 (fun i => (j i : ℝ))

def finiteGridBumpSchwartz (k : ℕ) [NeZero k] : 𝓢(BandEuclidean k, ℂ) :=
  (finiteGridBumpComplex_support k).toSchwartzMap (finiteGridBumpComplex_smooth k)

def finiteGridShiftBump {k : ℕ} [NeZero k] (j : Fin k → ℤ) : 𝓢(BandEuclidean k, ℂ) :=
  SchwartzMap.compCLMOfAntilipschitz ℂ
    (g := fun x => x + -integerGridPoint j) (by fun_prop)
    (isometry_add_right (-integerGridPoint j)).antilipschitzWith (finiteGridBumpSchwartz k)

@[simp] theorem finiteGridShiftBump_apply {k : ℕ} [NeZero k] (j : Fin k → ℤ) (x : BandEuclidean k) :
    finiteGridShiftBump j x = finiteGridBumpComplex k (x - integerGridPoint j) := rfl

theorem finiteGridShiftBump_point_disjoint {k : ℕ} [NeZero k]
    {j l : Fin k → ℤ} (hjl : j ≠ l) (x : BandEuclidean k) :
    finiteGridShiftBump j x = 0 ∨ finiteGridShiftBump l x = 0 := by
  by_contra hn
  push Not at hn
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hjl
  have hxj := finiteGridBump_coordinate_bound (x := x - integerGridPoint j)
    (fun h => hn.1 (by simp [finiteGridBumpComplex, h])) i
  have hxl := finiteGridBump_coordinate_bound (x := x - integerGridPoint l)
    (fun h => hn.2 (by simp [finiteGridBumpComplex, h])) i
  change |x i - (j i : ℝ)| ≤ _ at hxj
  change |x i - (l i : ℝ)| ≤ _ at hxl
  have hpos : 0 < |j i - l i| := abs_pos.mpr (sub_ne_zero.mpr hi)
  have h1 : 1 ≤ |(j i : ℝ) - (l i : ℝ)| := by
    exact_mod_cast (show (1 : ℤ) ≤ |j i - l i| by omega)
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  have hsmall : (1 : ℝ) / (10 * k) ≤ 1 / 10 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h' := abs_sub_le (j i : ℝ) (x i) (l i : ℝ)
  rw [abs_sub_comm (j i : ℝ) (x i)] at h'
  linarith [hxj.trans hsmall, hxl.trans hsmall]

def finiteGridEncode {k : ℕ} [NeZero k] (J : Finset (Fin k → ℤ)) (a : (Fin k → ℤ) → ℂ) :
    𝓢(BandEuclidean k, ℂ) := ∑ j ∈ J, a j • finiteGridShiftBump j

theorem norm_finiteGridShiftBump_toLp {k : ℕ} [NeZero k] (j : Fin k → ℤ) (p : ℝ≥0∞) :
    ‖(finiteGridShiftBump j).toLp p‖ = ‖(finiteGridBumpSchwartz k).toLp p‖ := by
  have he : (finiteGridShiftBump j : BandEuclidean k → ℂ) =
      (finiteGridBumpSchwartz k : BandEuclidean k → ℂ) ∘ (fun x => x - integerGridPoint j) := rfl
  rw [SchwartzMap.toLp, Lp.norm_toLp, he, eLpNorm_comp_measurePreserving
    (finiteGridBumpSchwartz k).continuous.aestronglyMeasurable (measurePreserving_sub_right volume _),
    SchwartzMap.toLp, Lp.norm_toLp]

theorem norm_finiteGridEncode_rpow {k : ℕ} [NeZero k] (J : Finset (Fin k → ℤ))
    (a : (Fin k → ℤ) → ℂ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp₀ : p ≠ 0) (hp : p ≠ ⊤) :
    ‖(finiteGridEncode J a).toLp p‖ ^ p.toReal =
      (∑ j ∈ J, ‖a j‖ ^ p.toReal) * ‖(finiteGridBumpSchwartz k).toLp p‖ ^ p.toReal := by
  let f (j : Fin k → ℤ) := (a j) • finiteGridShiftBump j
  let F (j : Fin k → ℤ) := (f j).toLp p
  have hdis : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → ∀ᵐ x ∂volume, F i x = 0 ∨ F j x = 0 := by
    intro i _ j _ hij
    filter_upwards [(f i).coeFn_toLp p volume, (f j).coeFn_toLp p volume] with x hi hj
    rcases finiteGridShiftBump_point_disjoint hij x with he | he
    · exact Or.inl (by rw [hi]; simp [f, he])
    · exact Or.inr (by rw [hj]; simp [f, he])
  have hsum : (finiteGridEncode J a).toLp p = ∑ j ∈ J, F j := by
    change (SchwartzMap.toLpCLM ℂ ℂ p volume) (∑ j ∈ J, f j) =
      ∑ j ∈ J, (SchwartzMap.toLpCLM ℂ ℂ p volume) (f j)
    exact map_sum _ _ _
  rw [hsum, SchauderTranslates.LpConstruction.norm_finset_sum_rpow J F hp₀ hp hdis,
    Finset.sum_mul]
  apply sum_congr rfl
  intro j _
  have hF : F j = (a j) • (finiteGridShiftBump j).toLp p volume := by
    change (SchwartzMap.toLpCLM ℂ ℂ p volume) (a j • finiteGridShiftBump j) =
      a j • (SchwartzMap.toLpCLM ℂ ℂ p volume) (finiteGridShiftBump j)
    exact map_smul _ _ _
  rw [hF, norm_smul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _), norm_finiteGridShiftBump_toLp]

def integerGridPhase {k : ℕ} (j : Fin k → ℤ) (ξ : BandEuclidean k) : ℂ :=
  Complex.exp ((↑(-2 * Real.pi * ⟪integerGridPoint j, ξ⟫) : ℂ) * Complex.I)

theorem fourier_finiteGridShiftBump {k : ℕ} [NeZero k] (j : Fin k → ℤ) (ξ : BandEuclidean k) :
    (𝓕 (finiteGridShiftBump j)) ξ = integerGridPhase j ξ * (𝓕 (finiteGridBumpSchwartz k)) ξ := by
  have h := VectorFourier.fourierIntegral_comp_add_right Real.fourierChar volume
    (innerₗ (BandEuclidean k)) (finiteGridBumpComplex k) (-integerGridPoint j)
  have hv := congrFun h ξ
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]
  change VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ (BandEuclidean k))
      (finiteGridBumpComplex k ∘ fun x => x + -integerGridPoint j) ξ =
    integerGridPhase j ξ *
      VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ (BandEuclidean k))
        (finiteGridBumpComplex k) ξ
  simpa only [integerGridPhase, innerₗ_apply_apply, inner_neg_left, Circle.smul_def, smul_eq_mul,
    Real.fourierChar_apply, mul_neg, neg_mul] using hv

theorem fourier_finiteGridEncode {k : ℕ} [NeZero k] (J : Finset (Fin k → ℤ))
    (a : (Fin k → ℤ) → ℂ) (ξ : BandEuclidean k) :
    (𝓕 (finiteGridEncode J a)) ξ =
      (∑ j ∈ J, a j * integerGridPhase j ξ) * (𝓕 (finiteGridBumpSchwartz k)) ξ := by
  simp only [finiteGridEncode, FourierTransform.fourier_sum, FourierTransform.fourier_smul,
    _root_.sum_apply, smul_apply, smul_eq_mul, fourier_finiteGridShiftBump, sum_mul, mul_assoc]

end ShowcaseProofs.D
