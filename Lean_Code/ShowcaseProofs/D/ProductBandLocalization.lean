module

public import Lean_Code.ShowcaseProofs.D.DyadicFrequencyPartition
public import Lean_Code.ShowcaseProofs.D.ProductBandIntegrationByParts
public import Mathlib.Analysis.Calculus.ContDiff.WithLp

@[expose] public section

/-! Compact smooth cutoffs for the localized product symbols in ft:prod. -/

noncomputable section
open Set Finset
open scoped SchwartzMap

namespace ShowcaseProofs.D

def annularBandCutoff (r R u : ℝ) : ℝ :=
  dyadicLowPass (u / R) * (1 - dyadicLowPass (2 * u / r))

theorem contDiff_annularBandCutoff (r R : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (annularBandCutoff r R) := by
  exact (dyadicLowPass_contDiff.comp (by fun_prop)).mul
    (contDiff_const.sub (dyadicLowPass_contDiff.comp (by fun_prop)))

theorem annularBandCutoff_bounds (r R u : ℝ) : 0 ≤ annularBandCutoff r R u ∧ annularBandCutoff r R u ≤ 1 := by
  unfold annularBandCutoff
  have h₁ := dyadicLowPass_bounds (u / R)
  have h₂ := dyadicLowPass_bounds (2 * u / r)
  exact ⟨mul_nonneg h₁.1 (sub_nonneg.mpr h₂.2),
    (mul_le_of_le_one_left (sub_nonneg.mpr h₂.2) h₁.2).trans (by linarith [h₂.1])⟩

theorem annularBandCutoff_eq_one {r R u : ℝ} (hr : 0 < r) (hR : 0 < R)
    (hlo : r ≤ |u|) (hhi : |u| ≤ R) : annularBandCutoff r R u = 1 := by
  have h₁ : |u / R| ≤ 1 := by rwa [abs_div, abs_of_pos hR, div_le_one hR]
  have h₂ : 2 ≤ |2 * u / r| := by
    rw [abs_div, abs_of_pos hr, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      le_div_iff₀ hr]
    linarith
  simp [annularBandCutoff, dyadicLowPass_eq_one h₁, dyadicLowPass_eq_zero h₂]

theorem annularBandCutoff_eq_zero {r R u : ℝ} (hr : 0 < r) (hR : 0 < R)
    (h : |u| ≤ r / 2 ∨ 2 * R ≤ |u|) : annularBandCutoff r R u = 0 := by
  rcases h with hlo | hhi
  · have hh : |2 * u / r| ≤ 1 := by
      rw [abs_div, abs_of_pos hr, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        div_le_one hr]
      linarith
    simp [annularBandCutoff, dyadicLowPass_eq_one hh]
  · have hh : 2 ≤ |u / R| := by rwa [abs_div, abs_of_pos hR, le_div_iff₀ hR]
    simp [annularBandCutoff, dyadicLowPass_eq_zero hh]

theorem hasCompactSupport_annularBandCutoff {r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    HasCompactSupport (annularBandCutoff r R) := by
  refine (isCompact_Icc (a := -(2 * R)) (b := 2 * R)).of_isClosed_subset isClosed_closure
    (closure_minimal ?_ isClosed_Icc)
  intro u hu
  exact abs_le.mp (le_of_not_gt fun h => hu (annularBandCutoff_eq_zero hr hR (Or.inr h.le)))

def bandRectangleRescale {k : ℕ} (j : Fin k → ℤ) (u : BandEuclidean k) : BandEuclidean k :=
  WithLp.toLp 2 (fun i => (2 : ℝ) ^ (j i) * u i)

def localizedBandSymbol {k : ℕ} (m : BandEuclidean k → ℂ) (j : Fin k → ℤ)
    (u : BandEuclidean k) : ℂ :=
  m (bandRectangleRescale j u) * ∏ i, (dyadicAnnular (u i) : ℂ)

theorem contDiff_bandRectangleRescale {k : ℕ} (j : Fin k → ℤ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (bandRectangleRescale j) := by
  apply PiLp.contDiff_toLp.comp
  rw [contDiff_pi]
  intro i
  exact contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

theorem contDiff_localizedBandSymbol {k : ℕ} {m : BandEuclidean k → ℂ}
    (hm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) m) (j : Fin k → ℤ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (localizedBandSymbol m j) :=
  (hm.comp (contDiff_bandRectangleRescale j)).mul
    (contDiff_prod fun i _ => Complex.ofRealCLM.contDiff.comp
      (dyadicAnnular_contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff))

theorem localizedBandSymbol_eq_zero {k : ℕ} (m : BandEuclidean k → ℂ) (j : Fin k → ℤ)
    {u : BandEuclidean k} (i : Fin k) (hi : |u i| ≤ 1 / 2 ∨ 2 ≤ |u i|) :
    localizedBandSymbol m j u = 0 := by
  unfold localizedBandSymbol
  rw [prod_eq_zero (mem_univ i) (by simp [dyadicAnnular_eq_zero hi]), mul_zero]

theorem hasCompactSupport_localizedBandSymbol {k : ℕ} (m : BandEuclidean k → ℂ) (j : Fin k → ℤ) :
    HasCompactSupport (localizedBandSymbol m j) := by
  let U : Set (Fin k → ℝ) := Set.pi univ (fun _ => Set.Icc (-2) 2)
  have hU : IsCompact U := isCompact_univ_pi fun _ => isCompact_Icc
  let B : Set (BandEuclidean k) := WithLp.toLp 2 '' U
  have hB : IsCompact B := hU.image (PiLp.continuous_toLp 2 _)
  refine hB.of_isClosed_subset isClosed_closure (closure_minimal ?_ hB.isClosed)
  intro x hx
  refine ⟨x.ofLp, ?_, WithLp.toLp_ofLp 2 x⟩
  intro i _
  exact abs_le.mp (le_of_not_gt fun h => hx (localizedBandSymbol_eq_zero m j i (Or.inr h.le)))

end ShowcaseProofs.D
