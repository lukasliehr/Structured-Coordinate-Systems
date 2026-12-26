module

public import Lean_Code.ShowcaseProofs.D.DyadicGoodPart
public import Lean_Code.ShowcaseProofs.D.BandCancellation
public import Lean_Code.ShowcaseProofs.D.BandKernelTail

@[expose] public section

/-! The integrated contribution of one bad interval off its triple enlargement. -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal

namespace ShowcaseProofs.D

/-- The convolution integral restricted to one mean-zero bad piece. -/
def bandBadOutput (K f : ℝ → ℂ) (j k : ℤ) (x : ℝ) : ℂ :=
  ∫ y in dyadicInterval j k, K (x - y) * (f y - dyadicMean f j k)

theorem lintegral_norm_bandBadOutput_le (K : ℝ → ℂ) (hK : Differentiable ℝ K)
    {C : ℝ} (hC : 0 ≤ C) (hD : ∀ z ≠ 0, ‖deriv K z‖ ≤ C / |z| ^ 2)
    {f : ℝ → ℂ} (hf : Integrable f) (j k : ℤ) :
    (∫⁻ x in (dyadicTriple j k)ᶜ, ‖bandBadOutput K f j k x‖ₑ) ≤
      ENNReal.ofReal ((8 / 3) * C * ∫ y, ‖dyadicBadPiece f j k y‖) := by
  let L := (2 : ℝ) ^ j
  let a := (k : ℝ) * L
  let b := ((k : ℝ) + 1) * L
  let c := (a + b) / 2
  let r := 3 * L / 2
  let g (x : ℝ) := f x - dyadicMean f j k
  let B := ∫ y, ‖dyadicBadPiece f j k y‖
  have hL : 0 < L := by positivity
  have hB : 0 ≤ B := integral_nonneg fun _ => norm_nonneg _
  have hab : a < b := by dsimp [a, b]; linarith
  have hlen : b - a = L := by dsimp [a, b]; ring
  have hr : 0 < r := by dsimp [r]; positivity
  have hI : Ioc a b =ᵐ[volume] Icc a b := Ioc_ae_eq_Icc
  have hgi : IntegrableOn g (Icc a b) :=
    hf.integrableOn.sub (integrableOn_const measure_Icc_lt_top.ne)
  have hg₀ : (∫ y in Icc a b, g y) = 0 := by
    rw [← setIntegral_congr_set hI]
    have he := integral_dyadicBadPiece_zero hf j k
    rw [dyadicBadPiece, integral_indicator (measurableSet_dyadicInterval j k)] at he
    exact he
  have hgn : (∫ y in Icc a b, ‖g y‖) = B := by
    rw [← setIntegral_congr_set hI]
    have he : (fun y => ‖dyadicBadPiece f j k y‖) = (Ioc a b).indicator (fun y => ‖g y‖) := by
      funext y
      by_cases hy : y ∈ Ioc a b
      · change ‖(Ioc a b).indicator g y‖ = _
        simp only [indicator_of_mem hy]
      · change ‖(Ioc a b).indicator g y‖ = _
        simp only [indicator_of_notMem hy, norm_zero]
    dsimp only [B]
    rw [he, integral_indicator measurableSet_Ioc]
  have hsub : (dyadicTriple j k)ᶜ ⊆ {x | r ≤ |x - c|} := by
    intro x hx
    change r ≤ |x - c|
    by_contra! hh
    have ht := abs_lt.mp hh
    apply hx
    show x ∈ Ioc (((k : ℝ) - 1) * L) (((k : ℝ) + 2) * L)
    refine ⟨?_, ?_⟩ <;> dsimp [r, c, a, b] at ht <;> linarith [ht.1, ht.2]
  let H (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (2 * C * L * B) * ENNReal.ofReal (1 / |x - c| ^ (2 : ℕ))
  have hpoint : ∀ᵐ x ∂volume.restrict ((dyadicTriple j k)ᶜ), ‖bandBadOutput K f j k x‖ₑ ≤ H x := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := ((k : ℝ) - 1) * L)
      (b := ((k : ℝ) + 2) * L)).compl] with x hx
    have hx' : 3 * (b - a) / 2 ≤ |x - (a + b) / 2| := by
      rw [hlen]
      exact hsub hx
    have hb := norm_integral_band_badPiece_le K hK hC hD hab g hgi hg₀ hx'
    change ‖(∫ y in Icc a b, K (x - y) * g y)‖ ≤ (2 * C * (b - a) / |x - c| ^ 2) *
      ∫ y in Icc a b, ‖g y‖ at hb
    rw [← setIntegral_congr_set hI, hgn, hlen] at hb
    change ‖bandBadOutput K f j k x‖ ≤ _ at hb
    rw [← ofReal_norm]
    have hh : H x = ENNReal.ofReal (2 * C * L / |x - c| ^ 2 * B) := by
      dsimp [H]
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    rw [hh]
    exact ENNReal.ofReal_le_ofReal hb
  refine (lintegral_mono_ae hpoint).trans ?_
  have hm : Measurable (fun x : ℝ => ENNReal.ofReal (1 / |x - c| ^ (2 : ℕ))) := by fun_prop
  calc
    _ ≤ ∫⁻ x in {x | r ≤ |x - c|}, H x := lintegral_mono_set hsub
    _ = _ := by
      dsimp only [H]
      rw [lintegral_const_mul _ hm, lintegral_invSq_outside c hr,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      dsimp [r]
      field_simp
      ring

end ShowcaseProofs.D
