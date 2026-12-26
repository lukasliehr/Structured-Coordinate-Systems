module

public import Lean_Code.ShowcaseProofs.D.BandAdjoint
public import Lean_Code.ShowcaseProofs.D.BandDualNorm
public import Lean_Code.ShowcaseProofs.D.BandBoundedInput

@[expose] public section

/-! Duality gives the signed band bound for Schwartz functions above exponent two. -/

noncomputable section
open MeasureTheory
open scoped ENNReal FourierTransform SchwartzMap ComplexConjugate

namespace ShowcaseProofs.D

theorem bandMultiplier_eLpNorm_le_high {a b P t : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (ht : 2 < t) {φ : ℝ → ℂ}
    (hc : HasCompactSupport φ) (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hv : ∀ u, ¬ (a ≤ |u| ∧ |u| ≤ b) → φ u = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℤ) (J : Finset ℤ) (ε : ℤ → ℝ),
      (∀ j ∈ J, |ε j| ≤ 1) → ∀ {f : ℝ → ℂ},
      Integrable f → Measurable f → MemLp f (ENNReal.ofReal t) →
        eLpNorm (bandConvolve (bandMultiplierKernel P n J ε φ) f) (ENNReal.ofReal t) volume ≤
          ENNReal.ofReal (C * (1 + |(n : ℝ)|) ^ (3 : ℕ)) * eLpNorm f (ENNReal.ofReal t) volume := by
  let q := Real.conjExponent t
  have ht₁ : 1 < t := by linarith
  have htq : t.HolderConjugate q := Real.HolderConjugate.conjExponent ht₁
  have hq₂ : q < 2 := (div_lt_iff₀ (by linarith : 0 < t - 1)).mpr (by linarith)
  let φ' : ℝ → ℂ := fun u => conj (φ u)
  have hc' : HasCompactSupport φ' := hc.mono' (by
    intro x hx
    apply subset_closure
    exact fun hz => hx (by simp [φ', hz]))
  have hs' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ' := Complex.conjCLE.contDiff.comp hφ
  obtain ⟨C, hC, hstrong⟩ := bandMultiplier_eLpNorm_le (P := P) ha hab htq.symm.lt hq₂ hc' hs'
    (fun x hx => by simp [φ', hv x hx])
  refine ⟨C, hC, ?_⟩
  intro n J ε hε f hf hfm hfp
  let p := ENNReal.ofReal t
  let r := ENNReal.ofReal q
  let m := bandMultiplierSchwartzSymbol P n J ε hc hφ
  let K := bandMultiplierKernel P n J ε φ
  let K' := bandMultiplierKernel P (-n) J ε φ'
  let w := bandConvolve K f
  let a₀ := C * (1 + |(n : ℝ)|) ^ (3 : ℕ)
  have ha₀ : 0 ≤ a₀ := by dsimp [a₀]; positivity
  let KB := (𝓕⁻ m : 𝓢(ℝ, ℂ)).toBoundedContinuousFunction
  have hK : ((𝓕⁻ m : 𝓢(ℝ, ℂ)) : ℝ → ℂ) = K := bandMultiplierSchwartzSymbol_inverse P n J ε hc hφ
  have hKc : Continuous K := hK ▸ (𝓕⁻ m : 𝓢(ℝ, ℂ)).continuous
  have hK₀ (x : ℝ) : ‖K x‖ ≤ ‖KB‖ := by
    simpa only [KB, SchwartzMap.toBoundedContinuousFunction_apply, hK] using
      BoundedContinuousFunction.norm_coe_le_norm KB x
  have hK' : (fun x => conj (K (-x))) = K' := funext (bandMultiplierKernel_adjoint P n J ε φ)
  have hKi : Integrable K := hK ▸ (𝓕⁻ m : 𝓢(ℝ, ℂ)).integrable
  have hwi : Integrable w := integrable_bandConvolve hKi hf
  have hwm : Measurable w := (continuous_bandConvolve hKc hK₀ hf).measurable
  have hwB (x : ℝ) : ‖w x‖ ≤ ‖KB‖ * ∫ y, ‖f y‖ := norm_bandConvolve_le hKc hK₀ hf x
  have hwp : MemLp w p := memLp_of_integrable_of_bounded hwi hwm hwB ht₁
  change eLpNorm w p volume ≤ ENNReal.ofReal a₀ * eLpNorm f p volume
  have hnorm : lpNorm w p volume ≤ a₀ * lpNorm f p volume := by
    refine lpNorm_le_of_test_bound hwi hwm hwB ht htq hwp (mul_nonneg ha₀ lpNorm_nonneg) ?_
    intro v hv₁ hvm hvq
    let g := bandConvolve K' v
    have hgc : Continuous g := by
      rw [show g = bandConvolve (fun x => conj (K (-x))) v by rw [hK']]
      exact continuous_bandConvolve (Complex.continuous_conj.comp (hKc.comp continuous_neg))
        (fun x => by simpa only [Complex.norm_conj] using hK₀ (-x)) hv₁
    have hNg : eLpNorm g r volume ≤ ENNReal.ofReal a₀ * eLpNorm v r volume := by
      simpa only [Int.cast_neg, abs_neg] using hstrong (-n) J ε hε hv₁ hvm
    have hgq : MemLp g r := hNg.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvq.eLpNorm_lt_top)
    have hlp : lpNorm g r volume ≤ a₀ * lpNorm v r volume := by
      rw [← toReal_eLpNorm, ← toReal_eLpNorm, ← ENNReal.toReal_ofReal ha₀,
        ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvq.eLpNorm_ne_top) hNg
    rw [show w = bandConvolve K f from rfl, bandConvolve_adjoint K f v hKc hK₀ hf hv₁, hK']
    change ‖∫ y, conj (g y) * f y‖ ≤ (a₀ * lpNorm f p volume) * lpNorm v r volume
    calc
      _ ≤ ∫ y, ‖f y‖ * ‖g y‖ := by
        simpa only [norm_mul, Complex.norm_conj, mul_comm] using norm_integral_le_integral_norm
          (fun y => conj (g y) * f y)
      _ ≤ lpNorm f p volume * lpNorm g r volume := by
        rw [lpNorm_ofReal_eq_normMoment hfm.aestronglyMeasurable htq.pos,
          lpNorm_ofReal_eq_normMoment hgc.aestronglyMeasurable htq.symm.pos]
        simpa only [one_div] using integral_mul_norm_le_Lp_mul_Lq htq hfp hgq
      _ ≤ _ := (mul_le_mul_of_nonneg_left hlp lpNorm_nonneg).trans_eq (by ring)
  have he : ENNReal.ofReal (lpNorm w p volume) = eLpNorm w p volume := by
    rw [← toReal_eLpNorm, ENNReal.ofReal_toReal hwp.eLpNorm_ne_top]
  rw [← he]
  refine (ENNReal.ofReal_le_ofReal hnorm).trans_eq ?_
  rw [ENNReal.ofReal_mul ha₀, ← toReal_eLpNorm, ENNReal.ofReal_toReal hfp.eLpNorm_ne_top]

theorem bandMultiplier_schwartz_norm_le_high {a b P t : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (ht : 2 < t) {φ : ℝ → ℂ}
    (hc : HasCompactSupport φ) (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hv : ∀ u, ¬ (a ≤ |u| ∧ |u| ≤ b) → φ u = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℤ) (J : Finset ℤ) (ε : ℤ → ℝ),
      (∀ j ∈ J, |ε j| ≤ 1) → ∀ f : 𝓢(ℝ, ℂ),
      ‖(bandMultiplierOnSchwartz (bandMultiplierSchwartzSymbol P n J ε hc hφ) f).toLp
        (ENNReal.ofReal t)‖ ≤ C * (1 + |(n : ℝ)|) ^ (3 : ℕ) * ‖f.toLp (ENNReal.ofReal t)‖ := by
  obtain ⟨C, hC, h⟩ := bandMultiplier_eLpNorm_le_high (P := P) ha hab ht hc hφ hv
  refine ⟨C, hC, ?_⟩
  intro n J ε hε f
  have hnorm (F : 𝓢(ℝ, ℂ)) :
      ‖F.toLp (ENNReal.ofReal t)‖ = (eLpNorm F (ENNReal.ofReal t) volume).toReal := by
    rw [SchwartzMap.toLp, Lp.norm_toLp]
  have hg : (bandMultiplierOnSchwartz (bandMultiplierSchwartzSymbol P n J ε hc hφ) f : ℝ → ℂ) =
      bandConvolve (bandMultiplierKernel P n J ε φ) f := by
    funext x
    simp only [bandMultiplierOnSchwartz_apply, bandMultiplierSchwartzSymbol_inverse]
  have hA : 0 ≤ C * (1 + |(n : ℝ)|) ^ (3 : ℕ) := by positivity
  rw [hnorm, hnorm, hg, ← ENNReal.toReal_ofReal hA, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (f.memLp (ENNReal.ofReal t) volume).eLpNorm_ne_top)
    (h n J ε hε f.integrable f.continuous.measurable (f.memLp (ENNReal.ofReal t) volume))

end ShowcaseProofs.D
