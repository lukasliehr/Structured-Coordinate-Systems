module

public import Lean_Code.ShowcaseProofs.D.TranslateBandlimitedApprox

@[expose] public section

/-! Remove disjoint small neighborhoods of the finitely many zeros in the Fourier support. -/

noncomputable section
open MeasureTheory Filter Finset Set
open scoped ENNReal FourierTransform SchwartzMap Topology

namespace ShowcaseProofs.D

def translateFrequencyHole (f : 𝓢(ℝ, ℂ)) (a d : ℝ) (hd : 0 < d) : 𝓢(ℝ, ℂ) :=
  𝓕⁻ (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) (𝓕 f) (translatedFrequencyCutoff a d hd))

theorem fourier_translateFrequencyHole (f : 𝓢(ℝ, ℂ)) (a d : ℝ) (hd : 0 < d) (x : ℝ) :
    (𝓕 (translateFrequencyHole f a d hd)) x =
      (𝓕 f) x * translatedFrequencyCutoff a d hd x := by
  rw [translateFrequencyHole, FourierTransform.fourier_fourierInv_eq,
    SchwartzMap.pairing_apply_apply, ContinuousLinearMap.mul_apply']

theorem norm_translateFrequencyHole_toLp_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 0 < p.toReal) (hp' : p ≠ ⊤) (f : 𝓢(ℝ, ℂ)) (a d : ℝ) (hd : 0 < d) :
    ‖(translateFrequencyHole f a d hd).toLp p volume‖ ≤
      (∫ x, ‖f x‖) * d ^ (1 - p.toReal⁻¹) * ‖(𝓕⁻ translateFrequencyCutoff).toLp p volume‖ := by
  let ψ := translatedFrequencyCutoff a d hd
  let F := 𝓕⁻ ψ
  let m := 𝓕 f
  let P := SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) m ψ
  have hF : (𝓕 F : 𝓢(ℝ, ℂ)) = ψ := FourierTransform.fourier_fourierInv_eq ψ
  have hm : (𝓕⁻ m : 𝓢(ℝ, ℂ)) = f := FourierTransform.fourierInv_fourier_eq f
  have hP (x : ℝ) : P x = m x * (𝓕 F) x := by
    rw [hF]
    exact SchwartzMap.pairing_apply_apply _ _ _ x
  have he := productMultiplierSchwartz_toLp_eq_integral hp' m F P hP
  rw [hm] at he
  change ‖(𝓕⁻ P : 𝓢(ℝ, ℂ)).toLp p volume‖ ≤ _
  rw [he]
  refine (norm_integral_smul_translate (F.toLp p volume) f).trans_eq ?_
  rw [norm_fourierInv_translatedFrequencyCutoff_toLp hp hp', mul_assoc]

def translateFrequencyRemove (f : 𝓢(ℝ, ℂ)) (S : Finset ℝ) (d : ℝ) (hd : 0 < d) : 𝓢(ℝ, ℂ) :=
  f - ∑ a ∈ S, translateFrequencyHole f a d hd

theorem fourier_translateFrequencyRemove (f : 𝓢(ℝ, ℂ)) (S : Finset ℝ) (d : ℝ) (hd : 0 < d) (x : ℝ) :
    (𝓕 (translateFrequencyRemove f S d hd)) x =
      (𝓕 f) x * (1 - ∑ a ∈ S, translatedFrequencyCutoff a d hd x) := by
  have hs : (𝓕 (translateFrequencyRemove f S d hd) : 𝓢(ℝ, ℂ)) =
      𝓕 f - 𝓕 (∑ a ∈ S, translateFrequencyHole f a d hd) :=
    map_sub (FourierTransform.fourierCLM ℂ 𝓢(ℝ, ℂ)) _ _
  simp only [hs, FourierTransform.fourier_sum, sub_apply, _root_.sum_apply,
    fourier_translateFrequencyHole, mul_sub, mul_one, mul_sum]

theorem tsupport_translateFrequencyRemove_subset (f : 𝓢(ℝ, ℂ)) (S : Finset ℝ) (d : ℝ) (hd : 0 < d) :
    tsupport ((𝓕 (translateFrequencyRemove f S d hd) : 𝓢(ℝ, ℂ)) : ℝ → ℂ) ⊆
      tsupport ((𝓕 f : 𝓢(ℝ, ℂ)) : ℝ → ℂ) := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  apply subset_closure
  intro h
  exact hx (by simp [fourier_translateFrequencyRemove, h])

theorem notMem_tsupport_translateFrequencyRemove {f : 𝓢(ℝ, ℂ)} {S : Finset ℝ} {d : ℝ} (hd : 0 < d)
    {a : ℝ} (ha : a ∈ S) (hsep : ∀ b ∈ S, b ≠ a → d + d ≤ |b-a|) :
    a ∉ tsupport ((𝓕 (translateFrequencyRemove f S d hd) : 𝓢(ℝ, ℂ)) : ℝ → ℂ) := by
  apply notMem_tsupport_iff_eventuallyEq.mpr
  filter_upwards [Metric.ball_mem_nhds a (show 0 < d / 2 by positivity)] with x hx
  change (𝓕 (translateFrequencyRemove f S d hd)) x = 0
  rw [fourier_translateFrequencyRemove]
  have hxa : |x-a| < d / 2 := by simpa only [Metric.mem_ball, Real.dist_eq] using hx
  have hs : (∑ b ∈ S, translatedFrequencyCutoff b d hd x) = 1 := by
    rw [sum_eq_single_of_mem a ha]
    · rw [translatedFrequencyCutoff_apply]
      apply translateFrequencyCutoff_eq_one
      rw [abs_mul, abs_inv, abs_of_pos hd, inv_mul_eq_div, div_le_iff₀ hd]
      linarith
    · intro b hb hba
      rw [translatedFrequencyCutoff_apply]
      apply translateFrequencyCutoff_eq_zero
      rw [abs_mul, abs_inv, abs_of_pos hd, inv_mul_eq_div, le_div_iff₀ hd, one_mul]
      have htri := abs_sub_le b x a
      rw [abs_sub_comm b x] at htri
      linarith [hsep b hb hba]
  rw [hs, sub_self, mul_zero]

theorem norm_translateFrequencyRemove_sub_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 0 < p.toReal) (hp' : p ≠ ⊤) (f : 𝓢(ℝ, ℂ)) (S : Finset ℝ) (d : ℝ) (hd : 0 < d) :
    ‖f.toLp p volume - (translateFrequencyRemove f S d hd).toLp p volume‖ ≤
      (S.card : ℝ) * ((∫ x, ‖f x‖) * d ^ (1 - p.toReal⁻¹) *
        ‖(𝓕⁻ translateFrequencyCutoff).toLp p volume‖) := by
  let T := SchwartzMap.toLpCLM ℂ ℂ p (volume : Measure ℝ)
  change ‖T f - T (f - ∑ a ∈ S, translateFrequencyHole f a d hd)‖ ≤ _
  rw [map_sub, map_sum, sub_sub_cancel]
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun a _ => norm_translateFrequencyHole_toLp_le hp hp' f a d hd

end ShowcaseProofs.D
