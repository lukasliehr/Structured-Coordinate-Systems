module

public import Lean_Code.Update.EntireApprox

@[expose] public section

/-! Move the smoothed auxiliary term beyond the prescribed disk, with
symmetrization when the requested center is even. -/

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace SCSUpdate.Density.Entire
variable {even : Bool} {N n : ℕ} {a t p B ε : ℝ} {c z : Fin N → ℝ}

def auxF (even : Bool) (ξ : ℝ) (F : ℂ → ℂ) : ℂ → ℂ :=
  if even then fun z => ((Real.sqrt 2)⁻¹ : ℝ) * (F (z-ξ) + F (-z-ξ))
  else fun z => F (z-ξ)

theorem regular_aux {F : ℂ → ℂ} {v : Raw} (h : Regular F v) (even : Bool) (ξ : ℝ) :
    Regular (auxF even ξ F) (auxiliary even ξ v) := by
  cases even
  · exact h.shift ξ
  · exact ((h.shift ξ).add (h.shift ξ).flip).scale (by positivity)

theorem even_aux (ξ : ℝ) (v : Raw) : Function.Even (auxiliary true ξ v) := by
  intro x
  simp [auxiliary, add_comm]

theorem aux_sub (even : Bool) (ξ : ℝ) (v w : Raw) :
    auxiliary even ξ v - auxiliary even ξ w = auxiliary even ξ (v-w) := by
  funext x
  cases even <;> simp [auxiliary]
  ring

theorem sqrt_inv_le : (Real.sqrt 2)⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ (by norm_num)

theorem aux_bound (even : Bool) (ξ : ℝ) {v : Raw} (hv : ∀ x, ‖v x‖ ≤ ε) (x : ℝ) :
    ‖auxiliary even ξ v x‖ ≤ 2*ε := by
  cases even
  · exact (hv _).trans (by linarith [(norm_nonneg _).trans (hv x)])
  · simp only [auxiliary, ite_true, norm_mul, Real.norm_of_nonneg
      (by positivity : 0 ≤ (Real.sqrt 2)⁻¹)]
    refine (mul_le_of_le_one_left (norm_nonneg _) sqrt_inv_le).trans ?_
    exact (norm_add_le _ _).trans ((add_le_add (hv _) (hv _)).trans_eq (two_mul ε).symm)

theorem aux_disk (even : Bool) (ξ : ℝ) {F : ℂ → ℂ} {R : ℝ}
    (h : ∀ z : ℂ, ‖z‖ ≤ R → ‖F (z - ξ)‖ ≤ ε) (z : ℂ) (hz : ‖z‖ ≤ R) :
    ‖auxF even ξ F z‖ ≤ 2*ε := by
  cases even
  · exact (h z hz).trans (by linarith [(norm_nonneg _).trans (h z hz)])
  · simp only [auxF, ite_true, norm_mul, Complex.norm_real, Real.norm_of_nonneg
      (by positivity : 0 ≤ (Real.sqrt 2)⁻¹)]
    refine (mul_le_of_le_one_left (norm_nonneg _) sqrt_inv_le).trans ?_
    exact (norm_add_le _ _).trans ((add_le_add (h z hz) (h (-z) (by rwa [norm_neg]))).trans_eq
      (two_mul ε).symm)

theorem aux_lp (even : Bool) (ξ : ℝ) {v : Raw} (hv : AEStronglyMeasurable v volume)
    (hp : 1 ≤ p) (he : 0 ≤ ε) (hb : eLpNorm v (.ofReal p) volume ≤ .ofReal ε) :
    eLpNorm (auxiliary even ξ v) (.ofReal p) volume ≤ .ofReal (2*ε) := by
  let f := v ∘ (fun x : ℝ => x - ξ)
  let g := f ∘ (fun x : ℝ => -x)
  have hf : AEStronglyMeasurable f volume :=
    hv.comp_measurePreserving (measurePreserving_sub_right volume ξ)
  have hg : AEStronglyMeasurable g volume :=
    hf.comp_measurePreserving (Measure.measurePreserving_neg volume)
  have hf' : eLpNorm f (.ofReal p) volume ≤ .ofReal ε :=
    (eLpNorm_comp_measurePreserving hv (measurePreserving_sub_right volume ξ)).trans_le hb
  have hg' : eLpNorm g (.ofReal p) volume ≤ .ofReal ε :=
    (eLpNorm_comp_measurePreserving hf (Measure.measurePreserving_neg volume)).trans_le hf'
  cases even
  · exact hf'.trans (ENNReal.ofReal_le_ofReal (by linarith))
  · change eLpNorm ((Real.sqrt 2)⁻¹ • (f + g)) (.ofReal p) volume ≤ _
    rw [eLpNorm_const_smul, two_mul, ENNReal.ofReal_add he he]
    refine le_trans (mul_le_of_le_one_left' ?_) <|
      (eLpNorm_add_le (ENNReal.one_le_ofReal.mpr hp)).trans (add_le_add hf' hg')
    rw [← ofReal_norm, Real.norm_of_nonneg (by positivity : 0 ≤ (Real.sqrt 2)⁻¹)]
    exact ENNReal.ofReal_le_one.mpr sqrt_inv_le

/-- All estimates for the final small auxiliary term hold at the same width
and displacement. -/
theorem move_aux (even : Bool) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1/2)
    (ht : 1 ≤ t) (R L : ℝ) {J : Set ℝ} (hJ : IsCompact J) (hmin : ∀ p ∈ J, 1 ≤ p)
    {w : Raw} (hn : ∀ᵐ x, 0 ≤ w x) (hs : ∃ T : ℝ, ∀ᵐ x, T < |x| → w x = 0)
    (hb : eLpNorm w ∞ volume < .ofReal η) (hm : MemLp w ∞ volume)
    (hw : eLpNorm w (.ofReal t) volume < .ofReal η) (he : 0 < ε) :
    ∃ ξ > L, ∃ (F : ℂ → ℂ) (v : Raw), Regular F v ∧ (even = true → Function.Even v) ∧
      (∀ z : ℂ, ‖z‖ ≤ R → ‖F z‖ ≤ 2*η) ∧ (∀ x, ‖v x‖ ≤ 2*η) ∧
      eLpNorm v (.ofReal t) volume ≤ .ofReal (4*η) ∧
      ∀ p ∈ J, eLpNorm (v - auxiliary even ξ w) (.ofReal p) volume < .ofReal ε := by
  obtain ⟨T,hs⟩ := hs
  have hh : Input w η T := ⟨hm.aestronglyMeasurable,hn,ae_norm_bound hb.le hη.le,hs⟩
  obtain ⟨M,hM⟩ := hJ.bddAbove
  obtain ⟨σ,hσ,happrox⟩ := hh.approximate hη' (lt_min hη (by positivity : 0 < ε / 4)) (max t M)
  let y := smooth w σ
  have hy := hh.regular hσ
  obtain ⟨B,hB⟩ := hy.escape R η hη
  obtain ⟨ξ, hξ⟩ := exists_gt (max L B)
  refine ⟨ξ,(max_lt_iff.mp hξ).1, _, _, regular_aux hy even ξ, ?_,
    aux_disk even ξ (hB _ ((max_lt_iff.mp hξ).2.trans_le (le_abs_self _))),
    aux_bound even ξ (hh.smooth_sup hσ), ?_, ?_⟩
  · intro h
    subst even
    exact even_aux _ _
  · have hsmall : eLpNorm (y-w) (.ofReal t) volume ≤ .ofReal η :=
      (happrox _ ht (le_max_left _ _)).le.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))
    have hsum : eLpNorm y (.ofReal t) volume ≤ .ofReal (2*η) := by
      have ha := eLpNorm_add_le (f := y-w) (g := w) (μ := volume) (ENNReal.one_le_ofReal.mpr ht)
      rw [sub_add_cancel] at ha
      rw [two_mul, ENNReal.ofReal_add hη.le hη.le]
      exact ha.trans (add_le_add hsmall hw.le)
    rw [show 4*η = 2*(2*η) by ring]
    exact aux_lp even ξ hy.integrable.1 ht (by positivity) hsum
  · intro p hp
    have hsmall : eLpNorm (y-w) (.ofReal p) volume ≤ .ofReal (ε/4) :=
      (happrox _ (hmin p hp) ((hM hp).trans (le_max_right _ _))).le.trans
        (ENNReal.ofReal_le_ofReal (min_le_right _ _))
    rw [aux_sub]
    exact (aux_lp even ξ (hy.integrable.1.sub hm.aestronglyMeasurable) (hmin p hp) (by positivity) hsmall).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff he).mpr (by linarith))

end SCSUpdate.Density.Entire
