module

public import Lean_Code.Update.RankProofDual

@[expose] public section

/-! The derivative of the norming map, in the scalar and function spaces. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology ComplexConjugate
namespace SCSUpdate.RankProof
variable {𝕜 : Type} [RCLike 𝕜] {r : ℝ}

private def D (r : ℝ) (a b : 𝕜) :=
  J r a * (conj (b/a) + ((r-2) * RCLike.re (b/a) : ℝ) * (1:𝕜))

private theorem deriv_J_one (r : ℝ) (z : 𝕜) :
    HasDerivAt (fun t : ℝ => J r (1+t • z))
      (conj z + ((r-2) * RCLike.re z : ℝ)*(1:𝕜)) 0 := by
  have hd : HasDerivAt (fun t : ℝ => ‖1+t • z‖ ^ (r-2)) ((r-2) * RCLike.re z) 0 := by
    have h := ((((hasDerivAt_id' (0:ℝ)).smul_const z).const_add 1).norm_sq).rpow_const
      (p := (r-2)/2) (Or.inl (by simp))
    have he (t : ℝ) : (‖1+t • z‖^2) ^ ((r-2)/2) = ‖1+t • z‖ ^ (r-2) := by
      rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _), show (2:ℝ) * ((r-2)/2) = r-2 by ring]
    have hi : inner ℝ (1:𝕜) z = RCLike.re z := by
      rw [real_inner_eq_re_inner 𝕜, RCLike.inner_apply, map_one, mul_one]
    simp only [he, zero_smul, add_zero, one_smul, norm_one, one_pow, Real.one_rpow, hi] at h
    convert h using 1
    ring
  have hc : HasDerivAt (fun t : ℝ => conj (1+t • z)) (conj z) 0 := by
    simpa only [map_add, map_one, RCLike.conj_smul, one_smul] using
      (((hasDerivAt_id' (0:ℝ)).smul_const (conj z)).const_add 1)
  have he := hd.smul hc
  simp only [zero_smul, add_zero, norm_one, Real.one_rpow, one_smul, map_one] at he
  rw [← RCLike.real_smul_eq_coe_mul]
  exact he

private theorem deriv_J (hr : 2 < r) (a b : 𝕜) :
    HasDerivAt (fun t : ℝ => J r (a+t • b)) (D r a b) 0 := by
  by_cases ha : a = 0
  · subst a
    simp only [D, J_zero, zero_mul, zero_add]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have h : Tendsto (fun t : ℝ => ‖t • b‖ ^ (r-2)) (𝓝[≠] 0) (𝓝 0) := by
      have hh : Continuous (fun t : ℝ => ‖t • b‖ ^ (r-2)) := by
        exact (continuous_id.smul continuous_const).norm.rpow_const (fun _ => Or.inr (sub_pos.mpr hr).le)
      simpa only [zero_smul, norm_zero, Real.zero_rpow (sub_pos.mpr hr).ne']
        using (hh.continuousAt (x := 0)).mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
    have hh := h.smul (tendsto_const_nhds (x := conj b))
    rw [zero_smul] at hh
    refine hh.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [zero_add, zero_smul, J_zero, sub_zero, J, RCLike.conj_smul, smul_comm t⁻¹,
      inv_smul_smul₀ (show t ≠ 0 from ht)]
  · unfold D
    refine ((deriv_J_one r (b/a)).const_mul (J r a)).congr_of_eventuallyEq
      (Eventually.of_forall fun t => ?_)
    dsimp
    rw [← J_mul, mul_add, mul_one, mul_smul_comm, mul_div_cancel₀ _ ha]

private theorem norm_D (hr : 2 < r) (a b : 𝕜) :
    ‖D r a b‖ ≤ (r-1) * ‖a‖ ^ (r-2) * ‖b‖ := by
  by_cases ha : a = 0
  · simp [D, ha, Real.zero_rpow (sub_pos.mpr hr).ne']
  have hb : ‖conj (b/a) + ((r-2)*RCLike.re (b/a) : ℝ)*(1:𝕜)‖ ≤ (r-1) * ‖b/a‖ := by
    apply (norm_add_le _ _).trans
    rw [RCLike.norm_conj, mul_one, RCLike.norm_ofReal, abs_mul,
      abs_of_pos (sub_pos.mpr hr)]
    nlinarith [RCLike.abs_re_le_norm (b/a)]
  have hn := norm_ne_zero_iff.mpr ha
  unfold D
  rw [norm_mul, norm_J (by linarith : 1 < r)]
  refine (mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg (norm_nonneg _) _)).trans_eq ?_
  rw [norm_div, show r - 1 = r - 2 + 1 by ring, Real.rpow_add_one hn]
  field_simp

private theorem J_bound (hr : 2 < r) (a b : 𝕜) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    ‖t⁻¹ • (J r (a+t • b) - J r a)‖ ≤ (r-1) * (‖a‖+‖b‖) ^ (r-1) := by
  have hd (x : ℝ) : HasDerivAt (fun y : ℝ => J r (a+y • b)) (D r (a+x • b) b) x := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    simpa only [add_smul, add_assoc, zero_add, zero_smul, add_zero] using
      (hasDerivAt_iff_tendsto_slope_zero.mp (deriv_J hr (a+x • b) b))
  have hb (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
      ‖D r (a+x • b) b‖ ≤ (r-1) * (‖a‖+‖b‖) ^ (r-1) := by
    apply (norm_D hr _ _).trans
    have h : ‖a+x • b‖ ≤ ‖a‖+‖b‖ := by
      apply (norm_add_le _ _).trans
      rw [norm_smul_of_nonneg hx.1]
      exact add_le_add_right (mul_le_of_le_one_left (norm_nonneg _) hx.2) _
    rw [show (‖a‖+‖b‖) ^ (r-1) = (‖a‖+‖b‖) ^ (r-2) * (‖a‖+‖b‖) by
      rw [← Real.rpow_add_one' (by positivity) (by linarith), show r-2+1 = r-1 by ring], ← mul_assoc]
    have : 0 ≤ r-1 := by linarith
    gcongr
    linarith [norm_nonneg a]
  have hh := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (hd x).hasDerivWithinAt) hb (Set.left_mem_Icc.mpr zero_le_one) ⟨ht.le, ht1⟩
  rw [zero_smul, add_zero, sub_zero, Real.norm_of_nonneg ht.le] at hh
  rw [norm_smul_of_nonneg (inv_nonneg.mpr ht.le), inv_mul_le_iff₀ ht, mul_comm t]
  exact hh

variable {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- Closed spaces carried into each other by the two norming maps. -/
structure DualPair (U : Submodule 𝕜 (L 𝕜 p)) (V : Submodule 𝕜 (L 𝕜 q)) : Prop where
  hp : p ≠ ∞
  hq : q ≠ ∞
  hr : p.toReal.HolderConjugate q.toReal
  cl : IsClosed (U : Set (L 𝕜 p))
  cl' : IsClosed (V : Set (L 𝕜 q))
  fwd : ∀ {f}, InSpace U f → InSpace V (fun x => J p.toReal (f x))
  bwd : ∀ {g}, InSpace V g → InSpace U (fun x => J q.toReal (g x))

namespace DualPair
variable {U : Submodule 𝕜 (L 𝕜 p)} {V : Submodule 𝕜 (L 𝕜 q)}
variable (H : DualPair U V) {u w : ℝ → 𝕜}
include H

theorem symm : DualPair V U :=
  ⟨H.hq, H.hp, H.hr.symm, H.cl', H.cl, H.bwd, H.fwd⟩

private theorem majorant (hu : InSpace U u) (hw : InSpace U w) :
    MemLp (fun x => (p.toReal-1) * (‖u x‖+‖w x‖) ^ (p.toReal-1)) q volume := by
  let f := fun x => ‖u x‖+‖w x‖
  have hm : MemLp f p volume := hu.memLp.norm.add hw.memLp.norm
  let s := ENNReal.ofReal (p.toReal-1)
  have he : s.toReal = p.toReal-1 := ENNReal.toReal_ofReal (sub_pos.mpr H.hr.lt).le
  have heq : p / s = q := by
    have hs0 : s ≠ 0 := (ENNReal.ofReal_pos.mpr (sub_pos.mpr H.hr.lt)).ne'
    apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.div_ne_top H.hp hs0) H.hq).mp
    rw [ENNReal.toReal_div, he, ← H.hr.conjugate_eq]
  have h := hm.norm_rpow_div s
  rw [heq, he] at h
  have hf (x) : ‖f x‖ = ‖u x‖+‖w x‖ := Real.norm_of_nonneg (by unfold f; positivity)
  simp only [hf] at h
  exact h.const_mul _

private theorem diff (hr : 2 < p.toReal) (hu : InSpace U u) (hw : InSpace U w) :
    InSpace V (fun x => D p.toReal (u x) (w x)) := by
  let t (n : ℕ) := ((n:ℝ)+1)⁻¹
  have ht (n : ℕ) : 0 < t n := by unfold t; positivity
  have ht1 (n : ℕ) : t n ≤ 1 := inv_le_one_of_one_le₀ (by simp)
  have hlim : Tendsto t atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => (ht n).ne'⟩
    exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  apply InSpace.lim H.hq H.cl'
    (fun n => ((H.fwd (hu.add (hw.smul (t n)))).sub (H.fwd hu)).smul (t n)⁻¹)
    (H.majorant hu hw)
  · exact fun n _ => J_bound hr _ _ (ht n) (ht1 n)
  · intro x
    simpa only [zero_add, zero_smul, add_zero, Function.comp_def] using
      (hasDerivAt_iff_tendsto_slope_zero.mp (deriv_J hr (u x) (w x))).comp hlim

/-- Differentiate also in the imaginary direction when it exists. -/
theorem derivative (hr : 2 < p.toReal) (hu : InSpace U u) (hw : InSpace U w) :
    InSpace V (fun x => J p.toReal (u x) * conj (w x/u x)) := by
  have ha := H.diff hr hu hw
  rcases RCLike.I_mul_I (K := 𝕜) with hI | hI
  · have hre (z : 𝕜) : (RCLike.re z : 𝕜) = z := by simpa [hI] using RCLike.re_add_im z
    have hconj (z : 𝕜) : conj z = z := by rw [RCLike.conj_eq_re_sub_im, hI, hre]; ring
    let c := ((p.toReal-1 : ℝ) : 𝕜)
    have hc : c ≠ 0 := RCLike.ofReal_ne_zero.mpr (by linarith)
    apply (ha.mul c⁻¹).ext
    intro x
    rw [D, hconj, RCLike.ofReal_mul, hre, mul_one]
    rw [← div_eq_inv_mul, div_eq_iff hc]
    simp only [c, RCLike.ofReal_sub, RCLike.ofReal_one, RCLike.ofReal_ofNat]
    ring
  · let i := (RCLike.I : 𝕜)
    have hb := H.diff hr hu (hw.mul i)
    have hc : (p.toReal : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr H.hr.pos.ne'
    have hsum (z : 𝕜) : (RCLike.re z : 𝕜) + i * RCLike.re (i*z) = conj z := by
      apply mul_left_cancel₀ (two_ne_zero (α := 𝕜))
      rw [mul_add, ← RCLike.add_conj, mul_left_comm, ← RCLike.add_conj, map_mul, RCLike.conj_I]
      unfold i
      linear_combination (z - conj z) * hI
    apply ((ha.add (hb.mul i)).mul (p.toReal : 𝕜)⁻¹).ext
    intro x
    rw [← div_eq_inv_mul, div_eq_iff hc, D, D, mul_div_assoc, map_mul, show conj i = -i from RCLike.conj_I,
      RCLike.ofReal_mul, RCLike.ofReal_mul, RCLike.ofReal_sub, RCLike.ofReal_ofNat]
    have hi : i * i = -1 := hI
    linear_combination J p.toReal (u x) * (p.toReal - 2 : 𝕜) * hsum (w x/u x)
      - J p.toReal (u x) * conj (w x/u x) * hi

end DualPair
end SCSUpdate.RankProof
