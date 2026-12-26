module

public import Lean_Code.Update.SharpModelFinish
public import Lean_Code.Update.ChannelsBasic

@[expose] public section

/-!
# Translation and symmetrization of the auxiliary step

Reflection preserves the real Gram matrix of a translated family.
Moving both copies sufficiently far apart realizes their normalized sum
without changing any synthesis norm.
-/
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter
open scoped ENNReal InnerProductSpace Topology

namespace SCSUpdate.SharpModel
open Density

def shift (a : ℝ) : X →ₗᵢ[ℝ] X :=
  Lp.compMeasurePreservingₗᵢ ℝ (fun x : ℝ => x - a) (measurePreserving_sub_right volume a)

def mirror : X →ₗᵢ[ℝ] X :=
  Lp.compMeasurePreservingₗᵢ ℝ Neg.neg (Measure.measurePreserving_neg volume)

theorem shift_apply (a : ℝ) (x : X) : shift a x = translateClass a x := rfl

theorem shift_ae (a : ℝ) (x : X) : shift a x =ᵐ[volume] fun t => x (t - a) :=
  ShowcaseProofs.translate_ae _ _

theorem mirror_ae (x : X) : mirror x =ᵐ[volume] fun t => x (-t) :=
  Lp.coeFn_compMeasurePreserving x (Measure.measurePreserving_neg volume)

theorem shift_add (a b : ℝ) (x : X) : shift a (shift b x) = shift (a + b) x :=
  ShowcaseProofs.translate_add _ _ _

theorem shift_comm (a b : ℝ) (x : X) : shift a (shift b x) = shift b (shift a x) := by
  rw [shift_add, shift_add, add_comm]

theorem shift_mirror (a : ℝ) (x : X) : shift a (mirror x) = mirror (shift (-a) x) := by
  apply Lp.ext
  filter_upwards [shift_ae a (mirror x), mirror_ae (shift (-a) x),
    (measurePreserving_sub_right volume a).quasiMeasurePreserving.ae_eq_comp (mirror_ae x),
    (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae_eq_comp (shift_ae (-a) x)]
      with t h₁ h₂ h₃ h₄
  simp only [Function.comp_apply] at h₃ h₄
  rw [h₁, h₂, h₃, h₄]
  congr 1
  ring

theorem gram_reverse (a b : ℝ) (w : X) :
    ⟪shift (-a) w, shift (-b) w⟫_ℝ = ⟪shift a w, shift b w⟫_ℝ := by
  rw [← (shift (a + b)).inner_map_map, shift_add, shift_add,
    show a + b + -a = b by ring, show a + b + -b = a by ring, real_inner_comm]

variable {n : ℕ}

def mix (a : Fin n → ℝ) (w : X) : Coeff n →ₗ[ℝ] X where
  toFun x := ∑ i, x i • shift (a i) w
  map_add' x y := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' t x := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

theorem mix_apply (a : Fin n → ℝ) (w : X) (x : Coeff n) :
    mix a w x = ∑ i, x i • shift (a i) w := rfl

theorem mix_single (a : Fin n → ℝ) (w : X) (i : Fin n) :
    mix a w (Pi.single i 1) = shift (a i) w := by
  simp [mix_apply, Pi.single_apply, ite_smul]

theorem mix_gram (a : Fin n → ℝ) (w : X) (x : Coeff n) :
    ‖mix (-a) w x‖ ^ 2 = ‖mix a w x‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, mix_apply, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right, Pi.neg_apply, gram_reverse]

def extra (even : Bool) (ξ : ℝ) (w : X) : X :=
  if even then (Real.sqrt 2)⁻¹ • (shift ξ w + mirror (shift ξ w))
  else shift ξ w

theorem extra_ae {u : Raw} {w : X} (hw : w =ᵐ[volume] u) (even : Bool) (ξ : ℝ) :
    extra even ξ w =ᵐ[volume] auxiliary even ξ u := by
  have ht : shift ξ w =ᵐ[volume] fun t => u (t - ξ) :=
    ShowcaseProofs.translate_ae_congr _ _ hw
  cases even with
  | false => exact ht
  | true =>
    have hm := (mirror_ae (shift ξ w)).trans
      ((Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae_eq_comp ht)
    exact (Lp.coeFn_smul _ _).trans ((Lp.coeFn_add _ _).trans (ht.add hm) |>.const_smul _)

theorem mix_extra (a : Fin n → ℝ) (w : X) (x : Coeff n) (ξ : ℝ) :
    mix a (extra true ξ w) x =
      (Real.sqrt 2)⁻¹ • (shift ξ (mix a w x) + mirror (shift ξ (mix (-a) w x))) := by
  simp only [mix_apply, extra, ite_true, map_smul, map_add, shift_mirror, Pi.neg_apply,
    shift_comm _ ξ, map_sum, Finset.smul_sum, smul_add, Finset.sum_add_distrib,
    smul_comm (x _) (Real.sqrt 2)⁻¹]

def Supported (x : X) (R : ℝ) : Prop := ∀ᵐ t, x t ≠ 0 → |t| ≤ R

theorem Supported.mix {w : X} {R M : ℝ} (hw : Supported w R)
    {a : Fin n → ℝ} (ha : ∀ i, |a i| ≤ M) (x : Coeff n) :
    Supported (SharpModel.mix a w x) (R + M) := by
  have hh (i : Fin n) : ∀ᵐ t, R + M < |t| → (x i • shift (a i) w) t = 0 := by
    filter_upwards [Lp.coeFn_smul (x i) (shift (a i) w), shift_ae (a i) w,
      (measurePreserving_sub_right volume (a i)).quasiMeasurePreserving.ae hw] with t hs ht hm h
    rw [hs, Pi.smul_apply, ht]
    have hz : w (t - a i) = 0 := by
      by_contra hn
      have htri := abs_sub_le t (a i) 0
      rw [sub_zero, sub_zero] at htri
      exact h.not_ge (htri.trans (add_le_add (hm hn) (ha _)))
    rw [hz, smul_zero]
  rw [mix_apply]
  filter_upwards [ae_all_iff.mpr hh, Lp.coeFn_fun_finsetSum Finset.univ
    (fun i => x i • shift (a i) w)] with t h he hn
  exact le_of_not_gt fun ht => hn (he.trans (Finset.sum_eq_zero fun i _ => h i ht))

theorem Supported.right {w : X} {R : ℝ} (hw : Supported w R) (ξ : ℝ) :
    ∀ᵐ t, shift ξ w t ≠ 0 → ξ - R ≤ t ∧ t ≤ ξ + R := by
  filter_upwards [shift_ae ξ w, (measurePreserving_sub_right volume ξ).quasiMeasurePreserving.ae hw]
    with t ht he hn
  rw [ht] at hn
  have hm := abs_le.mp (he hn)
  constructor <;> linarith

theorem Supported.left {w : X} {R : ℝ} (hw : Supported w R) (ξ : ℝ) :
    ∀ᵐ t, mirror (shift ξ w) t ≠ 0 → ξ - R ≤ -t ∧ -t ≤ ξ + R := by
  filter_upwards [mirror_ae (shift ξ w),
    (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae (hw.right ξ)] with t ht h hn
  exact h (ht ▸ hn)

theorem mix_shift (a : Fin n → ℝ) (w : X) (x : Coeff n) (ξ : ℝ) :
    mix a (shift ξ w) x = shift ξ (mix a w x) := by
  simp only [mix_apply, shift_comm _ ξ, map_sum, map_smul]

theorem mix_extra_support {w : X} {R M ξ : ℝ} (hw : Supported w R)
    {a : Fin n → ℝ} (ha : ∀ i, |a i| ≤ M) (x : Coeff n) (even : Bool)
    (hξ : R + M < ξ) :
    ∀ᵐ t, mix a (extra even ξ w) x t ≠ 0 → ξ - (R + M) ≤ |t| ∧ |t| ≤ ξ + (R + M) := by
  have hh := (hw.mix ha x).right ξ
  have hl := (hw.mix (a := -a) (fun i => by simpa using ha i) x).left ξ
  cases even with
  | false =>
    rw [show extra false ξ w = shift ξ w from rfl, mix_shift]
    filter_upwards [hh] with t ht hn
    have := ht hn
    rwa [abs_of_pos (by linarith : 0 < t)]
  | true =>
    rw [mix_extra]
    let y := shift ξ (mix a w x)
    let z := mirror (shift ξ (mix (-a) w x))
    filter_upwards [hh, hl, Lp.coeFn_smul (Real.sqrt 2)⁻¹ (y + z), Lp.coeFn_add y z]
      with t hr hl' hsm hadd hn
    change ((Real.sqrt 2)⁻¹ • (y + z)) t ≠ 0 at hn
    rw [hsm, Pi.smul_apply, hadd, Pi.add_apply] at hn
    by_cases h : y t = 0
    · have h' : z t ≠ 0 := fun hz => hn (by rw [h, hz, add_zero, smul_zero])
      have := hl' h'
      rwa [abs_of_neg (by linarith : t < 0)]
    · have := hr h
      rwa [abs_of_pos (by linarith : 0 < t)]

theorem mix_extra_norm {w : X} {R M ξ : ℝ} (hw : Supported w R)
    {a : Fin n → ℝ} (ha : ∀ i, |a i| ≤ M) (x : Coeff n) (even : Bool)
    (hξ : R + M < ξ) : ‖mix a (extra even ξ w) x‖ = ‖mix a w x‖ := by
  cases even with
  | false =>
    rw [show extra false ξ w = shift ξ w from rfl, mix_shift, LinearIsometry.norm_map]
  | true =>
    have ho : ⟪shift ξ (mix a w x), mirror (shift ξ (mix (-a) w x))⟫_ℝ = 0 := by
      rw [L2.inner_def]
      apply integral_eq_zero_of_ae
      filter_upwards [(hw.mix ha x).right ξ,
        (hw.mix (a := -a) (fun i => by simpa using ha i) x).left ξ] with t hr hl
      by_cases h : shift ξ (mix a w x) t = 0
      · rw [h, inner_zero_left, Pi.zero_apply]
      · have : mirror (shift ξ (mix (-a) w x)) t = 0 := by
          by_contra hn
          linarith [(hr h).1, (hl hn).1]
        rw [this, inner_zero_right, Pi.zero_apply]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [mix_extra, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), norm_add_sq_real, ho,
      LinearIsometry.norm_map, LinearIsometry.norm_map, LinearIsometry.norm_map, mix_gram]
    ring

theorem norm_sq_disjoint {f g : X} {R : ℝ} (hf : Supported f R)
    (hg : ∀ᵐ t, g t ≠ 0 → R < |t|) : ‖f + g‖ ^ 2 = ‖f‖ ^ 2 + ‖g‖ ^ 2 := by
  have ho : ⟪f, g⟫_ℝ = 0 := by
    rw [L2.inner_def]
    apply integral_eq_zero_of_ae
    filter_upwards [hf, hg] with t hx hy
    by_cases h : f t = 0
    · rw [h, inner_zero_left, Pi.zero_apply]
    · have : g t = 0 := by
        by_contra hn
        exact (hy hn).not_ge (hx h)
      rw [this, inner_zero_right, Pi.zero_apply]
  rw [norm_add_sq_real, ho, mul_zero, add_zero]

end SCSUpdate.SharpModel
