module

public import Lean_Code.Update.TemplateSpace

@[expose] public section

/-! Simultaneous estimates on an unbounded interval of exponents using one
finite exponent and the uniform norm. -/

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace SCSUpdate.Density.Entire

variable {a b C : ℝ} {v w : Raw}

/-- The raw moment formula applies to arbitrary functions. For Mathlib's
extended norm the same identity holds on a.e. strongly measurable inputs. -/
theorem epow (ha : 0 < a) (v : Raw) :
    eLpNorm' v a volume ^ a = ∫⁻ x, ‖v x‖ₑ ^ a :=
  (lintegral_rpow_enorm_eq_rpow_eLpNorm' ha).symm

theorem epow_of_measurable (ha : 0 < a) (hm : AEStronglyMeasurable v volume) :
    eLpNorm v (.ofReal a) volume ^ a = ∫⁻ x, ‖v x‖ₑ ^ a := by
  rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr ha).ne' ENNReal.ofReal_ne_top hm,
    ENNReal.toReal_ofReal ha.le, epow ha]

theorem higher_bound (ha : 0 < a) (hab : a ≤ b)
    (hu : ∀ᵐ x, ‖v x‖ ≤ C) (h : eLpNorm v (.ofReal a) volume ≤ .ofReal C) :
    eLpNorm v (.ofReal b) volume ≤ .ofReal C := by
  have hb := ha.trans_le hab
  have hba := sub_nonneg.mpr hab
  have split (t : ℝ≥0∞) : t ^ b = t ^ a * t ^ (b-a) := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ ha.le hba, add_sub_cancel]
  have hm := aestronglyMeasurable_of_eLpNorm_ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)
  rw [← ENNReal.rpow_le_rpow_iff hb, epow_of_measurable hb hm, split (.ofReal C)]
  refine le_trans (b := ∫⁻ x, ‖v x‖ₑ ^ a * (.ofReal C : ℝ≥0∞) ^ (b-a)) ?_ ?_
  · apply lintegral_mono_ae
    filter_upwards [hu] with x hx
    rw [split]
    exact mul_le_mul_right (ENNReal.rpow_le_rpow
      (by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hx) hba) _
  · rw [lintegral_mul_const' _ _ (ENNReal.rpow_ne_top_of_nonneg hba ENNReal.ofReal_ne_top),
      ← epow_of_measurable ha hm]
    exact mul_le_mul_left (ENNReal.rpow_le_rpow h ha.le) _

theorem ae_norm_bound (h : eLpNorm v ∞ volume ≤ .ofReal C) (hC : 0 ≤ C) :
    ∀ᵐ x, ‖v x‖ ≤ C := by
  have hh := eLpNormEssSup_le_eLpNorm_top.trans h
  filter_upwards [ae_le_eLpNormEssSup (f := v) (μ := volume)] with x hx
  simpa only [toReal_enorm] using ENNReal.toReal_le_of_le_ofReal hC (hx.trans hh)

theorem higher_mem (ha : 0 < a) (hab : a ≤ b)
    (hu : MemLp v ∞ volume) (h : MemLp v (.ofReal a) volume) :
    MemLp v (.ofReal b) volume := by
  let C := (eLpNorm v ∞ volume).toReal + power a v
  have hc : 0 ≤ C := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hC : eLpNorm v ∞ volume ≤ .ofReal C :=
    (ENNReal.ofReal_toReal hu.eLpNorm_ne_top).symm.trans_le
      (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right ENNReal.toReal_nonneg))
  have hC' : eLpNorm v (.ofReal a) volume ≤ .ofReal C :=
    (ENNReal.ofReal_toReal h.eLpNorm_ne_top).symm.trans_le
      (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left ENNReal.toReal_nonneg))
  exact (higher_bound ha hab (ae_norm_bound hC hc) hC').trans_lt ENNReal.ofReal_lt_top

theorem allLp_of_int (hi : Integrable v volume) (hu : MemLp v ∞ volume) : AllLp v := by
  intro t ht
  by_cases h : t = ∞
  · rwa [h]
  have hm : 1 ≤ t.toReal := by simpa using ENNReal.toReal_mono h ht
  have := higher_mem zero_lt_one hm hu (by simpa using memLp_one_iff_integrable.mpr hi)
  rwa [ENNReal.ofReal_toReal h] at this

theorem ep_bound (hv : MemLp v (.ofReal a) volume) (h : power a v ≤ C) :
    eLpNorm v (.ofReal a) volume ≤ .ofReal C :=
  (ENNReal.ofReal_toReal hv.eLpNorm_ne_top).symm.trans_le (ENNReal.ofReal_le_ofReal h)

theorem sub_bound {p : ℝ≥0∞} (hp : 1 ≤ p) {u : Raw}
    (_hu : AEStronglyMeasurable u volume) (_hv : AEStronglyMeasurable v volume)
    (_hw : AEStronglyMeasurable w volume) :
    eLpNorm (u - w) p volume ≤ eLpNorm (u - v) p volume + eLpNorm (v - w) p volume := by
  simpa only [sub_add_sub_cancel] using eLpNorm_add_le (f := u-v) (g := v-w) (μ := volume) hp

theorem sub_reverse (v w : Raw) (p : ℝ≥0∞) :
    eLpNorm (v - w) p volume = eLpNorm (w - v) p volume := by
  rw [← eLpNorm_neg, neg_sub]

end SCSUpdate.Density.Entire
