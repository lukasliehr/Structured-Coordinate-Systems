module

public import Lean_Code.Update.PhysicalCells
public import Lean_Code.Update.FixedBump
public import Lean_Code.Update.EntireNorm

@[expose] public section

/-! Uniform translation and truncation estimates obtained from two exponents. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace SCSUpdate.Lattice.Physical
open Density
open PositiveBiorthogonal (cut coeFn_cut cut_norm_le)

variable {v h : Raw} {q t ε : ℝ} {p : ℝ≥0∞}
theorem power_norm (hf : p ≠ ∞) {x : X p} (hx : x =ᵐ[volume] v) :
    power p.toReal v = ‖x‖ := by
  rw [power, ENNReal.ofReal_toReal hf,Lp.norm_def,eLpNorm_congr_ae hx]

private theorem integral_power (hv : AllLp v) (ht : 1 ≤ t) :
    (∫ x, ‖v x‖ ^ t) = power t v ^ t := by
  have ht0 := zero_lt_one.trans_le ht
  rw [power_formula (hv.atReal ht) ht0, Real.rpow_inv_rpow (by positivity) ht0.ne']

private theorem interpolate_one (hv : AllLp v) (ht : 1 ≤ t) (htq : t ≤ q)
    (h1 : power 1 v ≤ 1/2) (hq : power q v ≤ 1/2) : power t v ≤ 1 := by
  have ht0 := zero_lt_one.trans_le ht
  have hq0 := ht0.trans_le htq
  have hi := integrable_power (hv.atReal (le_refl 1)) zero_lt_one
  have hj := integrable_power (hv.atReal (ht.trans htq)) hq0
  have hh := integral_mono (integrable_power (hv.atReal ht) ht0) (hi.add hj)
    (fun x => power_dom zero_lt_one ht htq (v x))
  rw [integral_power hv ht, integral_add' hi hj, integral_power hv le_rfl,
    Real.rpow_one, integral_power hv (ht.trans htq)] at hh
  have hle : power q v ^ q ≤ 1/2 := by
    refine (Real.rpow_le_rpow ENNReal.toReal_nonneg hq hq0.le).trans ?_
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
      (by norm_num : (0:ℝ) < 1/2) (by norm_num) (ht.trans htq)
  apply (Real.rpow_le_rpow_iff (show 0 ≤ power t v from ENNReal.toReal_nonneg) zero_le_one ht0).mp
  rw [Real.one_rpow]
  linarith

theorem interpolate (hv : AllLp v) (ht : 1 ≤ t) (htq : t ≤ q)
    (he : 0 < ε) (h1 : power 1 v ≤ ε/2) (hq : power q v ≤ ε/2) : power t v ≤ ε := by
  have hh (r : ℝ) (hr : power r v ≤ ε/2) : power r (ε⁻¹ • v) ≤ 1/2 := by
    rw [power_smul,abs_of_pos (inv_pos.mpr he),inv_mul_le_iff₀ he]
    linarith
  have hu := interpolate_one (hv.smul ε⁻¹) ht htq (hh 1 h1) (hh q hq)
  rwa [power_smul,abs_of_pos (inv_pos.mpr he),inv_mul_le_iff₀ he,mul_one] at hu

def diff (v : Raw) (a : ℝ) := fun x => v (x-a) - v x

theorem diff_mem (hv : AllLp v) (a : ℝ) : AllLp (diff v a) :=
  fun _ h => ((hv _ h).comp_measurePreserving (measurePreserving_sub_right volume a)).sub (hv _ h)

variable [Fact (1 ≤ p)]
theorem diff_ae {x : X p} (hx : x =ᵐ[volume] v) (a : ℝ) :
    (tr a x - x : X p) =ᵐ[volume] diff v a :=
  (Lp.coeFn_sub _ _).trans ((ShowcaseProofs.translate_ae_congr a x hx).sub hx)

theorem shift_close_at (hv : AllLp v) (ht : 1 ≤ t) (he : 0 < ε) :
    ∃ δ > 0, ∀ b : ℝ, |b| < δ → power t (diff v b) ≤ ε := by
  let : Fact (1 ≤ ENNReal.ofReal t) := ⟨ENNReal.one_le_ofReal.mpr ht⟩
  let x := (hv.atReal ht).toLp v
  obtain ⟨δ,hδ,hh⟩ := Metric.continuousAt_iff.mp
    (show ContinuousAt (fun b => ShowcaseProofs.translate b x) 0 from
      (ShowcaseProofs.continuous_translate ENNReal.ofReal_ne_top x).continuousAt) ε he
  refine ⟨δ,hδ,fun b hb => ?_⟩
  rw [power_eq (diff_ae (x := x) (hv.atReal ht).coeFn_toLp b)]
  have he' := hh (show dist b 0 < δ by simpa [Real.dist_eq] using hb)
  rw [ShowcaseProofs.translate_zero,dist_eq_norm] at he'
  exact he'.le

theorem shift_close (hv : AllLp v) (hq : 1 ≤ q) (he : 0 < ε) :
    ∃ δ > 0, ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ∞ → 1 ≤ p.toReal → p.toReal ≤ q →
      ∀ (x : X p), x =ᵐ[volume] v → ∀ a b : ℝ, |a-b| < δ → ‖tr a x-tr b x‖ ≤ ε := by
  obtain ⟨d,hd,h1⟩ := shift_close_at hv le_rfl (half_pos he)
  obtain ⟨s,hs,hq'⟩ := shift_close_at hv hq (half_pos he)
  refine ⟨min d s, lt_min hd hs, ?_⟩
  intro p i hf ht htq x hx a b hab
  have hh := interpolate (diff_mem hv (a-b)) ht htq he (h1 _ (lt_min_iff.mp hab).1)
    (hq' _ (lt_min_iff.mp hab).2)
  rw [power_norm hf (diff_ae hx _), ← tr_norm b, map_sub,tr_trans, add_sub_cancel] at hh
  exact hh

def truncRaw (T : ℝ) (v : Raw) := {x : ℝ | |x| ≤ T}.indicator v
theorem truncMeas (T : ℝ) : MeasurableSet {x : ℝ | |x| ≤ T} :=
  measurableSet_le measurable_id.abs measurable_const

theorem trunc_close_at (hv : AllLp v) (ht : 1 ≤ t) (he : 0 < ε) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ T ≥ D, power t (v - truncRaw T v) ≤ ε := by
  let : Fact (1 ≤ ENNReal.ofReal t) := ⟨ENNReal.one_le_ofReal.mpr ht⟩
  let x := (hv.atReal ht).toLp v
  have hx : x =ᵐ[volume] v := (hv.atReal ht).coeFn_toLp
  obtain ⟨D,u,hD,hu,hclose,-⟩ := Fixed.compact_approx ENNReal.ofReal_lt_top x he
  refine ⟨D,hD,fun T hT => ?_⟩
  let y := cut _ (truncMeas T) x
  have hy : y =ᵐ[volume] truncRaw T v := (coeFn_cut _ (truncMeas T) x).trans
    hx.indicator
  rw [power_eq ((Lp.coeFn_sub x y).trans (hx.sub hy))]
  refine le_trans (Lp.norm_le_norm_of_ae_le ?_) hclose.le
  filter_upwards [Lp.coeFn_sub x y, Lp.coeFn_sub x u, hu, coeFn_cut _ (truncMeas T) x]
    with a ha hb hc hd
  change y a = _ at hd
  rw [ha,hb,Pi.sub_apply,Pi.sub_apply,hd]
  by_cases hh : |a| ≤ T
  · rw [indicator_of_mem (show a ∈ {x : ℝ | |x| ≤ T} from hh), sub_self,norm_zero]
    exact norm_nonneg _
  · rw [indicator_of_notMem (show a ∉ {x : ℝ | |x| ≤ T} from hh),hc (hT.trans_lt (not_le.mp hh))]

theorem trunc_close (hv : AllLp v) (hq : 1 ≤ q) (he : 0 < ε) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ∞ → 1 ≤ p.toReal → p.toReal ≤ q →
      ∀ (x : X p), x =ᵐ[volume] v → ∃ y : X p, (∀ᵐ t, T < |t| → y t = 0) ∧
        ‖x-y‖ ≤ ε ∧ ‖y‖ ≤ ‖x‖ := by
  obtain ⟨d,hd,h1⟩ := trunc_close_at hv le_rfl (half_pos he)
  obtain ⟨s,_,hq'⟩ := trunc_close_at hv hq (half_pos he)
  let T := max d s
  refine ⟨T,hd.trans (le_max_left _ _),?_⟩
  intro p i hf ht htq x hx
  let y := cut _ (truncMeas T) x
  have hy : y =ᵐ[volume] truncRaw T v := (coeFn_cut _ (truncMeas T) x).trans hx.indicator
  refine ⟨y,?_,?_,cut_norm_le _ _ _⟩
  · filter_upwards [hy] with a ha hb
    exact ha.trans (indicator_of_notMem (show a ∉ {x : ℝ | |x| ≤ T} from hb.not_ge) _)
  · have hut : AllLp (truncRaw T v) := fun _ h => (hv _ h).indicator (truncMeas T).nullMeasurableSet
    have hh := interpolate (hv.sub hut) ht htq he (h1 T (le_max_left _ _)) (hq' T (le_max_right _ _))
    rwa [power_norm hf ((Lp.coeFn_sub x y).trans (hx.sub hy))] at hh

end SCSUpdate.Lattice.Physical
