module

public import Lean_Code.Update.LatticeAuxObserve

@[expose] public section

/-! Removing the remaining profile ambiguity after the pair or block
readings. A separate unit channel retains the label coordinate. -/

noncomputable section
namespace SCSUpdate.Lattice
open Finset Sites Density
namespace Extra
variable {F : Scale} {s ε p H C B : ℝ} (P : Setup F s ε)

section Sites
open Readings
variable {n a : ℕ} [NeZero n] [NeZero a] {co : Bool}
  {R : Readings (Site n a)}

theorem coarse_mean (x : Site n a → ℝ) : mean (coarseR x) = mean x := by
  change (∑ i, coarseR x i) / total n a = (∑ i, x i) / total n a
  rw [Fintype.sum_prod_type (coarseR x), Fintype.sum_prod_type x]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  simp only [coarseR, LinearMap.coe_mk,AddHom.coe_mk, sum_const,card_univ,nsmul_eq_mul]
  rw [mul_inv_cancel_left₀ (by positivity)]

omit [NeZero n] in
theorem coarse_fix : coarseR (profile (n:=n) (a:=a)) = profile := by
  funext i
  simp only [coarseR,LinearMap.coe_mk,AddHom.coe_mk,profile,sum_const,card_univ,nsmul_eq_mul]
  rw [inv_mul_cancel_left₀ (by positivity)]

theorem coarse_rest (x : Site n a → ℝ) : rest (coarseR x) = coarseR (rest x) := by
  rw [rest_apply,coarse_mean,rest_apply,map_sub,map_smul,coarse_fix]

omit [NeZero n] in
theorem coarse_lift (x : Site n a → ℝ) : coarse (lift x) = lift (coarseR x) := by
  funext i; simp [coarse,coarseR,lift]

def recovered (n a : ℕ) [NeZero n] [NeZero a] (co : Bool) : Op (Site n a) (Site n a) :=
  if co then coarseR.comp rest else rest

theorem site_tracks (h : Reads R co C) (hC : 1 ≤ C) (hp : 1 < p) :
    Tracks R p (26*C) rest (recovered n a co) := by
  have hc := zero_le_one.trans hC
  obtain ⟨V,hV,he⟩ := h.inverse p hp
  let D := (extend (rest (n:=n) (a:=a))).comp V
  have hD (y : R.Out → ℂ) : countNorm p (D y) ≤ 2*(13*C)*countNorm p y := by
    refine (Tracks.extend_le hp.le (by norm_num) (rest_bound hp) (V y)).trans ?_
    exact (mul_le_mul_of_nonneg_left (hV y) (by norm_num : (0:ℝ) ≤ 2*13)).trans_eq (by ring)
  have hc0 : extend rest (carrier (n:=n) (a:=a)) = 0 := by
    change extend rest (lift profile) = _
    rw [extend_lift,rest_profile]
    funext i; simp [lift]
  have hr (x : Site n a → ℝ) : R.read p (lift (rest x)) = R.read p (lift x) := by
    have hh : lift (rest x) = lift x - (mean x : ℂ) • carrier := by
      funext i; simp [lift,rest_apply,carrier]
    rw [hh,map_sub,map_smul,h.kill p hp,smul_zero,sub_zero]
  rw [show 26*C = 2*(13*C) by ring]
  refine Tracks.of_real hp.le (by positivity) ?_ D hD ?_
  · intro x
    rw [← hr x]
    refine (h.upper _ hp _).trans ?_
    rw [norm_lift]
    exact mul_le_mul_of_nonneg_right (by linarith) (countNorm_nonneg _ _)
  · intro x
    obtain ⟨c,hh⟩ := he (lift x)
    rw [show D = _ from rfl,LinearMap.comp_apply,hh,map_sub,map_smul,hc0,smul_zero,sub_zero]
    cases co <;> simp [recovered,coarse_lift,extend_lift,coarse_rest]

end Sites

def siteBank (R : Readings P.X) := (unitSensor P.K).bank.pair R

theorem site_cost (R : Readings P.X) : (siteBank P R).cost s ≤ R.cost s := by
  rw [siteBank, Readings.pair_cost]
  exact mul_le_of_le_one_left (Readings.cost_nonneg _ _) (unit_cost _ P.hs.le)

theorem site_peak {R : Readings P.X} (h : R.peak B) : (siteBank P R).peak B := by
  simpa only [siteBank,one_mul] using Readings.pair_peak _ _ (unit_peak P.K) h

theorem site_obs {co : Bool} {R : Readings P.X} (h : Reads R co C) (hC : 1 ≤ C)
    (hp : Setup.Valid F s p) :
    Tracks (siteBank P R) p (104*C) (P.letter p .rest)
      (P.letter p (if co then .coarse else .rest)) := by
  have hc := zero_le_one.trans hC
  have hp1 := F.W.one_lt hp.covers
  have h1 := Tracks.of_observe hp1.le zero_le_one (unit_obs P.K p)
  have h2 := site_tracks h hC hp1
  have hu := Tracks.pair (F.W.pos hp.covers) (by positivity) (by positivity) h1 h2
  have hh := hu.post hp1.le (by positivity) P.extendSites (P.extend_norm (F.W.pos hp.covers))
  rw [show 2*(2*1*(26*C)) = 104*C by ring] at hh
  cases co <;> exact hh

theorem site_env_equation (R : Readings P.X) (p : ℝ) (x : P.Col → ℝ) :
    countNorm p ((siteBank P R).env P.signs p x) =
      countNorm p (pair ((unitSensor P.K).bank.env (fun _ => 1) p) (R.env parity p) x) := by
  rw [← Readings.pair_env, countNorm_reindex]
  simp only [one_mul]
  rfl

theorem site_env {co : Bool} {R : Readings P.X} (h : Reads R co C) (hC : 1 ≤ C)
    (hp : Setup.Valid F s p) (x : P.Col → ℝ) :
    countNorm p ((siteBank P R).env P.signs p x) ≤ C * countNorm p x := by
  rw [site_env_equation, ← one_mul C]
  exact pair_bound (F.W.pos hp.covers) zero_le_one (zero_le_one.trans hC) _ _
    (fun y => (unit_env p y).trans_le (one_mul _).symm.le) (h.upperEnv p (F.W.one_lt hp.covers)) x

theorem site_fill {co : Bool} {R : Readings P.X} (h : Reads R co C)
    (hp : Setup.Valid F s p) (c : P.K → ℝ) :
    countNorm p ((siteBank P R).env P.signs p (P.fill c)) = 0 := by
  rw [site_env_equation]
  have he : right P.K (R.env parity p) (P.fill c) = 0 := by
    funext z
    change R.env parity p (c z.1 • profile) z.2 = 0
    rw [map_smul,h.killEnv _ (F.W.one_lt hp.covers),smul_zero]
    rfl
  rw [pair,LinearMap.comp_apply,he,map_zero,countNorm_zero (F.W.pos hp.covers)]

end Extra
end SCSUpdate.Lattice
