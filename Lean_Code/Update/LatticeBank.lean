module

public import Lean_Code.Update.LatticeBankExpansion
public import Lean_Code.Update.LatticeBankInteger

@[expose] public section

/-! A single lattice with all list channels yields the required packet by
independent replication. The decoder only reads one nonzero coordinate
at a time, so it remains exact on the reference exterior data. -/
noncomputable section
set_option autoImplicit false

open Finset
open scoped ENNReal Topology
namespace SCSUpdate.Lattice
open Density Channels
open Classical

variable {r m : ℕ}

open Filter

namespace Bank
variable {P : Bank r m} {σ : Fin r → ℝ} {j : Fin m} {s p C ε B δ t : ℝ}

theorem budget (s ε C : ℝ) (r m : ℕ) (hs : 0 < s) (hε : 0 < ε) (hC : 1 ≤ C) (hr : 0 < r) :
    ∃ δ t : ℝ, 0 < δ ∧ δ < ε ∧ 0 < t ∧ δ + r * C * t ≤ ε ∧
      (1 + δ^s) ^ Fintype.card (Key r m) - 1 < min ε (t^s) := by
  let t := ε / (2 * r * C)
  have hc := zero_lt_one.trans_le hC
  have ht : 0 < t := by unfold t; positivity
  let g (x : ℝ) := (1 + x^s) ^ Fintype.card (Key r m) - 1
  have hg : Continuous g := by
    exact (continuous_const.add (Real.continuous_rpow_const hs.le)).pow _
      |>.sub continuous_const
  have hz : g 0 = 0 := by simp [g, Real.zero_rpow hs.ne']
  have hu : ∀ᶠ x in 𝓝[>] (0:ℝ), g x < min ε (t^s) :=
    (hg.continuousWithinAt).eventually (gt_mem_nhds (by rw [hz]; positivity))
  have hpos : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
  have hlt : ∀ᶠ x in 𝓝[>] (0:ℝ), x < ε / 2 :=
    (eventually_lt_nhds (half_pos hε)).filter_mono nhdsWithin_le_nhds
  obtain ⟨δ,hδ,hl,hb⟩ := (hpos.and (hlt.and hu)).exists
  have he : (r:ℝ) * C * t = ε/2 := by unfold t; field_simp
  exact ⟨δ,t,hδ,hl.trans (half_lt_self hε),ht,by linarith,hb⟩

namespace Model

variable (M : P.Model σ j p C δ B)

theorem obs_bound (x : Fin P.n → ℝ) :
    countNorm p (P.obs j x) ≤ C * M.W x :=
  (le_add_of_nonneg_right (show 0 ≤ Channels.dataNorm P.ch p (P.extras p j x) by
    unfold Channels.dataNorm; positivity)).trans (M.upper x)

theorem error_bound (hs : 0 < s) (hsp : s ≤ p) (hp : 1 ≤ p) (ht : 0 ≤ t)
    (htail : (1 + countNorm s P.off ^ s) ^ Fintype.card (Key r m) - 1 ≤ t^s)
    (hε : δ + r * C * t ≤ ε) (x : Fin P.n → ℝ) :
    ∑ l, countNorm p (P.remainder j x ((M.u x * (r : ℝ)^(-(1/p))) • σ) l) ≤ ε * M.W x := by
  let d := M.u x * (r : ℝ)^(-(1/p))
  calc
    _ ≤ ∑ l, (|P.obs j x (l,0) - d * σ l| + C * M.W x * t) := by
      refine sum_le_sum fun l _ => (P.remainder_norm j x (d • σ) l hp).trans ?_
      refine add_le_add le_rfl ?_
      exact (mul_le_mul_of_nonneg_left (P.tail_le _ hs hsp
        (Fintype.card_subtype_le _) ht htail) (countNorm_nonneg _ _)).trans
        (mul_le_mul_of_nonneg_right (M.obs_bound x) ht)
    _ ≤ δ * M.W x + r * (C * M.W x * t) := by
      rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact add_le_add (M.center x) le_rfl
    _ = (δ + r * C * t) * M.W x := by ring
    _ ≤ ε * M.W x := mul_le_mul_of_nonneg_right hε (M.nonneg x)

def packetModel {f : P.Grid → ℝ} (h : P.Placement f)
    (hs : 0 < s) (hsp : s ≤ p) (hp : 1 ≤ p) (hC : 1 ≤ C) (ht : 0 ≤ t)
    (htail : (1 + countNorm s P.off ^ s) ^ Fintype.card (Key r m) - 1 ≤ t^s)
    (hε : δ + r * C * t ≤ ε) : h.packet.Model σ j p C ε B where
  W := M.W
  u := M.u
  Y := P.exterior j
  D := M.D.comp ((P.readAxes j).prodMap LinearMap.id)
  nonneg := M.nonneg
  cuts := M.cuts
  coords := M.coords
  functional := M.functional
  test := M.test
  upper x := (add_le_add (P.exterior_norm j (hs.trans_le hsp) x) le_rfl).trans (M.upper x)
  inverse x := M.inverse x (P.readAxes j (P.exterior j x)) (P.read_exterior j x)
  read y t := (M.read (P.readAxes j y) t).trans
    (mul_le_mul_of_nonneg_left (add_le_add (P.read_norm j (hs.trans_le hsp) y) le_rfl)
      (zero_le_one.trans hC))
  expansion x :=
    ⟨P.remainder j x ((M.u x * (r : ℝ)^(-(1/p))) • σ),
      M.error_bound hs hsp hp ht htail hε x, fun _ _ _ T => Bank.expansion h j x σ _ T⟩

end Model
end Bank

/-- Multi-list replication, embedding and all required packet estimates. -/
theorem discrete_of_banks : SingleDensity → DiscreteDensity := by
  intro H s p₀ hs hsp hp₀
  obtain ⟨d,hd,h⟩ := H s p₀ hs hsp hp₀
  refine ⟨d,hd,fun J hJ hcomp hinterval hrange hnear => ?_⟩
  obtain ⟨C,hC,h'⟩ := h J hJ hcomp hinterval hrange hnear
  refine ⟨C,hC,fun r m hr hm lists ε hε => ?_⟩
  have hs₀ := zero_lt_one.trans hs
  obtain ⟨δ,t,hδ,hδε,ht,hsmall,htail⟩ := Bank.budget s ε C r m hs₀ hε hC hr
  obtain ⟨P,B,hB,ha,hcost,henv,hmodels⟩ := h' r m hr hm lists δ hδ
  obtain ⟨f,hf⟩ := P.placement
  have hpow : (1 + countNorm s P.off ^ s) ^ Fintype.card (Bank.Key r m) - 1 <
      min ε (t^s) := by
    apply lt_of_le_of_lt _ htail
    have hu := Real.rpow_le_rpow (countNorm_nonneg _ _) ha hs₀.le
    exact sub_le_sub (pow_le_pow_left₀ (add_nonneg zero_le_one
      (Real.rpow_nonneg (countNorm_nonneg _ _) _)) (add_le_add le_rfl hu) _) le_rfl
  obtain ⟨he,hpow'⟩ := lt_min_iff.mp hpow
  refine ⟨hf.packet, B, hB, ?_, hcost.trans hδε, fun k g => (henv k g).trans hδε.le, ?_⟩
  · rw [P.coeff_cost hs₀ hf]
    exact he
  · intro p hp j
    have hsp' := (hrange hp).1
    obtain ⟨M⟩ := hmodels p hp j
    exact ⟨M.packetModel hf hs₀ hsp'.le (hs.trans hsp').le hC ht.le hpow'.le hsmall⟩

end SCSUpdate.Lattice
