module

public import Lean_Code.Update.LatticeMeasureSignal

@[expose] public section

/-! The two site readings. The coarse reading keeps the averages on each
block. The fine reading couples pair averages to parity differences,
recovering each individual entry up to the same profile ambiguity. -/

noncomputable section
open Finset
namespace SCSUpdate.Lattice
open Channels
namespace MeasureSite
open SCSUpdate.SharpModel.Triples (phase phase_unit phase_sum)
variable {I J U : Type} [Fintype I] [AddCommGroup J] [Fintype J] [DecidableEq J]
  [Fintype U] [Nonempty U] {p : ℝ}

namespace Chart
variable (H : Chart I J U)

def transfer (co : Bool) (p : ℝ) : COp H.bank.Out I :=
  (LinearMap.funLeft ℂ ℂ H.e).comp
    ((inverse H.β H.chi co p).comp (LinearMap.funLeft ℂ ℂ H.idx))

theorem transfer_bound (co : Bool) (hp : 1 ≤ p) (y : H.bank.Out → ℂ) :
    countNorm p (H.transfer co p y) ≤ 18 * countNorm p y := by
  change countNorm p (fun i => inverse H.β H.chi co p (y ∘ H.idx) (H.e i)) ≤ _
  rw [countNorm_reindex p H.e, ← countNorm_reindex p H.idx y]
  exact inverse_bound hp H.hb H.hc co _

theorem transfer_read (co : Bool) (p : ℝ) (x : I → ℂ) :
    ∃ c : ℂ, ∀ i, H.transfer co p (H.bank.read p x) i =
      recovered H.chi co (x ∘ H.e.symm) (H.e i) - c * (H.vector i : ℂ) := by
  obtain ⟨c,hc⟩ := inverse_mix p H.hb H.chi co (x ∘ H.e.symm)
  refine ⟨c,fun i => ?_⟩
  change inverse H.β H.chi co p (fun q => H.bank.read p x (H.idx q)) (H.e i) = _
  rw [H.read_eq]
  exact hc _

omit [Fintype I] in
theorem cost_bound (hp : 1 < p) :
    H.bank.cost p ≤ 18 * (Fintype.card U : ℝ) ^ (p⁻¹-1) := by
  rw [H.cost_eq (zero_lt_one.trans hp)]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 5)
    (inv_le_one_of_one_le₀ hp.le)).trans (by norm_num)

end Chart

end MeasureSite

namespace Sites
open MeasureSite

variable {n a : ℕ} [NeZero n] [NeZero a]

def bit (z : ZMod 2) : ℝ := (-1:ℝ)^z.val

theorem bit_unit (z : ZMod 2) : |bit z| = 1 := by simp [bit, abs_pow]

theorem bit_sum : ∑ z : ZMod 2, bit z = 0 := by
  change (∑ z : Fin 2, (-1:ℝ)^z.val) = 0
  rw [Fin.sum_univ_two]
  norm_num

omit [NeZero a] in
theorem plateau_range (q : ZMod 2 × ZMod n) : plateau n (2,q) ∈ Set.Icc (0:ℝ) 1 :=
  profile_range (((2,q), (0,0)) : Site n 1)

def coarseChart (n a : ℕ) [NeZero n] [NeZero a] :
    Chart (Site n a) (ZMod 2 × ZMod n) (Within a) where
  e := Equiv.prodAssoc _ _ _
  β q := plateau n (2,q)
  chi u := bit u.2
  hb := plateau_range
  hc _ := bit_unit _
  hsum := by simp [Fintype.sum_prod_type,bit_sum]

def fineChart (n a : ℕ) [NeZero n] [NeZero a] :
    Chart (Site n a) ((ZMod 2 × ZMod n) × ZMod a) (ZMod 2) where
  e := {
    toFun x := (x.1.1,(x.1.2,x.2.1),x.2.2)
    invFun y := ((y.1,y.2.1.1),y.2.1.2,y.2.2)
    left_inv _ := rfl
    right_inv _ := rfl }
  β q := plateau n (2,q.1)
  chi := bit
  hb _ := plateau_range _
  hc := bit_unit
  hsum := bit_sum

theorem coarse_profile : (coarseChart n a).vector = profile := by
  funext x
  change (if x.1.1 = 2 then plateau n (2,x.1.2) else 1) = _
  simp [plateau,profile]

theorem fine_profile : (fineChart n a).vector = profile := by
  funext x
  change (if x.1.1 = 2 then plateau n (2,x.1.2) else 1) = _
  simp [plateau,profile]

theorem pair_formula (v : ZMod 2 → ℂ) (z : ZMod 2) :
    av v + (bit z : ℂ) * av (fun u => (bit u : ℂ) * v u) = v z := by
  have hs (f : ZMod 2 → ℂ) : ∑ u, f u = f 0 + f 1 := Fin.sum_univ_two f
  have he : z = 0 ∨ z = 1 := by revert z; decide
  have h0 : bit 0 = 1 := by norm_num [bit]
  have h1 : bit 1 = -1 := by change (-1:ℝ)^(1:ℕ) = _; rw [pow_one]
  rcases he with rfl | rfl <;> simp only [av, ZMod.card, hs, h0, h1] <;> push_cast <;> ring

variable {J U : Type} [AddCommGroup J] [Fintype J] [DecidableEq J] [Fintype U] [Nonempty U]

theorem combined {co : Bool}
    (H : Chart (Site n a) J U) (hs : H.sign = parity) (hv : H.vector = profile)
    (hrec : ∀ (x : Site n a → ℂ) t,
      recovered H.chi co (x ∘ H.e.symm) (H.e t) = (if co then coarse x else x) t) :
    Reads H.bank co 18 := by
  refine ⟨fun p hp x => (H.upper hp.le x).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (countNorm_nonneg _ _)), ?_, ?_, ?_, ?_⟩
  · intro p hp x
    rw [← hs]
    exact (H.upperEnv hp.le x).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (countNorm_nonneg _ _))
  · intro p _
    change H.bank.read p (lift profile) = _
    rw [← hv, H.kill]
  · intro p _
    rw [← hs, ← hv, H.killEnv]
  · intro p hp
    refine ⟨H.transfer co p, H.transfer_bound co hp.le, fun x => ?_⟩
    obtain ⟨c,hc⟩ := H.transfer_read co p x
    refine ⟨c,funext fun i => ?_⟩
    rw [hc,hrec,hv]
    rfl

theorem siteReadings : SiteReadings := by
  refine ⟨18, by norm_num, fun n a _ _ =>
    ⟨(fineChart n a).bank, (coarseChart n a).bank,
      combined (fineChart n a) rfl fine_profile ?_,
      combined (coarseChart n a) rfl coarse_profile ?_, ?_, ?_, ?_⟩⟩
  · intro x t
    exact pair_formula (fun u => x (t.1,t.2.1,u)) t.2.2
  · intro x t
    change coarse x t + (0:ℂ) * _ = coarse x t
    rw [zero_mul,add_zero]
  · intro k z
    refine ((fineChart n a).peak k z).trans ?_
    norm_num [ZMod.card]
  · intro k z
    refine ((coarseChart n a).peak k z).trans ?_
    simp only [Within,Fintype.card_prod,ZMod.card,width,Nat.cast_mul,Nat.cast_ofNat]
    rw [← one_div]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  · intro p hp
    constructor
    · refine ((fineChart n a).cost_bound hp).trans ?_
      rw [ZMod.card, Nat.cast_ofNat]
      exact mul_le_of_le_one_right (by norm_num)
        (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
          (sub_nonpos.mpr (inv_le_one_of_one_le₀ hp.le)))
    · simpa only [Within, Fintype.card_prod, ZMod.card, width] using
        (coarseChart n a).cost_bound hp

end Sites
end SCSUpdate.Lattice
