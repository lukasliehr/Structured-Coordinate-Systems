module

public import Lean_Code.Update.LatticeMeasureChannel
public import Lean_Code.Update.LatticeMeasureInverse

@[expose] public section

/-! One channel for each shift of the second plateau and each of the five
phase patterns. Every ordered pair of plateau positions occurs once. -/

noncomputable section
open Finset
namespace SCSUpdate.Lattice
open Channels
namespace MeasureSite
open SCSUpdate.SharpModel.Triples (phase phase_unit phase_sum)
variable {I J U : Type} [Fintype I] [AddCommGroup J] [Fintype J] [DecidableEq J]
  [Fintype U] [Nonempty U] {p : ℝ}

structure Chart (I J U : Type) [Fintype U] where
  e : I ≃ Input J U
  β : J → ℝ
  chi : U → ℝ
  hb : ∀ i, β i ∈ Set.Icc (0:ℝ) 1
  hc : ∀ i, |chi i| = 1
  hsum : ∑ u, chi u = 0

def address (s : J) (x : Input J U) := if x.1 = 1 then x.2.1 - s else x.2.1

def mask (b c : ℝ) (m : Fin 5) (r : Fin 3) : ℂ :=
  match m with
  | 0 => if r = 0 then phase b true else if r = 1 then phase b false else 1
  | 1 => if r = 0 then phase b false else if r = 1 then phase b true else 1
  | 2 => c
  | 3 => if r = 0 then -(c:ℂ) else c
  | 4 => if r = 1 then -(c:ℂ) else c

theorem norm_mask {b c : ℝ} (hb : b ∈ Set.Icc (0:ℝ) 1) (hc : |c| = 1)
    (m : Fin 5) (r : Fin 3) : ‖mask b c m r‖ = 1 := by
  fin_cases m <;> simp only [Fin.isValue, mask] <;> (try split_ifs) <;>
    simp [phase_unit hb, hc]

namespace Chart
variable (H : Chart I J U)

def tone (m : Fin 5) (s : J) (x : Input J U) :=
  mask (H.β (address s x)) (H.chi x.2.2) m x.1

abbrev bank : Readings I where
  K := Fin 5 × J
  ch k := spike (show 0 < (Fintype.card U : ℝ) / Fintype.card J by positivity)
    (show 0 ≤ (Fintype.card U : ℝ)⁻¹ by positivity)
    (address k.2 ∘ H.e) (H.tone k.1 k.2 ∘ H.e)
    (fun _ => norm_mask (H.hb _) (H.hc _) _ _)

def idx : Data J ≃ H.bank.Out where
  toFun q := ⟨(q.1,q.2.2-q.2.1),q.2.1⟩
  invFun z := (z.1.1,z.2,z.1.2+z.2)
  left_inv q := by simp
  right_inv z := by rcases z with ⟨⟨m,s⟩,j⟩; simp

def sign (x : I) := H.chi (H.e x).2.2

omit [Fintype I] in
theorem peak : H.bank.peak (Fintype.card U : ℝ)⁻¹ :=
  fun k z => spike_peak (show 0 < (Fintype.card U:ℝ) / Fintype.card J by positivity)
    (by positivity) (address k.2 ∘ H.e) (H.tone k.1 k.2 ∘ H.e)
    (fun _ => norm_mask (H.hb _) (H.hc _) _ _) z

omit [Fintype I] in
theorem cost_eq (hp : 0 < p) :
    H.bank.cost p = (5 : ℝ) ^ p⁻¹ * (Fintype.card U : ℝ) ^ (p⁻¹-1) := by
  have he (k : H.bank.K) : ∑ z, (H.bank.ch k).env z ^ p = ((Fintype.card U:ℝ)⁻¹)^p :=
    spike_cost (show 0 < (Fintype.card U:ℝ) / Fintype.card J by positivity)
      (by positivity) (address k.2 ∘ H.e) (H.tone k.1 k.2 ∘ H.e)
      (fun _ => norm_mask (H.hb _) (H.hc _) _ _) hp
  simp only [Readings.cost, Channels.cost, he, sum_const, card_univ, nsmul_eq_mul]
  have hc : Fintype.card H.bank.K = 5 * Fintype.card J := by
    change Fintype.card (Fin 5 × J) = _
    rw [Fintype.card_prod, Fintype.card_fin]
  rw [hc, Nat.cast_mul, Nat.cast_ofNat]
  have hj : (Fintype.card J:ℝ) ≠ 0 := by positivity
  have hu : 0 < (Fintype.card U:ℝ) := by positivity
  rw [show (5:ℝ) * (Fintype.card J:ℝ) *
      ((Fintype.card U:ℝ) / Fintype.card J * ((Fintype.card U:ℝ)⁻¹)^p) =
      5 * ((Fintype.card U:ℝ) * ((Fintype.card U:ℝ)⁻¹)^p) by field_simp,
    Real.mul_rpow (by norm_num : (0:ℝ) ≤ 5) (by positivity),
    Real.mul_rpow hu.le (by positivity), Real.rpow_rpow_inv (by positivity) hp.ne',
    Real.rpow_sub_one hu.ne', div_eq_mul_inv]

omit [Fintype I] in
theorem coeff (p : ℝ) (m : Fin 5) (i j : J) (l : I) :
    H.bank.coeff p l (H.idx (m,i,j)) =
      if address (j-i) (H.e l) = i then
        (((scale p J U * (Fintype.card U:ℝ)⁻¹ : ℝ) : ℂ) * H.tone m (j-i) (H.e l)) else 0 := by
  have hs : scale p J U = ((Fintype.card U:ℝ) / Fintype.card J) ^ p⁻¹ :=
    (Real.div_rpow (by positivity) (by positivity) _).symm
  rw [hs]
  exact spike_coefficient (show 0 < (Fintype.card U:ℝ) / Fintype.card J by positivity)
    (by positivity) (address (j-i) ∘ H.e) (H.tone m (j-i) ∘ H.e)
    (fun _ => norm_mask (H.hb _) (H.hc _) _ _) p l i

omit [Fintype I] in
theorem envelope (p : ℝ) (m : Fin 5) (i j : J) (l : I) :
    H.bank.envelope H.sign p l (H.idx (m,i,j)) =
      if address (j-i) (H.e l) = i then
        scale p J U * (Fintype.card U:ℝ)⁻¹ * H.chi (H.e l).2.2 else 0 := by
  have hs : scale p J U = ((Fintype.card U:ℝ) / Fintype.card J) ^ p⁻¹ :=
    (Real.div_rpow (by positivity) (by positivity) _).symm
  rw [hs]
  exact spike_envelope (show 0 < (Fintype.card U:ℝ) / Fintype.card J by positivity)
    (by positivity) (address (j-i) ∘ H.e) (H.tone m (j-i) ∘ H.e)
    (fun _ => norm_mask (H.hb _) (H.hc _) _ _) p H.sign l i

end Chart

def loc (i j : J) (r : Fin 3) := if r = 1 then j else i

omit [Fintype J] [DecidableEq J] [Fintype U] [Nonempty U] in
theorem address_eq (i j : J) (r : Fin 3) (k : J) (u : U) :
    address (j-i) (r,k,u) = i ↔ k = loc i j r := by
  unfold address loc
  by_cases h : r = 1
  · simp [h,sub_eq_iff_eq_add]
  · simp [h]

omit [Nonempty U] in
theorem collect (e : I ≃ Input J U) (x : I → ℂ) (i j : J) (f : Input J U → ℂ) (d : ℝ) :
    (∑ l, x l * (if address (j-i) (e l) = i then
      (((d * (Fintype.card U:ℝ)⁻¹ : ℝ) : ℂ) * f (e l)) else 0)) =
    (d:ℂ) * ∑ r : Fin 3, av (fun u => f (r,loc i j r,u) * x (e.symm (r,loc i j r,u))) := by
  rw [← e.symm.sum_comp (fun l => x l * (if address (j-i) (e l) = i then
      (((d * (Fintype.card U:ℝ)⁻¹ : ℝ) : ℂ) * f (e l)) else 0))]
  simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type, address_eq, mul_ite, mul_zero,
    ← ite_sum_zero, sum_ite_eq', mem_univ, ite_true]
  simp only [av, mul_sum, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast]
  refine sum_congr rfl fun r _ => sum_congr rfl fun u _ => ?_
  ring

end MeasureSite
end SCSUpdate.Lattice
