module

public import Lean_Code.Update.LatticeMeasureSharp
public import Lean_Code.Update.SharpModelDyadic

@[expose] public section

/-! Composition with normalized sums over consecutive blocks. The squared
norm of the block coefficients is exactly the energy of the corresponding
averaging projection. -/

noncomputable section
open Finset
namespace SCSUpdate.SharpModel.Triples
open SCSUpdate.Lattice SCSUpdate.Lattice.MeasureSite
variable {T I J K G : Type} [Fintype T] [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]
  [Fintype G] [AddCommGroup G] [DecidableEq G]
open SCSUpdate.SharpModel.Dyadic

namespace Layout
variable {N L : ℕ}

def index (hL : 0 < L) (hd : L ∣ N) (i : Fin N) : Fin (N/L) :=
  ⟨i.val / L, (Nat.div_lt_iff_lt_mul hL).mpr (by rw [Nat.div_mul_cancel hd]; exact i.isLt)⟩

def blocks (hL : 0 < L) (hd : L ∣ N)
    (ρ : Fin (N/L) ≃ I ⊕ J) (e : I ≃ (J ⊕ K) × Bool) (loc : (J ⊕ K) ≃ G)
    (b : J → ℝ) (hb : ∀ j, b j ∈ Set.Icc (0:ℝ) 1) :
    Layout (Fin N) I J K G :=
  ⟨e,loc,ρ ∘ index hL hd,b,hb,(Real.sqrt L)⁻¹, by positivity⟩

variable (hL : 0 < L) (hd : L ∣ N) (ρ : Fin (N/L) ≃ I ⊕ J)
  (e : I ≃ (J ⊕ K) × Bool) (loc : (J ⊕ K) ≃ G) (b : J → ℝ)
  (hb : ∀ j, b j ∈ Set.Icc (0:ℝ) 1)

local notation "A" => blocks hL hd ρ e loc b hb

omit [Fintype I] [Fintype J] [Fintype K] [DecidableEq K] [Fintype G] [AddCommGroup G]
  [DecidableEq G] in
theorem blocks_apply (x : Vec N) (u : Fin (N/L)) :
    (A).totals x.ofLp (ρ u) = (Real.sqrt L)⁻¹ * ∑ i ∈ cell N L u.val, x i := by
  rw [totals]
  congr 2
  ext i
  simp only [mem_filter,mem_univ,true_and,mem_cell,blocks,Function.comp_apply,
    Equiv.apply_eq_iff_eq, Fin.ext_iff,index]

omit [Fintype I] [Fintype J] [Fintype K] [DecidableEq K] [Fintype G] [AddCommGroup G]
  [DecidableEq G] in
theorem blocks_average (x : Vec N) (i : Fin N) :
    C L x i = (Real.sqrt L)⁻¹ * (A).totals x.ofLp ((A).block i) := by
  change _ = _ * (A).totals _ (ρ (index hL hd i))
  rw [C_apply, blocks_apply, ← mul_assoc, ← sq, inv_pow, Real.sq_sqrt (by positivity)]
  rfl

omit [Fintype K] [DecidableEq K] [Fintype G] [AddCommGroup G] [DecidableEq G] in
theorem blocks_energy (x : Vec N) :
    energy ((A).totals x.ofLp) = ‖C L x‖^2 := by
  have hc (j : I ⊕ J) : (univ.filter fun i => (A).block i = j).card = L := by
    obtain ⟨u, rfl⟩ := ρ.surjective j
    have hs : (univ.filter fun i => (A).block i = ρ u) = cell N L u.val := by
      ext i
      simp only [mem_filter,mem_univ,true_and,mem_cell,blocks,Function.comp_apply,
        Equiv.apply_eq_iff_eq, Fin.ext_iff,index]
    rw [hs]
    exact cell_card hL ((Nat.mul_le_mul_right L u.isLt).trans_eq (Nat.div_mul_cancel hd))
  rw [energy, PiLp.norm_sq_eq_of_L2, ← sum_fiberwise _ (A).block]
  refine sum_congr rfl fun j _ => ?_
  have h (i) (hi : i ∈ univ.filter fun i => (A).block i = j) :
      ‖C L x i‖ ^2 = (L:ℝ)⁻¹ * (A).totals x.ofLp j ^ 2 := by
    rw [Real.norm_eq_abs,sq_abs, blocks_average hL hd ρ e loc b hb x i, (mem_filter.mp hi).2,
      mul_pow, inv_pow, Real.sq_sqrt (by positivity)]
  rw [sum_congr rfl h,sum_const,hc,nsmul_eq_mul,mul_inv_cancel_left₀ (by positivity)]

omit [Fintype K] [DecidableEq K] [Fintype G] [AddCommGroup G] [DecidableEq G] in
theorem blocks_zero (x : Vec N) (hx : ∑ i, x i = 0) : ∑ j, (A).totals x.ofLp j = 0 := by
  rw [show (∑ j, (A).totals x.ofLp j) = (A).a * ∑ j, ∑ i ∈ univ with (A).block i = j, x i from
    (mul_sum _ _ _).symm, sum_fiberwise, hx, mul_zero]

theorem blocks_estimate (hI : 2 ≤ Fintype.card I) (x : Vec N) (hx : ∑ i, x i = 0) :
    |(A).phasedEnergy x.ofLp - ‖C L x‖^2| ≤
      ((4 * Fintype.card J + 2) / (Fintype.card I : ℝ)) * ‖C L x‖^2 := by
  rw [← blocks_energy hL hd ρ e loc b hb]
  exact (A).averaged hI _ (blocks_zero hL hd ρ e loc b hb x hx)

theorem blocks_upper (x : Vec N) :
    (A).phasedEnergy x.ofLp ≤ 3 * ‖C L x‖^2 ∧ (A).envEnergy x.ofLp ≤ 3 * ‖C L x‖^2 := by
  rw [← blocks_energy hL hd ρ e loc b hb]
  exact ⟨(A).upper _, (A).upperEnv _⟩


/-- The non-aggregated measurements are the same construction at width one. -/
def direct : Layout (I ⊕ J) I J K G := ⟨e, loc, id, b, hb, 1, zero_le_one⟩

omit [Fintype K] [DecidableEq K] [Fintype G] [AddCommGroup G] [DecidableEq G] in
theorem direct_totals (x : I ⊕ J → ℝ) : (direct e loc b hb).totals x = x := by
  funext i
  simp [totals,direct]
  exact sum_eq_single_of_mem i (mem_filter.mpr ⟨mem_univ _,rfl⟩)
    (fun j hj hji => (hji (mem_filter.mp hj).2).elim)

theorem direct_estimate (hI : 2 ≤ Fintype.card I) (x : I ⊕ J → ℝ) (hx : ∑ i, x i = 0) :
    |(direct e loc b hb).phasedEnergy x - energy x| ≤
      ((4 * Fintype.card J + 2) / (Fintype.card I : ℝ)) * energy x := by
  simpa only [direct_totals] using
    (direct e loc b hb).averaged hI x (by rw [direct_totals]; exact hx)

theorem direct_upper (x : I ⊕ J → ℝ) :
    (direct e loc b hb).phasedEnergy x ≤ 3 * energy x ∧
    (direct e loc b hb).envEnergy x ≤ 3 * energy x := by
  simpa only [direct_totals] using And.intro
    ((direct e loc b hb).upper x) ((direct e loc b hb).upperEnv x)

end Layout
end SCSUpdate.SharpModel.Triples
