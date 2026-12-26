module

public import Lean_Code.Update.LatticeReadings

@[expose] public section

/-! A channel with kernel supported at zero sums the entries in each
prescribed group. Both the phased and the envelope outputs are recorded. -/

noncomputable section
open Finset
namespace SCSUpdate.Lattice
open Channels
namespace MeasureSite

variable {I G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
  {m a : ℝ} (hm : 0 < m) (ha : 0 ≤ a)
  (g : I → G) (ω : I → ℂ) (hω : ∀ i, ‖ω i‖ = 1)

abbrev spike : Channel I where
  G := G
  f z := if z = 0 then (a:ℂ) else 0
  env z := if z = 0 then a else 0
  dom z := by split <;> simp [Real.norm_of_nonneg ha]
  mass := m
  pos := hm
  a := g
  phase := ω
  unit := hω

theorem spike_peak (z : G) : (spike hm ha g ω hω).env z ≤ a := by
  change (if z = 0 then a else 0) ≤ a
  split
  · exact le_rfl
  · exact ha

theorem spike_cost {p : ℝ} (hp : 0 < p) :
    ∑ z, (spike hm ha g ω hω).env z ^ p = a ^ p := by
  change ∑ z : G, (if z = 0 then a else 0) ^ p = a ^ p
  simp [ite_pow, Real.zero_rpow hp.ne']

theorem spike_coefficient (p : ℝ) (i : I) (z : G) :
    let b := spike hm ha g ω hω
    b.mass ^ p⁻¹ • (b.phase i * b.f (z - b.a i)) =
      if g i = z then (((m ^ p⁻¹ * a : ℝ) : ℂ) * ω i) else 0 := by
  simp only [spike, Complex.real_smul, sub_eq_zero, Complex.ofReal_mul]
  by_cases h : g i = z
  · rw [ite_eq_left h, ite_eq_left h.symm]; ring
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), mul_zero, mul_zero]

theorem spike_envelope (p : ℝ) (σ : I → ℝ) (i : I) (z : G) :
    let b := spike hm ha g ω hω
    b.mass ^ p⁻¹ * (σ i * b.env (z - b.a i)) =
      if g i = z then m ^ p⁻¹ * a * σ i else 0 := by
  simp only [spike, sub_eq_zero]
  by_cases h : g i = z
  · rw [ite_eq_left h, ite_eq_left h.symm]; ring
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), mul_zero, mul_zero]

end MeasureSite
end SCSUpdate.Lattice
