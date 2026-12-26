module

public import Lean_Code.Update.LatticeReadingExtend

@[expose] public section

/-! Composition of bounded measurements and reconstruction maps on pairs
and finite tensors. The product bounds do not depend on the array sizes. -/
noncomputable section
set_option autoImplicit false

open Finset
namespace SCSUpdate.Lattice
namespace Readings

namespace ComplexOps

variable {I I' J J' H H' : Type} [Fintype I] [Fintype I'] {p C D : ℝ}

theorem pair_reverse (A : COp I J) (B : COp I' J') :
    pair A B = (right J B).comp (left A I') := by
  simpa only [pair_id, LinearMap.id_comp, LinearMap.comp_id] using!
    (pair_comp (LinearMap.id : COp J J) B A (LinearMap.id : COp I' I')).symm

theorem pair_replace [Fintype J] [Fintype J'] [Fintype H] [Fintype H']
    (hp : 0 < p) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (A : COp I J) (B : COp I' J') (A' : COp I H) (B' : COp I' H')
    (ha : ∀ x, countNorm p (A x) ≤ C * countNorm p (A' x))
    (hb : ∀ x, countNorm p (B x) ≤ D * countNorm p (B' x))
    (x : I × I' → ℂ) :
    countNorm p (pair A B x) ≤ C * D * countNorm p (pair A' B' x) := by
  have h₁ : countNorm p (pair A B x) ≤ C * countNorm p (pair A' B x) :=
    left_replace hp hC A A' ha (right I B x)
  rw [mul_assoc]
  refine h₁.trans (mul_le_mul_of_nonneg_left ?_ hC)
  rw [pair_reverse A' B, pair_reverse A' B', LinearMap.comp_apply, LinearMap.comp_apply,
    ← countNorm_reindex p (Equiv.prodComm J' H),
    ← countNorm_reindex p (Equiv.prodComm H' H) (right H B' (left A' I' x))]
  exact countNorm_prod_le hp hD fun i => hb (fun j => left A' I' x (i,j))

end ComplexOps

/-- Pair the two families. Both the reading and the decoder use the
same output permutation. -/
theorem Observe.pair {I I' J J' : Type} [Fintype I] [Fintype I'] [Fintype J] [Fintype J']
    {p C D : ℝ} {R : Readings I} {S : Readings I'} {A : Op I J} {B : Op I' J'}
    (hp : 1 ≤ p) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hR : R.Observe p C A) (hS : S.Observe p D B) :
    (R.pair S).Observe p (2*C*(2*D)) (Lattice.pair A B) := by
  have hp0 := zero_lt_one.trans_le hp
  constructor
  · intro x
    have hu := ComplexOps.pair_replace hp0 (by positivity : 0 ≤ 2*C) (by positivity : 0 ≤ 2*D)
      (R.read p) (S.read p) (extend A) (extend B)
      (hR.upper_complex hp hC) (hS.upper_complex hp hD) (lift x)
    rw [extend_pair, extend_lift, norm_lift, ← pair_read, countNorm_reindex] at hu
    exact hu
  · obtain ⟨U,hu,hUr⟩ := hR.inverse_complex
    obtain ⟨V,hv,hVs⟩ := hS.inverse_complex
    refine ⟨(ComplexOps.pair U V).comp (LinearMap.funLeft ℂ ℂ (R.pairEquiv S)), ?_, ?_⟩
    · intro y
      have hh := ComplexOps.pair_bound hp0 hC hD U V hu hv (fun z => y (R.pairEquiv S z))
      rw [countNorm_reindex] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul (by linarith) (by linarith) hD (by positivity)) (countNorm_nonneg _ _))
    · intro x
      change ComplexOps.pair U V (fun z => (R.pair S).read p (lift x) (R.pairEquiv S z)) = _
      rw [pair_read, ← LinearMap.comp_apply, ComplexOps.pair_comp, hUr, hVs, extend_pair, extend_lift]
      rfl

/-- Tensorization of the comparison and its left reconstruction. -/
theorem Observe.tensor {d : ℕ} {I J : Fin d → Type}
    [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [∀ i, Fintype (J i)]
    {p : ℝ} {C : Fin d → ℝ} {R : ∀ i, Readings (I i)} {A : ∀ i, Op (I i) (J i)}
    (hp : 1 ≤ p) (hC : ∀ i, 0 ≤ C i) (hR : ∀ i, (R i).Observe p (C i) (A i)) :
    (Readings.tensor R).Observe p (∏ i, 2 * C i) (Lattice.tensor A) := by
  classical
  have hp0 := zero_lt_one.trans_le hp
  constructor
  · intro x
    have hu := ComplexOps.tensor_replace hp0 (fun i => (R i).read p) (fun i => extend (A i))
      (fun i => 2 * C i) (fun i => mul_nonneg (by norm_num) (hC i))
      (fun i => (hR i).upper_complex hp (hC i)) (lift x)
    rw [extend_tensor, extend_lift, norm_lift, ← tensor_read, countNorm_reindex] at hu
    exact hu
  · choose U hu hUr using fun i => (hR i).inverse_complex
    refine ⟨(ComplexOps.tensor U).comp (LinearMap.funLeft ℂ ℂ (tensorEquiv R)), ?_, ?_⟩
    · intro y
      have hh := ComplexOps.tensor_bound hp0 U C hC hu (fun z => y (tensorEquiv R z))
      rw [countNorm_reindex] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right
        (prod_le_prod₀ (fun i _ => hC i) (fun i _ => by linarith [hC i])) (countNorm_nonneg _ _))
    · intro x
      change ComplexOps.tensor U (fun z => (Readings.tensor R).read p (lift x) (tensorEquiv R z)) = _
      rw [tensor_read, ← LinearMap.comp_apply, ComplexOps.tensor_comp]
      simp_rw [hUr, extend_tensor, extend_lift]
      rfl

end Readings
end SCSUpdate.Lattice
