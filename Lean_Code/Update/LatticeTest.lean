module

public import Lean_Code.Update.LatticePhysical

@[expose] public section

/-! # The constant-label test and its guard estimates -/

noncomputable section
namespace SCSUpdate.Lattice
open Finset Sites
namespace Setup
variable {F : Scale} {s ε p H B : ℝ} (P : Setup F s ε) {r : ℕ}

def low : P.K → ℝ := fun _ => (P.k : ℝ)⁻¹
def atom : P.Col → ℝ := P.fill P.low

lemma low_norm (hp : Valid F s p) :
    countNorm p P.low = (P.k:ℝ)^(p⁻¹-1) := by
  have hk := zero_lt_one.trans_le P.k_one
  have he : P.low = (P.k:ℝ)⁻¹ • (fun _ => 1) := by funext i; simp [low]
  rw [he, countNorm_smul (F.W.pos hp.covers), countNorm_one, ZMod.card,
    Real.norm_of_nonneg (by positivity), Real.rpow_sub_one hk.ne', div_eq_mul_inv, mul_comm]

lemma M_low (hp : Valid F s p) : countNorm p (P.M p P.low) = 1 := by
  have hk := zero_lt_one.trans_le P.k_one
  have he : P.low = (P.k:ℝ)⁻¹ • (fun _ => 1) := by funext i; simp [low]
  rw [he, map_smul, M_one, smul_smul, countNorm_smul (F.W.pos hp.covers), countNorm_one,
    ZMod.card, Real.norm_of_nonneg (by positivity), mul_assoc, ← Real.rpow_add hk,
    sub_add_cancel, Real.rpow_one, inv_mul_cancel₀ hk.ne']

lemma scalar_atom : P.rawScalar P.atom = fun _ => 1 := by
  have hk := zero_lt_one.trans_le P.k_one
  funext u
  change ∑ j, P.μ (P.fill P.low) j = _
  rw [μ_fill]
  unfold low
  rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_inv_cancel₀ hk.ne']

lemma face_atom (hp : Valid F s p) (T : Finset P.Dims) (i : P.Dims) :
    countNorm p (P.letter p (P.faceWord T i) P.atom) ≤ 1 := by
  unfold faceWord
  split
  · rw [letter, LinearMap.comp_apply, P.pad_norm (F.W.pos hp.covers), marked,
      LinearMap.comp_apply, atom, μ_fill, P.M_low hp]
  · rw [letter, LinearMap.comp_apply, atom, R_fill, map_zero, countNorm_zero (F.W.pos hp.covers)]
    exact zero_le_one

lemma guard_atom (hB : F.Rules B) (hp : Valid F s p)
    (j : P.Dims) (T : Finset P.Dims) (i : P.Dims) :
    countNorm p (P.letter p (P.guardWord j T i) P.atom) ≤
      (B+2) * (if i = j then Scale.P P.n P.a p else F.T P.k p) * countNorm p P.low := by
  have hp0 := F.W.pos hp.covers
  have hb : 1 ≤ B+2 := by linarith [hB.large]
  have h₁ := P.tscale_pos p
  have h₂ := P.pscale_pos p
  have hu := countNorm_nonneg p P.low
  unfold guardWord
  split
  · next hi =>
      rw [letter, ite_eq_right hi.ne]
      exact P.D_fill hB hp P.low
  · split
    · rw [letter, LinearMap.comp_apply, P.pad_norm hp0, scaled, LinearMap.smul_apply, atom,
        μ_fill, countNorm_smul hp0, Real.norm_of_nonneg h₂.le, mul_assoc]
      exact le_mul_of_one_le_left (mul_nonneg h₂.le hu) hb
    · split
      · rw [letter, LinearMap.comp_apply, P.pad_norm hp0, traceMean, LinearMap.smul_apply, atom,
          μ_fill, countNorm_smul hp0, Real.norm_of_nonneg h₁.le, mul_assoc]
        exact le_mul_of_one_le_left (mul_nonneg h₁.le hu) hb
      · rw [letter, LinearMap.comp_apply, atom, R_fill, map_zero, countNorm_zero hp0]
        positivity

def witness (z : Fin r → ℝ) (i : P.Input r) : ℝ := (∏ j, P.atom (i.1 j)) * z i.2

lemma witness_norm (w : P.Dims → Letter) (z : Fin r → ℝ) :
    countNorm p (left (P.observe p w) (Fin r) (P.witness z)) =
      (∏ i, countNorm p (P.letter p (w i) P.atom)) * countNorm p z := by
  let v : P.Array → ℝ := fun u => ∏ i, P.atom (u i)
  have he : left (P.observe p w) (Fin r) (P.witness z) = fun j =>
      (∏ i, P.letter p (w i) P.atom (j.1 i)) * z j.2 := by
    funext j
    have hu := pure_pair (P.observe p w) (LinearMap.id : Op (Fin r) (Fin r)) v z j
    unfold v at hu
    rw [observe, tensor_pure] at hu
    exact hu
  rw [he, countNorm_pure p (fun u : P.Rows => ∏ i, P.letter p (w i) P.atom (u i)) z,
    countNorm_tensor p (fun i => P.letter p (w i) P.atom)]

lemma guard_witness (hB : F.Rules B) (hp : Valid F s p)
    (j : P.Dims) (T : Finset P.Dims) {z : Fin r → ℝ} (hz : countNorm p z = 1) :
    countNorm p (left (P.guard p j T) (Fin r) (P.witness z)) ≤ (B+2)^F.d * ε := by
  have he : ∏ i : P.Dims, (if i = j then Scale.P P.n P.a p else F.T P.k p) =
      Scale.P P.n P.a p * F.T P.k p ^ (F.d - 1) := by
    rw [← mul_prod_erase _ _ (mem_univ j), ite_eq_left rfl]
    rw [prod_congr rfl (g := fun _ => F.T P.k p)
      (fun i hi => ite_eq_right (mem_erase.mp hi).1), prod_const,
      card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin]
  rw [guard, witness_norm, hz, mul_one]
  refine (prod_le_prod₀ (fun _ _ => countNorm_nonneg _ _)
    (fun i _ => P.guard_atom hB hp j T i)).trans ?_
  rw [prod_mul_distrib, prod_mul_distrib, he, P.low_norm hp, prod_const,
    prod_const, card_univ, Fintype.card_fin, mul_assoc]
  exact mul_le_mul_of_nonneg_left (P.bounds.test p hp.covers)
    (pow_nonneg (by linarith [hB.large]) _)

lemma witness_value [NeZero r] (σ : Fin r → ℝ) (hs : ∀ i, |σ i| = 1) (p : ℝ) :
    P.u σ p (P.witness (Penalty.direction σ p)) = 1 := by
  let z := Penalty.direction σ p
  have he : P.readFinal r (P.witness z) = z := by
    funext i
    change P.effect (fun u => (∏ j, P.atom (u j)) * z i) _ = z i
    have hu : (fun u : P.Array => (∏ j, P.atom (u j)) * z i) =
        z i • (fun u => ∏ j, P.atom (u j)) := funext fun _ => mul_comm _ _
    rw [hu, map_smul, Pi.smul_apply, smul_eq_mul, effect, tensor_pure]
    simp [P.scalar_atom]
  rw [u, LinearMap.comp_apply, show Penalty.direction σ p = z from rfl, he]
  exact Penalty.dual_direction σ p hs

lemma witness_test [NeZero r] (hB : F.Rules B) (hp : Valid F s p)
    (σ : Fin r → ℝ) (hs : ∀ i, |σ i| = 1) (H : ℝ) (hc : (B+2)^F.d * ε ≤ 1) :
    ∃ x, P.u σ p x = 1 ∧ P.W σ p H x ≤ 2 := by
  let z := Penalty.direction σ p
  have hp0 := F.W.pos hp.covers
  have hz : countNorm p z = 1 := Penalty.direction_norm σ p hs hp0
  refine ⟨P.witness z, P.witness_value σ hs p, P.W_le.mpr ?_⟩
  intro row
  cases row with
  | face T =>
    rw [channelRow, face, witness_norm, hz, mul_one]
    exact (prod_le_one₀ (fun _ _ => countNorm_nonneg _ _) (fun i _ => P.face_atom hp T i)).trans
      (by norm_num)
  | guard j U => exact (P.guard_witness hB hp j U hz).trans (hc.trans (by norm_num))
  | penalty =>
    have he : pair (P.face p univ) (Penalty.penalty σ H) (P.witness z) = 0 := by
      funext i
      unfold witness
      rw [pure_pair _ _ (fun u : P.Array => ∏ j, P.atom (u j)) z]
      exact mul_eq_zero_of_right _ (congrFun (Penalty.penalty_direction σ H hs p) i.2)
    rw [channelRow, he, countNorm_zero hp0]
    norm_num

end Setup
end SCSUpdate.Lattice
