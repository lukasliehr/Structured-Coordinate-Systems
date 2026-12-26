module

public import Lean_Code.Update.LatticeAuxEntry

@[expose] public section

/-! Pair each measurement word with the entry channel. The extra list
variable changes phases without duplicating output coordinates. -/

noncomputable section
namespace SCSUpdate.Lattice
open Finset Sites Density
namespace Extra
variable {F : Scale} {s ε p H C B : ℝ} (P : Setup F s ε)
variable {m r : ℕ} [NeZero r] (A : Fin m → SignedList r)
  (hH : 1 ≤ H) (u : Aux F.d) {V : Letter → Readings P.Col}
  (hv : ∀ l, LetterBound P l (V l) B)

abbrev combined (V : Letter → Readings P.Col) : Readings (Fin m × P.Input r) :=
  pull ((rowBank P V u).pair (entry A hH u)) (fun z => (z.2.1,z.1,z.2.2))

def rowBound (F : Scale) (B : ℝ) := 2 * B^F.d + 2 * envBound F B

theorem rowBound_ge (F : Scale) (hB : 0 ≤ B) : 2 * B^F.d ≤ rowBound F B :=
  le_add_of_nonneg_right (by have := envBound_nonneg F hB; positivity)

theorem rowBound_ge_env (F : Scale) (hB : 0 ≤ B) : 2 * envBound F B ≤ rowBound F B :=
  le_add_of_nonneg_left (by positivity)

theorem rowBound_one (F : Scale) (hB : 1 ≤ B) : 1 ≤ rowBound F B :=
  le_trans (one_le_mul_of_one_le_of_one_le one_le_two (one_le_pow₀ hB))
    (rowBound_ge F (zero_le_one.trans hB))

include hv in
theorem combined_cost (hB : 1 ≤ B) :
    (combined P A hH u V).cost s ≤ rowBound F B * H * ε := by
  have he := P.ε_pos
  have hh := zero_le_one.trans hH
  have hb := zero_le_one.trans hB
  change ((rowBank P V u).pair (entry A hH u)).cost s ≤ _
  rw [Readings.pair_cost]
  refine (mul_le_mul (row_cost P hv u hb) (entry_cost A hH u P.hs.le)
    (Readings.cost_nonneg _ _) (by positivity)).trans ?_
  have h := mul_le_mul_of_nonneg_right (rowBound_ge F hb) (mul_nonneg hh he.le)
  linarith

include hv in
theorem combined_peak (hB : 1 ≤ B) :
    (combined P A hH u V).peak (rowBound F B * H * ε) := by
  have he := P.ε_pos
  have hh := zero_le_one.trans hH
  have hb := zero_le_one.trans hB
  have h := Readings.pair_peak _ _ (row_peak P hv u hb) (entry_peak A hH u)
  have he' := mul_le_mul_of_nonneg_right (rowBound_ge F hb) (mul_nonneg hh he.le)
  exact fun k g => (h k g).trans (by linarith)

include hv in
theorem combined_obs (hB : 1 ≤ B) (hp : Setup.Valid F s p) (j : Fin m) :
    Tracks (select (combined P A hH u V) j) p (rowBound F B)
      (pair (P.observe p (major ∘ word P u)) (factor (A j).sign H u))
      (P.auxRow (A j).sign p H u) := by
  have hb := zero_le_one.trans hB
  have h := Tracks.pair (F.W.pos hp.covers) (by positivity) (by positivity)
    (row_obs P hv u hb hp) (entry_obs A hH u (F.W.one_lt hp.covers).le j)
  rw [op_eq,mul_comm (B^F.d)] at h
  exact h.mono (rowBound_ge F hb)

theorem pair_swap {I J I' J' : Type} [Fintype I] [Fintype I'] (U : Op I J) (V : Op I' J') :
    pair U V = (right J V).comp (left U I') := by
  simpa only [pair_id, LinearMap.id_comp, LinearMap.comp_id] using!
    (pair_comp (LinearMap.id : Op J J) V U (LinearMap.id : Op I' I')).symm

def arraySign (x : P.Input r) : ℝ := sign P x.1

include hv in
theorem combined_env (hB : 1 ≤ B) (he : H*ε ≤ 1) (hp : Setup.Valid F s p)
    (j : Fin m) (x : P.Input r → ℝ) :
    countNorm p ((select (combined P A hH u V) j).env (arraySign P) p x) ≤
      rowBound F B * P.W (A j).sign p H x := by
  let R := rowBank P V u
  let S := select (entry A hH u) j
  have h0 := zero_le_one.trans (mult_one hH u)
  have hb := zero_le_one.trans hB
  have h := row_env P hv u hb hp (A j).sign hH he x
  have hs : arraySign P = fun i : P.Input r => sign P i.1 * (fun _ : Fin r => (1:ℝ)) i.2 :=
    funext fun _ => (mul_one _).symm
  change countNorm p ((R.pair S).env (arraySign P) p x) ≤ _
  rw [hs, ← countNorm_reindex p (R.pairEquiv S), Readings.pair_env R S (sign P) (fun _ => 1) p x, pair_swap,
    LinearMap.comp_apply]
  refine (right_bound (F.W.pos hp.covers) (by positivity : 0 ≤ 2*mult H u) _
    (entry_env A hH u (F.W.one_lt hp.covers).le j) _).trans ?_
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (rowBound_ge_env F hb) (P.W_nonneg _ _ _ _)

end Extra
end SCSUpdate.Lattice
