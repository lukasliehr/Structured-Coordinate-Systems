module

public import Lean_Code.Update.LatticeAuxStack

@[expose] public section

/-! All auxiliary measurements on one bank, with a common constant
independent of the number and length of the signed lists. -/

noncomputable section
namespace SCSUpdate.Lattice
open Finset Sites Density
namespace Extra
variable {F : Scale} {s ε p H C B : ℝ} (P : Setup F s ε)
variable {r m : ℕ} [NeZero r]

def totalBound (F : Scale) (B : ℝ) :=
  rowBound F B + 2 * Fintype.card (Aux F.d) * rowBound F B

theorem total_ge (F : Scale) (hB : 1 ≤ B) : rowBound F B ≤ totalBound F B :=
  le_add_of_nonneg_right (by have := rowBound_one F hB; positivity)

theorem stack_upper (A : Fin m → SignedList r) (hH : 1 ≤ H) (he : H*ε ≤ 1)
    {V : Letter → Readings P.Col} (hv : ∀ l, LetterBound P l (V l) B)
    (hB : 1 ≤ B) (hp : Setup.Valid F s p) (j : Fin m) (x : P.Input r → ℝ) :
    let R := Readings.stack (fun u => combined P A hH u V)
    Channels.dataNorm R.ch p (P.reading R p j x) ≤ totalBound F B * P.W (A j).sign p H x := by
  let R (u : Aux F.d) := combined P A hH u V
  let U := Readings.stack R
  let S (u : Aux F.d) := select (R u) j
  let M := rowBound F B * P.W (A j).sign p H x
  have hb := zero_le_one.trans (rowBound_one F hB)
  have hn := P.W_nonneg (A j).sign p H x
  have hm : 0 ≤ M := mul_nonneg hb hn
  have hp1 := F.W.one_lt hp.covers
  have hp0 := F.W.pos hp.covers
  have h1 (u) : countNorm p ((S u).read p (Readings.lift x)) ≤ M :=
    ((combined_obs P A hH u hv hB hp j).real_upper x).trans
      (mul_le_mul_of_nonneg_left (major_bound P u p H (A j).sign x) hb)
  have h2 (u) : countNorm p ((S u).env (arraySign P) p x) ≤ M :=
    combined_env P A hH u hv hB he hp j x
  have hu : countNorm p (first U (P.reading U p j x)) ≤ Fintype.card (Aux F.d) * M := by
    rw [first_reading]
    change countNorm p ((Readings.stack S).read p (Readings.lift x)) ≤ _
    rw [Readings.stack_read_norm _ hp0]
    exact card_estimate hp1.le _ (fun _ => countNorm_nonneg _ _) hm h1
  have hv : countNorm p (second U (P.reading U p j x)) ≤ Fintype.card (Aux F.d) * M := by
    rw [second_reading]
    change countNorm p ((Readings.stack S).env (arraySign P) p x) ≤ _
    rw [Readings.stack_env_norm _ _ hp0]
    exact card_estimate hp1.le _ (fun _ => countNorm_nonneg _ _) hm h2
  refine (data_le U hp1.le _).trans ((add_le_add hu hv).trans ?_)
  unfold totalBound M
  linarith [mul_nonneg hb hn]

theorem stack_decodes (A : Fin m → SignedList r) (hH : 1 ≤ H)
    {V : Letter → Readings P.Col} (hv : ∀ l, LetterBound P l (V l) B)
    (hB : 1 ≤ B) (hp : Setup.Valid F s p) (j : Fin m) (u : Aux F.d) :
    let R := Readings.stack (fun u => combined P A hH u V)
    ∃ D : Channels.Data R.ch →ₗ[ℝ] (P.Output r → ℝ),
      (∀ y, countNorm p (D y) ≤ totalBound F B * Channels.dataNorm R.ch p y) ∧
      ∀ x, D (P.reading R p j x) = P.auxRow (A j).sign p H u x := by
  let R (u : Aux F.d) := combined P A hH u V
  obtain ⟨D,hD,h⟩ := (combined_obs P A hH u hv hB hp j).inverse
  let G := (toReal (P.Output r)).comp ((D.restrictScalars ℝ).comp (get R u))
  refine ⟨G, fun y => ?_, fun x => ?_⟩
  · have hp0 := F.W.pos hp.covers
    refine (toReal_le hp0 (D (get R u y))).trans ((hD _).trans ?_)
    exact mul_le_mul (total_ge F hB) (get_le _ hp0 _ _) (countNorm_nonneg _ _)
      ((zero_le_one.trans (rowBound_one F hB)).trans (total_ge F hB))
  · change toReal _ (D (get R u (P.reading (Readings.stack R) p j x))) = _
    rw [get_reading]
    have hh := LinearMap.congr_fun h (Readings.lift x)
    rw [LinearMap.comp_apply, Readings.extend_lift] at hh
    rw [hh]
    rfl

end Extra

open Extra in
theorem auxiliary : Auxiliary := by
  intro F s hs
  obtain ⟨B,hB,h⟩ := dictionaries (F := F) hs
  have hr := rowBound_one F hB
  refine ⟨totalBound F B, hr.trans (total_ge F hB), ?_⟩
  intro ε P r m _ _ A H hH he
  obtain ⟨V,hv⟩ := h P
  let R (u : Aux F.d) := combined P A hH u V
  have hε := P.ε_pos
  have h0 := zero_le_one.trans hr
  have hh := zero_le_one.trans hH
  refine ⟨Readings.stack R, ?_, ?_, fun hp j => ?_⟩
  · rw [Readings.stack_cost _ (zero_lt_one.trans hs)]
    refine (card_estimate hs.le _ (fun _ => Readings.cost_nonneg _ _) (by positivity)
      (fun u => combined_cost P A hH u hv hB)).trans ?_
    have hcard : 0 ≤ (Fintype.card (Aux F.d):ℝ) := by positivity
    have hu : Fintype.card (Aux F.d) * rowBound F B ≤ totalBound F B := by
      unfold totalBound
      linarith [mul_nonneg hcard h0]
    exact le_trans (le_of_eq (by ring) : _ ≤ (Fintype.card (Aux F.d) * rowBound F B) * H * ε)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu hh) hε.le)
  · apply Readings.stack_peak
    intro u k g
    exact (combined_peak P A hH u hv hB k g).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (total_ge F hB) hh) hε.le)
  · exact ⟨stack_upper P A hH he hv hB hp j, stack_decodes P A hH hv hB hp j⟩

end SCSUpdate.Lattice
