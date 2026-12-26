module

public import Lean_Code.Update.LatticeDecoderLift

@[expose] public section

/-! Reconstruction of nonempty faces. Only the full face requires the
extra penalized measurement. There the unpenalized map recovers the part
parallel to the prescribed signs, and the H-scaled map recovers its
complement. -/
noncomputable section
set_option autoImplicit false

open Finset
namespace SCSUpdate.Lattice
namespace Decode

open Setup
variable {F : Scale} {s ε p H B C : ℝ} {r : ℕ} (P : Setup F s ε)

abbrev Signals (r : ℕ) := Aux F.d → P.Output r → ℝ

def exactData (σ : Fin r → ℝ) (p H : ℝ) (x : P.Input r → ℝ) : Signals P r :=
  fun i => P.auxRow σ p H i x

def Slot (σ : Fin r → ℝ) (p H K : ℝ) (T : Finset P.Dims) : Prop :=
  ∃ D : Signals P r →ₗ[ℝ] (P.Input r → ℝ),
    (∀ x, D (exactData P σ p H x) = left (returnMap P T) (Fin r) x) ∧
    ∀ t M, 0 ≤ M → (∀ i, countNorm p (t i) ≤ M) → P.W σ p H (D t) ≤ K * M

variable {K : ℝ} {σ : Fin r → ℝ} {T : Finset P.Dims} {l : P.Dims}

theorem multi_slot (hp : Valid F s p) (hK : 0 ≤ K) (hT : T.Nonempty)
    (ht : T ≠ univ) (h : Multi P r p 1 K T l) (σ : Fin r → ℝ) (H : ℝ) :
    Slot P σ p H (8*K) T := by
  obtain ⟨D,hi,hf,hg,hz⟩ := h
  let i : Aux F.d := .inl ⟨T,hT⟩
  let j : Aux F.d := .inr (.inl (l,T))
  refine ⟨D.comp ((LinearMap.proj i).prod (LinearMap.proj j)), ?_, ?_⟩
  · intro x
    have hu := hi x
    rw [one_smul] at hu
    exact hu
  · intro t M hM hm
    have htwo : K * (countNorm p (t i) + countNorm p (t j)) ≤ 8*K * M :=
      (mul_le_mul_of_nonneg_left (add_le_add (hm i) (hm j)) hK).trans (by nlinarith)
    refine W_noPenalty P σ H (F.W.pos hp.covers) (by positivity)
      (x := D (t i, t j)) ⟨?_,?_⟩ (hz ht _ _)
    · intro U
      exact (one_mul _).symm.trans_le ((hf _ _ U).trans htwo)
    · exact fun q U => (hg _ _ q U).trans htwo

theorem penalty_exact (σ : Fin r → ℝ) (p H : ℝ) (x : P.Input r → ℝ) :
    pair (P.face p univ) (Penalty.penalty σ H) x =
      H • left (P.face p univ) (Fin r) (right P.Array (Penalty.perp σ) x) := by
  change left (P.face p univ) _ (H • right P.Array (Penalty.perp σ) x) = _
  rw [map_smul]

theorem sum_axial (σ : Fin r → ℝ) (x : P.Input r → ℝ) :
    right P.Array (Penalty.along σ) x + right P.Array (Penalty.perp σ) x = x := by
  funext j
  simp [right_apply, Penalty.perp]

theorem full_slot [NeZero r] (hs : ∀ i, |σ i| = 1) (hH : 1 ≤ H)
    (hp : Valid F s p) (hK : 0 ≤ K)
    (h : Multi P r p 1 K univ l) (h' : Multi P r p H K univ l) :
    Slot P σ p H (8*K) univ := by
  obtain ⟨D,hi,hf,hg,_⟩ := h
  obtain ⟨E,hi',hf',hg',_⟩ := h'
  let i : Aux F.d := .inl ⟨univ,univ_nonempty⟩
  let j : Aux F.d := .inr (.inl (l,univ))
  let q : Aux F.d := .inr (.inr (.inl ()))
  let R := right P.Rows (Penalty.perp σ)
  let L : Signals P r →ₗ[ℝ] (P.Input r → ℝ) :=
    (right P.Array (Penalty.along σ)).comp
      (D.comp ((LinearMap.proj i).prod (LinearMap.proj j)))
  let L' : Signals P r →ₗ[ℝ] (P.Input r → ℝ) :=
    E.comp ((LinearMap.proj q).prod (R.comp (LinearMap.proj j)))
  refine ⟨L + L', ?_, ?_⟩
  · intro x
    have hu := hi x
    rw [one_smul] at hu
    have hv := hi' (right P.Array (Penalty.perp σ) x)
    rw [← penalty_exact, left_right, left_right] at hv
    let t := exactData P σ p H x
    have hl : L t = right P.Array (Penalty.along σ) (left (returnMap P univ) (Fin r) x) :=
      congrArg (right P.Array (Penalty.along σ)) hu
    have hl' : L' t = right P.Array (Penalty.perp σ) (left (returnMap P univ) (Fin r) x) := hv
    change L t + L' t = _
    rw [hl, hl', sum_axial]

  · intro t M hM hm
    have hp' := F.W.one_lt hp.covers
    have hl : P.W σ p H (L t) ≤ 2*K*M := by
      have hh : K * (countNorm p (t i) + countNorm p (t j)) ≤ 2*K*M :=
        (mul_le_mul_of_nonneg_left (add_le_add (hm i) (hm j)) hK).trans_eq (by ring)
      refine W_along P hs H hp' (by positivity) (x := D (t i,t j)) ⟨?_,?_⟩
      · intro U
        exact (one_mul _).symm.trans_le ((hf _ _ U).trans hh)
      · exact fun j U => (hg _ _ j U).trans hh
    have hr : countNorm p (R (t j)) ≤ 2*M :=
      (right_bound (F.W.pos hp.covers) (by norm_num : (0:ℝ) ≤ 2)
        _ (Penalty.perp_bound σ p hs hp') _).trans (mul_le_mul_of_nonneg_left (hm j) (by norm_num))
    have hl' : P.W σ p H (L' t) ≤ 2*(3*K*M) := by
      have hh : K * (countNorm p (t q) + countNorm p (R (t j))) ≤ 3*K*M :=
        (mul_le_mul_of_nonneg_left (add_le_add (hm q) hr) hK).trans_eq (by ring)
      exact W_penalty P hs hH hp' (by positivity) (x := E (t q,R (t j)))
        (fun U => (hf' _ _ U).trans hh) (fun j U => (hg' _ _ j U).trans hh)
    rw [LinearMap.add_apply]
    exact (P.W_add hp'.le σ H _ _).trans ((add_le_add hl hl').trans_eq (by ring))

theorem slot [NeZero r] (hB : F.Rules B) (hp : Valid F s p)
    (hs : ∀ i, |σ i| = 1) (hH : 1 ≤ H) (hT : T.Nonempty) (hC : 0 ≤ C)
    (h : ∀ l (w : ℝ), 0 < w → Pairing.Packed (w • tensor (P.mag p T))
      (tensor (P.guardMag p T l)) p C) :
    Slot P σ p H (8 * loss F B C) T := by
  let l := T.min' hT
  have hl : First (F := F) T l := ⟨min'_mem _ _,fun i hi => min'_le _ _ hi⟩
  have hn := loss_nonneg hB hC
  have hd (w : ℝ) (hw : 0 < w) : Multi P r p w (loss F B C) T l :=
    multiple P (F.W.one_lt hp.covers).le hn hw.le (rebuild P hB hp hl hw hC (h l w hw))
  by_cases ht : T = univ
  · subst T
    exact full_slot P hs hH hp hn (hd 1 one_pos) (hd H (zero_lt_one.trans_le hH))
  · exact multi_slot P hp hn hT ht (hd 1 one_pos) σ H

end Decode
end SCSUpdate.Lattice
