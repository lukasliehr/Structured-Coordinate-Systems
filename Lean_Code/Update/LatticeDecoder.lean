module

public import Lean_Code.Update.LatticeDecoderAxis

@[expose] public section

/-! Full finite decoder. First reconstruct every nonempty face from
the auxiliary data alone. Subtract their physical image, then use
punctured readings to recover the remaining component. -/
noncomputable section
set_option autoImplicit false

open Finset
namespace SCSUpdate.Lattice
namespace Decode

open Setup
variable {F : Scale} {s ε p H B C : ℝ} {r : ℕ} (P : Setup F s ε)

def Partial (σ : Fin r → ℝ) (p H K : ℝ) : Prop :=
  ∃ D : Signals P r →ₗ[ℝ] (P.Input r → ℝ),
    (∀ x, D (exactData P σ p H x) + left (returnMap P ∅) (Fin r) x = x) ∧
    ∀ t M, 0 ≤ M → (∀ i, countNorm p (t i) ≤ M) → P.W σ p H (D t) ≤ K * M

theorem partial_faces {σ : Fin r → ℝ} (hp : Valid F s p)
    (hC : 0 ≤ C) (h : ∀ T : Finset P.Dims, T.Nonempty → Slot P σ p H C T) :
    Partial P σ p H (numFaces F * C) := by
  let I := {T : Finset P.Dims // T.Nonempty}
  choose D hi hd using fun T : I => h T T.property
  refine ⟨∑ T, D T, ?_, ?_⟩
  · intro x
    rw [LinearMap.sum_apply]
    have he := sum_subtype (F := inferInstanceAs (Fintype I)) (univ.erase (∅ : Finset P.Dims))
      (p := fun T => T.Nonempty) (fun T => by simp [Finset.nonempty_iff_ne_empty])
      (fun T => left (returnMap P T) (Fin r) x)
    simp_rw [hi]
    rw [← he, sum_erase_add _ _ (mem_univ _)]
    exact P.left_decompose x
  · intro t M hM hm
    rw [LinearMap.sum_apply]
    refine (P.W_sum (F.W.one_lt hp.covers).le σ H _ _).trans ?_
    refine (sum_le_card_nsmul _ _ _ (fun T _ => hd T t M hM hm)).trans ?_
    rw [card_univ, nsmul_eq_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Fintype.card_subtype_le (fun T : Finset P.Dims => T.Nonempty))) (by positivity)

def height (F : Scale) (K : ℝ) := 1 + numFaces F * 6^F.d * K

def constant (F : Scale) (K : ℝ) :=
  1 + (K + 13^F.d * (numFaces F * 25^F.d * height F K))

theorem height_one (F : Scale) {K : ℝ} (hK : 0 ≤ K) : 1 ≤ height F K :=
  le_add_of_nonneg_right (by unfold numFaces; positivity)

theorem constant_one (F : Scale) {K : ℝ} (hK : 0 ≤ K) : 1 ≤ constant F K := by
  have hh := zero_le_one.trans (height_one F hK)
  exact le_add_of_nonneg_right (by unfold numFaces; positivity)

theorem combine {σ : Fin r → ℝ} {K : ℝ}
    (hp : Valid F s p) (hPh : P.PhysicalBound p) (hK : 0 ≤ K)
    (hpartial : Partial P σ p H K) : P.reconstructs σ p H (constant F K) := by
  obtain ⟨D,hi,hu⟩ := hpartial
  obtain ⟨L,M,hinv,hl,hm,hz⟩ := P.axis_inverse hp
  let S : Axis P p := ⟨L,M,hinv,hl,hm,hz⟩
  let R := left (returnMap P ∅) (Fin r)
  let Φ := left P.physical (Fin r)
  let A : P.RawData r →ₗ[ℝ] (P.Input r → ℝ) := D.comp (LinearMap.snd _ _ _)
  let B : P.RawData r →ₗ[ℝ] P.RawData r :=
    (LinearMap.fst _ _ _ - Φ.comp A).prod (LinearMap.snd _ _ _)
  let E := R.comp ((S.all r).comp B)
  refine ⟨A + E, ?_, ?_⟩
  · intro x y hy
    let t := exactData P σ p H x
    have hex : D t + R x = x := hi x
    have hsub : ∀ z l, z ≠ 0 → (y - Φ (D t)) (z,l) = Φ (R x) (z,l) := by
      intro z l hne
      rw [Pi.sub_apply, hy z l hne]
      have he := congrFun (Φ.map_add (D t) (R x)) (z,l)
      rw [hex, Pi.add_apply] at he
      exact sub_eq_of_eq_add' he
    change D t + R (S.all r (y - Φ (D t),t)) = _
    have he : S.all r (y - Φ (D t),t) = R x := S.all_correct σ H x _ hsub
    rw [he, show R (R x) = R x from return_empty_idem P x]
    exact hex
  · intro y t m hm' hy ht
    have hd := hu t m hm' ht
    have hh := height_one F hK
    have hu' : 0 ≤ height F K := zero_le_one.trans hh
    have hsub : countNorm p (y - Φ (D t)) ≤ height F K * m := by
      refine (countNorm_sub_le (F.W.one_lt hp.covers).le _ _).trans ?_
      refine (add_le_add hy ((hPh r σ H (D t)).trans
        (mul_le_mul_of_nonneg_left hd (by unfold numFaces; positivity)))).trans_eq ?_
      unfold height
      ring
    have hb := S.all_bound hp (y - Φ (D t)) t hsub
      (fun i => (ht i).trans (le_mul_of_one_le_left hm' hh))
    have he := (W_empty P hp σ H (S.all r (y - Φ (D t),t))).trans
      (mul_le_mul_of_nonneg_left hb (by positivity))
    rw [LinearMap.add_apply]
    refine (P.W_add (F.W.one_lt hp.covers).le σ H _ _).trans ((add_le_add hd he).trans ?_)
    unfold constant
    linarith

end Decode

open Decode in
theorem fullDecoder : FullDecoder := by
  intro F s hs
  obtain ⟨B,hB⟩ := Scale.exists_rules F
  obtain ⟨C,hC,h⟩ := pairDecode F s hs
  have hC₀ := zero_le_one.trans hC
  have hK := loss_nonneg hB hC₀
  let K := Setup.numFaces F * (8 * loss F B C)
  have hn : 0 ≤ K := by unfold K Setup.numFaces; positivity
  refine ⟨constant F K, constant_one F hn, ?_⟩
  intro ε P p hp hPh r inst σ hσ H hH _
  apply combine P hp hPh hn
  apply partial_faces P hp (by positivity)
  intro T hT
  exact slot P hB hp hσ hH hT hC₀ (fun l w hw => h P p hp T l w hw)

end SCSUpdate.Lattice
