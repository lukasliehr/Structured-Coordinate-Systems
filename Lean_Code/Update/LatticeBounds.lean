module

public import Lean_Code.Update.LatticeNorm

@[expose] public section

/-! # Tensor estimates from individual component bounds -/

noncomputable section
namespace SCSUpdate.Lattice
open Finset Sites
namespace Setup
variable {F : Scale} {s ε p H B : ℝ} (P : Setup F s ε) {r : ℕ}

abbrev numFaces (F : Scale) : ℝ := Fintype.card (Finset (Fin F.d))

lemma tensor_local {J : P.Dims → Type} [∀ i, Fintype (J i)]
    (hp : Valid F s p) (T : Finset P.Dims)
    (A : ∀ i, Op P.Col (J i)) (G : P.Dims → Op P.Grid P.Grid) (C : P.Dims → ℝ)
    (hc : ∀ i, 0 ≤ C i)
    (h : ∀ i x, P.correct T i x = x →
      countNorm p (A i (P.synth T i x)) ≤ C i * countNorm p (G i x)) (x : P.Array → ℝ) :
    countNorm p (tensor A (P.restore T (P.component T x))) ≤
      (∏ i, C i) * countNorm p (tensor G (P.component T x)) := by
  let A' (i : P.Dims) := ((A i).comp (P.synth T i)).comp (P.split T i)
  let G' (i : P.Dims) := (G i).comp (P.split T i)
  have he (i : P.Dims) (v : P.Col → ℝ) :
      countNorm p (A' i v) ≤ C i * countNorm p (G' i v) :=
    h i _ (LinearMap.congr_fun (P.correct_split T i) v)
  have hs := tensor_replace (F.W.pos hp.covers) A' G' C hc he x
  simp only [A', G', ← tensor_comp, LinearMap.comp_apply] at hs
  exact hs

lemma tensor_local_left {J : P.Dims → Type} [∀ i, Fintype (J i)]
    (hp : Valid F s p) (T : Finset P.Dims)
    (A : ∀ i, Op P.Col (J i)) (G : P.Dims → Op P.Grid P.Grid) (C : P.Dims → ℝ)
    (hc : ∀ i, 0 ≤ C i)
    (h : ∀ i x, P.correct T i x = x →
      countNorm p (A i (P.synth T i x)) ≤ C i * countNorm p (G i x)) (x : P.Input r → ℝ) :
    countNorm p (left (tensor A) (Fin r) (left (P.restore T) (Fin r)
      (left (P.component T) (Fin r) x))) ≤
      (∏ i, C i) * countNorm p (left (tensor G) (Fin r) (left (P.component T) (Fin r) x)) :=
  countNorm_prod_le (F.W.pos hp.covers) (prod_nonneg fun i _ => hc i) fun j =>
    P.tensor_local hp T A G C hc h (fun i => x (i,j))

lemma entire {J : P.Dims → Type} [∀ i, Fintype (J i)]
    (hp : Valid F s p) (σ : Fin r → ℝ) (H : ℝ)
    (A : ∀ i, Op P.Col (J i)) (C : P.Dims → ℝ) (hc : ∀ i, 0 ≤ C i)
    (h : ∀ T i x, P.correct T i x = x →
      countNorm p (A i (P.synth T i x)) ≤ C i * countNorm p (P.mag p T i x))
    (x : P.Input r → ℝ) :
    countNorm p (left (tensor A) (Fin r) x) ≤ numFaces F * (∏ i, C i) * P.W σ p H x := by
  conv_lhs => rw [← P.left_decompose x, map_sum]
  refine (countNorm_sum_le (F.W.one_lt hp.covers).le _ _).trans ?_
  refine (sum_le_card_nsmul _ _ ((∏ i, C i) * P.W σ p H x) (fun T _ => ?_)).trans_eq ?_
  · exact (P.tensor_local_left hp T A _ C hc (h T) x).trans
      (mul_le_mul_of_nonneg_left (P.mag_read p H T x) (prod_nonneg fun i _ => hc i))
  · rw [card_univ, nsmul_eq_mul, ← mul_assoc]

end Setup
end SCSUpdate.Lattice
