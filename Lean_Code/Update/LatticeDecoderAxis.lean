module

public import Lean_Code.Update.LatticeDecoderSlots

@[expose] public section

/-! Reconstruction of the zero-mean component from punctured physical
readings and the coarse rows. Expand the tensor product of the axis
identity. A term with a coarse factor uses a single measured coarse row.
The other term is insensitive to the value at the origin. -/
noncomputable section
set_option autoImplicit false

open Finset
namespace SCSUpdate.Lattice
namespace Decode

open Setup
variable {F : Scale} {s ε p H B C : ℝ} {r : ℕ} (P : Setup F s ε)

structure Axis (p : ℝ) where
  L : Op P.Arms P.Col
  M : Op P.Col P.Col
  inv : ∀ x, L (P.Q x) + M (P.Cavg x) = x
  lbound : ∀ x, countNorm p (L x) ≤ 6 * countNorm p x
  mbound : ∀ x, countNorm p (M x) ≤ 6 * countNorm p x
  origin : L (Pi.single 0 1) = 0

namespace Axis
variable {P} (S : Axis P p)

def piece (T : Finset P.Dims) (i : P.Dims) : Op P.Col P.Col :=
  if i ∈ T then S.M.comp P.Cavg else S.L.comp P.Q

def access (T : Finset P.Dims) (l i : P.Dims) : Op P.Grid P.Col :=
  (if i = l then S.M else S.piece T i).comp P.restrictSites

theorem piece_eq (T : Finset P.Dims) (i : P.Dims) (hi : i ∈ T) (x : P.Col → ℝ) :
    S.piece T i x = x - S.L (P.Q x) := by
  rw [piece, ite_eq_left hi, LinearMap.comp_apply, eq_sub_iff_add_eq, add_comm, S.inv]

theorem piece_bound (hp : Valid F s p) (T : Finset P.Dims) (i : P.Dims) (x : P.Col → ℝ) :
    countNorm p (S.piece T i x) ≤ 25 * countNorm p x := by
  have hh := (S.lbound (P.Q x)).trans
    (mul_le_mul_of_nonneg_left (P.Q_norm hp x) (by norm_num))
  by_cases hi : i ∈ T
  · rw [piece_eq S T i hi]
    refine (countNorm_sub_le (F.W.one_lt hp.covers).le _ _).trans ?_
    linarith
  · rw [piece, ite_eq_right hi, LinearMap.comp_apply]
    linarith [countNorm_nonneg p x]

theorem access_bound (hp : Valid F s p) (T : Finset P.Dims) (l i : P.Dims) (x : P.Grid → ℝ) :
    countNorm p (S.access T l i x) ≤ 25 * countNorm p x := by
  rw [access, LinearMap.comp_apply]
  have hr := P.restrict_norm (F.W.pos hp.covers) x
  split
  · linarith [S.mbound (P.restrictSites x), countNorm_nonneg p x]
  · linarith [S.piece_bound hp T i (P.restrictSites x)]

theorem terms :
    ∑ T, tensor (S.piece T) = LinearMap.id := by
  have he : S.M.comp P.Cavg + S.L.comp P.Q = LinearMap.id :=
    LinearMap.ext fun x => (add_comm _ _).trans (S.inv x)
  unfold piece
  rw [← tensor_add (fun _ : P.Dims => S.M.comp P.Cavg) (fun _ => S.L.comp P.Q)]
  simp only [he,tensor_id]

theorem access_coarse {T : Finset P.Dims} {l : P.Dims} (hl : l ∈ T) :
    (tensor (S.access T l)).comp (P.coarseObs p l) =
      (tensor (S.piece T)).comp (returnMap P ∅) := by
  rw [coarseObs, observe, tensor_comp, return_eq, tensor_comp]
  congr 1
  funext i
  simp only [notMem_empty, ite_false]
  apply LinearMap.ext
  intro x
  by_cases hie : i = l
  · subst i
    simp only [access, ite_true, coarseWord, letter, LinearMap.comp_apply, restrict_extend,
      piece, hl]
    rfl
  · simp only [access, hie, ite_false, coarseWord, letter, LinearMap.comp_apply, restrict_extend]

theorem empty_physical :
    (tensor (fun _ : P.Dims => S.L)).comp P.physical = tensor (S.piece ∅) := by
  unfold piece physical
  simp only [tensor_comp, notMem_empty, ite_false]

theorem punctured {x y : P.Physical → ℝ} (h : ∀ z, z ≠ 0 → y z = x z) :
    tensor (fun _ : P.Dims => S.L) y = tensor (fun _ : P.Dims => S.L) x := by
  funext t
  rw [tensor_apply, tensor_apply]
  refine sum_congr rfl fun z _ => ?_
  by_cases hz : z = 0
  · subst z
    have hu : ∏ i : P.Dims, S.L (Pi.single (0 : P.Arms) 1) (t i) = 0 :=
      prod_eq_zero (mem_univ (⟨0,F.hd⟩ : P.Dims)) (by rw [S.origin, Pi.zero_apply])
    simp only [Pi.zero_apply, hu, zero_mul]
  · rw [h _ hz]

def pieceMap (r : ℕ) (T : Finset P.Dims) : P.RawData r →ₗ[ℝ] (P.Input r → ℝ) :=
  if h : T.Nonempty then
    (left (tensor (S.access T (T.min' h))) (Fin r)).comp
      ((LinearMap.proj (.inr (.inr (.inr (T.min' h))))).comp (LinearMap.snd _ _ _))
  else
    (left (tensor (fun _ : P.Dims => S.L)) (Fin r)).comp (LinearMap.fst _ _ _)

theorem pieceMap_correct (T : Finset P.Dims) (σ : Fin r → ℝ) (H : ℝ)
    (x : P.Input r → ℝ) (y : P.Physical × Fin r → ℝ)
    (hy : ∀ z l, z ≠ 0 → y (z,l) =
      left P.physical (Fin r) (left (returnMap P ∅) (Fin r) x) (z,l)) :
    S.pieceMap r T (y, exactData P σ p H x) =
      left (tensor (S.piece T)) (Fin r) (left (returnMap P ∅) (Fin r) x) := by
  rw [pieceMap]
  split
  · next h =>
      funext t
      exact congrFun (LinearMap.congr_fun (S.access_coarse (min'_mem _ h)) (fun i => x (i,t.2))) t.1
  · next h =>
      obtain rfl := not_nonempty_iff_eq_empty.mp h
      funext t
      have hh := S.punctured (x := P.physical (returnMap P ∅ (fun i => x (i,t.2))))
        (y := fun z => y (z,t.2)) (fun z hz => hy z t.2 hz)
      rw [← LinearMap.comp_apply, S.empty_physical] at hh
      exact congrFun hh t.1

theorem pieceMap_bound (hp : Valid F s p) (T : Finset P.Dims)
    (y : P.Physical × Fin r → ℝ) (t : Signals P r) {M : ℝ} (hy : countNorm p y ≤ M)
    (ht : ∀ i, countNorm p (t i) ≤ M) :
    countNorm p (S.pieceMap r T (y,t)) ≤ 25^F.d * M := by
  have hp0 := F.W.pos hp.covers
  rw [pieceMap]
  split
  · next h =>
      have hh (x : P.Rows → ℝ) :
          countNorm p (tensor (S.access T (T.min' h)) x) ≤ 25^F.d * countNorm p x := by
        simpa only [prod_const, card_univ, Fintype.card_fin] using
          tensor_bound hp0 (S.access T (T.min' h)) (fun _ => 25) (fun _ => by norm_num)
            (S.access_bound hp T (T.min' h)) x
      exact (left_bound hp0 (by positivity) _ hh (t (.inr (.inr (.inr (T.min' h)))))).trans
        (mul_le_mul_of_nonneg_left (ht _) (by positivity))
  · have hh (x : P.Physical → ℝ) :
        countNorm p (tensor (fun _ : P.Dims => S.L) x) ≤ 25^F.d * countNorm p x := by
      simpa only [prod_const, card_univ, Fintype.card_fin] using
        tensor_bound hp0 (fun _ : P.Dims => S.L) (fun _ => 25) (fun _ => by norm_num)
          (fun _ x => (S.lbound x).trans
            (mul_le_mul_of_nonneg_right (by norm_num : (6:ℝ) ≤ 25) (countNorm_nonneg _ _))) x
    exact (left_bound hp0 (by positivity) _ hh y).trans
      (mul_le_mul_of_nonneg_left hy (by positivity))

def all (r : ℕ) := ∑ T, S.pieceMap r T

theorem all_bound (hp : Valid F s p) (y : P.Physical × Fin r → ℝ) (t : Signals P r)
    {M : ℝ} (hy : countNorm p y ≤ M) (ht : ∀ i, countNorm p (t i) ≤ M) :
    countNorm p (S.all r (y,t)) ≤ numFaces F * 25^F.d * M := by
  rw [all, LinearMap.sum_apply]
  refine (countNorm_sum_le (F.W.one_lt hp.covers).le _ _).trans ?_
  refine (sum_le_card_nsmul _ _ _ (fun T _ => S.pieceMap_bound hp T y t hy ht)).trans_eq ?_
  rw [card_univ, nsmul_eq_mul, ← mul_assoc]

theorem all_correct (σ : Fin r → ℝ) (H : ℝ)
    (x : P.Input r → ℝ) (y : P.Physical × Fin r → ℝ)
    (hy : ∀ z l, z ≠ 0 → y (z,l) =
      left P.physical (Fin r) (left (returnMap P ∅) (Fin r) x) (z,l)) :
    S.all r (y, exactData P σ p H x) = left (returnMap P ∅) (Fin r) x := by
  rw [all, LinearMap.sum_apply]
  simp_rw [fun T => S.pieceMap_correct T σ H x y hy]
  generalize left (returnMap P ∅) (Fin r) x = u
  funext t
  rw [Finset.sum_apply]
  have he := congrFun (LinearMap.congr_fun S.terms (fun i => u (i,t.2))) t.1
  rw [LinearMap.sum_apply, Finset.sum_apply] at he
  exact he

end Axis

theorem return_empty_idem (x : P.Input r → ℝ) :
    left (returnMap P ∅) (Fin r) (left (returnMap P ∅) (Fin r) x) =
      left (returnMap P ∅) (Fin r) x := by
  funext t
  have he : returnMap P ∅ (returnMap P ∅ (fun i => x (i,t.2))) =
      returnMap P ∅ (fun i => x (i,t.2)) := by
    rw [return_eq, ← LinearMap.comp_apply, tensor_comp]
    have hh : P.R.comp P.R = P.R := LinearMap.ext P.R_R
    simp only [notMem_empty, ite_false, hh]
  exact congrFun he t.1

theorem W_empty (hp : Valid F s p) (σ : Fin r → ℝ) (H : ℝ)
    (x : P.Input r → ℝ) :
    P.W σ p H (left (returnMap P ∅) (Fin r) x) ≤ 13^F.d * countNorm p x := by
  have hp0 := F.W.pos hp.covers
  have hu : 0 ≤ 13^F.d * countNorm p x := mul_nonneg (by positivity) (countNorm_nonneg _ _)
  have he : (∅ : Finset P.Dims) ≠ univ := by
    intro h
    have hz := mem_univ (⟨0,F.hd⟩ : P.Dims)
    rw [← h] at hz
    exact notMem_empty _ hz
  refine W_noPenalty P σ H hp0 hu ⟨?_,?_⟩ ?_
  · intro U
    refine countNorm_prod_le hp0 (by positivity) fun j => ?_
    let a (i : P.Array) := x (i,j)
    have h := P.face_restore hp ∅ U _ (P.correct_component ∅ a)
    have hv (i : P.Dims) (v : P.Col → ℝ) :
        countNorm p (P.split ∅ i v) ≤ 13 * countNorm p v := by
      rw [Setup.split, ite_eq_right (notMem_empty _), LinearMap.comp_apply, extend_norm P hp0]
      exact P.R_bound hp _
    have ht := tensor_bound hp0 (P.split ∅) (fun _ => 13) (fun _ => by norm_num) hv a
    have hh : P.mag p ∅ = fun _ => LinearMap.id := by funext i; simp [mag]
    rw [hh, tensor_id, LinearMap.id_apply] at h
    rw [prod_const, card_univ, Fintype.card_fin] at ht
    exact h.trans ht
  · intro j U
    have hz : left (P.guard p j U) (Fin r) (left (returnMap P ∅) (Fin r) x) = 0 := by
      funext t
      exact congrFun (P.guard_restore_zero (notMem_empty j) p U _
        (P.correct_component ∅ (fun i => x (i,t.2)))) t.1
    rw [hz, countNorm_zero hp0]
    exact hu
  · funext t
    exact congrFun (face_vanish P he p _ (P.correct_component ∅ (fun i => x (i,t.2)))) t.1

end Decode
end SCSUpdate.Lattice
