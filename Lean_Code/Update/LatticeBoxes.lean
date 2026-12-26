module

public import Lean_Code.Update.LatticePivot
public import Lean_Code.Update.LatticeBoxInput

@[expose] public section

/-!
# Uniform prefix estimates on rectangles

A label box uses the uniform cyclic bound on each factor. A site box uses
the pivot estimate. For the penalized row we keep the factors T on all
coordinates and recover 1/P on the last coordinate.
-/

noncomputable section
namespace SCSUpdate.Lattice
open Finset Sites

namespace Setup
variable {F : Scale} {s ε p H B : ℝ} (P : Setup F s ε) {r : ℕ}

lemma trim_all (j : P.K) : P.trim j univ = P.labelCut {j} := by
  apply LinearMap.ext
  intro x
  funext i
  simp only [trim, LinearMap.comp_apply, labelCut, left_apply, right_apply,
    mask_apply, mem_univ, ite_true]

lemma μ_label (j : P.K) (x : P.Col → ℝ) :
    P.μ (P.labelCut {j} x) = mask {j} (P.μ x) := by
  funext u
  by_cases hu : u ∈ ({j} : Finset P.K)
  · simp only [μ, labelCut, left_apply, mask_apply, hu, ite_true, LinearMap.coe_mk, AddHom.coe_mk]
  · simp only [μ, labelCut, left_apply, mask_apply, hu, ite_false, LinearMap.coe_mk, AddHom.coe_mk]
    exact map_zero mean

lemma tail_letter (hB : F.Rules B) (hp : Valid F s p)
    (j : P.K) (x : P.Col → ℝ) {w : Letter} (hw : w = .marked ∨ w = .trace ∨ w = .rest) :
    countNorm p (P.letter p w (P.trim j univ x)) ≤ B * P.tailSize p x := by
  have hp0 := F.W.pos hp.covers
  have hb : 1 ≤ B := by linarith [hB.large]
  have hb0 := zero_le_one.trans hb
  have ht := P.tscale_pos p
  have he : countNorm p (P.μ (P.trim j univ x)) ≤ countNorm p (P.μ x) := by
    rw [trim_all, μ_label]
    exact mask_norm hp0 _ _
  have h₁ := (mul_le_mul_of_nonneg_left he ht.le).trans
    (le_add_of_nonneg_left (countNorm_nonneg p (P.R x)))
  rcases hw with rfl | rfl | rfl
  · exact (P.marked_trim hB hp _ _ _).trans
      ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left h₁ hb0))
  · rw [letter, LinearMap.comp_apply, pad_norm _ hp0, traceMean, LinearMap.smul_apply,
      countNorm_smul hp0, Real.norm_of_nonneg ht.le]
    exact h₁.trans (le_mul_of_one_le_left (add_nonneg (countNorm_nonneg _ _)
      (mul_nonneg ht.le (countNorm_nonneg _ _))) hb)
  · rw [trim_all]
    refine (P.label_local hB hp (cut_single _) _ _).trans (mul_le_mul_of_nonneg_left ?_ hb0)
    rw [letter, LinearMap.comp_apply, extend_norm _ hp0]
    exact le_add_of_nonneg_right (mul_nonneg ht.le (countNorm_nonneg _ _))

def siteLoss (F : Scale) (B : ℝ) : ℝ := numFaces F * ((24*B*B)^F.d * pivotLoss F B)

lemma siteLoss_nonneg (hB : F.Rules B) : 0 ≤ siteLoss F B := by
  have : 0 ≤ B := by linarith [hB.large]
  unfold siteLoss numFaces pivotLoss
  positivity

lemma site_simple (hB : F.Rules B) (hp : Valid F s p) {V : P.Dims → Finset P.X}
    {j : P.Dims} (hV : P.SiteBox j V) (u : P.Dims → P.K) (w : P.Dims → Letter)
    (hw : ∀ i, w i ≠ .coarse)
    (ht : ∀ i, j < i → w i = .marked ∨ w i = .trace ∨ w i = .rest)
    (σ : Fin r → ℝ) (H : ℝ) (x : P.Input r → ℝ) :
    countNorm p (left (P.observe p w) (Fin r)
      (left (tensor (fun i => P.trim (u i) (V i))) (Fin r) x)) ≤
      siteLoss F B * P.W σ p H x := by
  have hb := hB.large
  have hb0 : 0 ≤ B := by linarith
  let A (i : P.Dims) := (P.letter p (w i)).comp (P.trim (u i) (V i))
  have ha (i : P.Dims) (v : P.Col → ℝ) :
      countNorm p (A i v) ≤ 24*B*B * P.pivotSize p j i v := by
    unfold A
    rw [LinearMap.comp_apply]
    unfold pivotSize
    rcases lt_trichotomy i j with hij | rfl | hij
    · obtain ⟨t,ht⟩ := hV.2.1 i hij
      rw [ite_eq_left hij, ht]
      exact (P.fixed_one hB hp _ (hw i) _ _ _).trans (mul_le_mul_of_nonneg_right
        (by nlinarith) (countNorm_nonneg _ _))
    · rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl]
      exact (P.raw_trim hB hp _ (hw i) _ _ _).trans (mul_le_mul (by nlinarith)
        (P.trim_norm (F.W.pos hp.covers) _ _ _) (countNorm_nonneg _ _) (by positivity))
    · rw [ite_eq_right hij.not_gt, ite_eq_right hij.ne', hV.2.2 i hij]
      exact (P.tail_letter hB hp _ _ (ht i hij)).trans (mul_le_mul_of_nonneg_right
        (by nlinarith) (add_nonneg (countNorm_nonneg _ _)
          (mul_nonneg (P.tscale_pos p).le (countNorm_nonneg _ _))))
  have he := P.pivot_bound hB hp j A (fun _ => 24*B*B) (fun _ => by positivity) ha σ H x
  unfold A at he
  rw [← tensor_comp, prod_const, card_univ, Fintype.card_fin] at he
  exact he

lemma observe_comp_bound (hB : F.Rules B) (hp : Valid F s p)
    (w : P.Dims → Letter) (V : P.Dims → Op P.Col P.Col)
    (h : ∀ i v, countNorm p (P.letter p (w i) (V i v)) ≤ B * countNorm p (P.letter p (w i) v))
    (x : P.Input r → ℝ) :
    countNorm p (left (P.observe p w) (Fin r) (left (tensor V) (Fin r) x)) ≤
      B^F.d * countNorm p (left (P.observe p w) (Fin r) x) := by
  have hb : 0 ≤ B := by linarith [hB.large]
  let A (i : P.Dims) := P.letter p (w i)
  have he (v : P.Array → ℝ) :
      countNorm p (P.observe p w (tensor V v)) ≤ B^F.d * countNorm p (P.observe p w v) := by
    have hu := tensor_replace (F.W.pos hp.covers) (fun i => (A i).comp (V i)) A
      (fun _ => B) (fun _ => hb) h v
    rw [← tensor_comp, prod_const, card_univ, Fintype.card_fin] at hu
    exact hu
  exact countNorm_prod_le (F.W.pos hp.covers) (pow_nonneg hb _) fun l => he (fun i => x (i,l))

lemma label_box (hB : F.Rules B) (hp : Valid F s p)
    (σ : Fin r → ℝ) (H : ℝ) (J : P.Dims → Finset P.K) (hJ : ∀ i, Cut (J i))
    (x : P.Input r → ℝ) :
    P.W σ p H (left (tensor (fun i => P.labelCut (J i))) (Fin r) x) ≤
      B^F.d * P.W σ p H x := by
  have hb : 0 ≤ B := by linarith [hB.large]
  have he := fun w => P.observe_comp_bound (r := r) hB hp w (fun i => P.labelCut (J i))
    (fun i => P.label_local hB hp (hJ i) _)
  apply P.W_le.mpr
  intro row
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (P.W_ge σ p H x row) (pow_nonneg hb _))
  cases row with
  | face T => exact he (P.faceWord T) x
  | guard l T => exact he (P.guardWord l T) x
  | penalty =>
    rw [channelRow, pair, LinearMap.comp_apply, ← left_right]
    exact he (P.faceWord univ) (right P.Array (Penalty.penalty σ H) x)

lemma guard_before (hB : F.Rules B) (hp : Valid F s p) {V : P.Dims → Finset P.X}
    {j : P.Dims} (hV : P.SiteBox j V) (u : P.Dims → P.K) {l : P.Dims} (hl : j < l)
    (T : Finset P.Dims) (σ : Fin r → ℝ) (H : ℝ) (x : P.Input r → ℝ) :
    countNorm p (left (P.guard p l T) (Fin r)
      (left (tensor (fun i => P.trim (u i) (V i))) (Fin r) x)) ≤
      B^F.d * P.W σ p H x := by
  have hb : 0 ≤ B := by linarith [hB.large]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (P.guard_le σ p H x l T) (pow_nonneg hb _))
  apply P.observe_comp_bound hB hp (P.guardWord l T)
  intro i v
  by_cases hi : i < l
  · rw [guardWord, ite_eq_left hi, letter]
    exact P.D_trim hB hp (hV.1 i) (u i) v
  · rw [hV.2.2 i (hl.trans_le (not_lt.mp hi)), trim_all]
    exact P.label_local hB hp (cut_single _) _ _

lemma penalty_trim (hB : F.Rules B) (hp : Valid F s p)
    (u : P.Dims → P.K) (V : P.Dims → Finset P.X) (hV : ∀ i, P.ICut (V i))
    (σ : Fin r → ℝ) (H : ℝ) (x : P.Input r → ℝ) :
    countNorm p (left (P.face p univ) (Fin r)
      (left (tensor (fun i => P.trim (u i) (V i))) (Fin r) x)) ≤
      ε * siteLoss F B * P.W σ p H x := by
  let j : P.Dims := ⟨F.d - 1, by have := F.hd; omega⟩
  let A (i : P.Dims) := (P.letter p .marked).comp (P.trim (u i) (V i))
  let C (i : P.Dims) := (24*B*B) * F.T P.k p * (if i = j then (Scale.P P.n P.a p)⁻¹ else 1)
  have ht := P.tscale_pos p
  have hn := P.pscale_pos p
  have hb := hB.large
  have hb0 : 0 ≤ B := by linarith
  have hc (i : P.Dims) : 0 ≤ C i := by unfold C; split <;> positivity
  have ha (i : P.Dims) (v : P.Col → ℝ) :
      countNorm p (A i v) ≤ C i * P.pivotSize p j i v := by
    refine (P.marked_trim hB hp _ _ _).trans ?_
    have hi : i ≤ j := by change i.val ≤ F.d - 1; omega
    rcases hi.eq_or_lt with rfl | hi
    · simp only [C, pivotSize, ite_true, lt_self_iff_false, ite_false]
      have he := (P.mean_scaled hp (P.trim (u j) (V j) v)).trans
        (mul_le_mul_of_nonneg_left (P.trim_norm (F.W.pos hp.covers) _ _ v) (by norm_num))
      have he' := (le_inv_mul_iff₀ hn).mpr he
      refine (mul_le_mul_of_nonneg_left he' (mul_nonneg hb0 ht.le)).trans ?_
      calc
        _ = 12 * B * F.T P.k p * (Scale.P P.n P.a p)⁻¹ * countNorm p v := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by nlinarith) ht.le)
            (by positivity)) (countNorm_nonneg _ _)
    · simp only [C, pivotSize, ite_eq_left hi, ite_eq_right hi.ne, mul_one]
      have he := (P.μ_D hp (P.trim (u i) (V i) v)).trans
        (mul_le_mul_of_nonneg_left (P.D_trim hB hp (hV i) _ v) (by norm_num))
      exact (mul_le_mul_of_nonneg_left he (mul_nonneg hb0 ht.le)).trans_eq (by ring)
  have he := P.pivot_bound hB hp j A C hc ha σ H x
  have hw : (fun i => P.letter p (P.faceWord univ i)) =
      (fun _ : P.Dims => P.letter p .marked) := by simp [faceWord]
  unfold A at he
  rw [← tensor_comp] at he
  rw [face, observe, hw]
  refine he.trans (mul_le_mul_of_nonneg_right ?_ (P.W_nonneg σ p H x))
  have hprod : ∏ i, C i =
      (24*B*B)^F.d * (F.T P.k p ^ F.d / Scale.P P.n P.a p) := by
    unfold C
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
      prod_ite_eq' univ j, ite_eq_left (mem_univ j), mul_pow, div_eq_mul_inv, mul_assoc]
  rw [hprod]
  exact le_trans (le_of_eq (by unfold siteLoss; ring :
    numFaces F * ((24*B*B)^F.d * (F.T P.k p ^ F.d / Scale.P P.n P.a p) * pivotLoss F B) =
      F.T P.k p ^ F.d / Scale.P P.n P.a p * siteLoss F B))
    (mul_le_mul_of_nonneg_right (P.bounds.penalty p hp.covers) (siteLoss_nonneg hB))

def boxLoss (F : Scale) (B : ℝ) := 1 + B^F.d + 2 * siteLoss F B

lemma boxLoss_large (hB : F.Rules B) : 1 ≤ boxLoss F B := by
  have hb : 0 ≤ B := by linarith [hB.large]
  unfold boxLoss
  linarith [siteLoss_nonneg hB, pow_nonneg hb F.d]

lemma boxes (hB : F.Rules B) (hp : Valid F s p)
    [NeZero r] (σ : Fin r → ℝ) (hs : ∀ i, |σ i| = 1) (hH : 1 ≤ H) (hε : H*ε ≤ 1) :
    P.Boxes σ p H (boxLoss F B) := by
  have hp0 := F.W.pos hp.covers
  have hb : 0 ≤ B := by linarith [hB.large]
  have hc : B^F.d ≤ boxLoss F B := by unfold boxLoss; linarith [siteLoss_nonneg hB]
  have hd : 2 * siteLoss F B ≤ boxLoss F B := by unfold boxLoss; linarith [pow_nonneg hb F.d]
  have he : siteLoss F B ≤ boxLoss F B := by linarith [siteLoss_nonneg hB]
  refine ⟨boxLoss_large hB, fun J hJ x => (P.label_box hB hp σ H J hJ x).trans
    (mul_le_mul_of_nonneg_right hc (P.W_nonneg σ p H x)), ?_⟩
  intro u V j hV L x
  let T := tensor (fun i => P.trim (u i) (V i))
  let y := left T (Fin r) x
  have hy : pair T (mask L) x = right P.Array (mask L) y := left_right T (mask L) x
  have hn := P.W_nonneg σ p H x
  have hu {I : Type} [Fintype I] (A : Op P.Array I) :
      countNorm p (left A (Fin r) (pair T (mask L) x)) ≤ countNorm p (left A (Fin r) y) := by
    rw [hy, left_right]
    exact (right_bound hp0 zero_le_one _ (fun z => (mask_norm hp0 L z).trans_eq
      (one_mul _).symm) _).trans_eq (one_mul _)
  apply P.W_le.mpr
  intro row
  cases row with
  | face S =>
    refine (hu _).trans ((P.site_simple hB hp hV u (P.faceWord S) ?_ ?_ σ H x).trans
      (mul_le_mul_of_nonneg_right he hn))
    · intro i
      unfold faceWord
      split <;> decide
    · intro i _
      unfold faceWord
      split <;> simp
  | guard l S =>
    refine (hu _).trans ?_
    rcases lt_or_ge j l with hj | hj
    · exact (P.guard_before hB hp hV u hj S σ H x).trans (mul_le_mul_of_nonneg_right hc hn)
    · refine (P.site_simple hB hp hV u (P.guardWord l S) ?_ ?_ σ H x).trans
        (mul_le_mul_of_nonneg_right he hn)
      · intro i
        unfold guardWord
        split_ifs <;> decide
      · intro i hi
        have h := hj.trans_lt hi
        unfold guardWord
        rw [ite_eq_right h.not_gt, ite_eq_right h.ne']
        split <;> simp
  | penalty =>
    have hH0 := zero_le_one.trans hH
    change countNorm p (pair _ _ (pair T (mask L) x)) ≤ _
    rw [pair, LinearMap.comp_apply, left_right]
    refine (right_bound hp0 (by positivity : 0 ≤ 2*H) _
      (Penalty.penalty_bound σ H p hs (F.W.one_lt hp.covers) hH0) _).trans ?_
    have hh := (hu (P.face p univ)).trans (P.penalty_trim hB hp u V hV.1 σ H x)
    refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2*H)).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hε (mul_nonneg (siteLoss_nonneg hB) hn),
      mul_le_mul_of_nonneg_right hd hn]

end Setup
end SCSUpdate.Lattice
