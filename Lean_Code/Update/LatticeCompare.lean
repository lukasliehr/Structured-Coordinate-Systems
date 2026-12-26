module

public import Lean_Code.Update.LatticeFaces

@[expose] public section

/-!
# Comparison on the independent components
-/

noncomputable section
namespace SCSUpdate.Lattice
open Finset Sites

namespace Setup
variable {F : Scale} {s ε p B : ℝ} (P : Setup F s ε)

lemma mag_lower (hp : Valid F s p) {T : Finset P.Dims} {i : P.Dims} (hi : i ∈ T)
    (x : P.Grid → ℝ) :
    F.T P.k p * countNorm p (P.unpad x) ≤ 2 * countNorm p (P.mag p T i x) := by
  rw [mag, ite_eq_left hi]
  refine (P.M_lower hp _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [← left_unpad]
  exact P.unpad_norm (F.W.pos hp.covers) _

lemma unpad_mag (hp : Valid F s p) {T : Finset P.Dims} {i : P.Dims} (hi : i ∈ T)
    (x : P.Grid → ℝ) :
    countNorm p (P.unpad x) ≤ 2 * countNorm p (P.mag p T i x) :=
  (le_mul_of_one_le_left (countNorm_nonneg _ _) (P.tscale_one hp)).trans (P.mag_lower hp hi x)

lemma split_synth_zero {T : Finset P.Dims} {i : P.Dims} (hi : i ∈ T) (x : P.Grid → ℝ) :
    P.R (P.synth T i x) = 0 := by
  rw [synth, ite_eq_left hi, LinearMap.comp_apply, R_fill]

lemma μ_synth {T : Finset P.Dims} {i : P.Dims} (hi : i ∈ T) (x : P.Grid → ℝ) :
    P.μ (P.synth T i x) = P.unpad x := by
  rw [synth, ite_eq_left hi, LinearMap.comp_apply, μ_fill]

lemma μ_correct_out {T : Finset P.Dims} {i : P.Dims} (hi : i ∉ T) (x : P.Grid → ℝ) :
    P.μ (P.synth T i (P.correct T i x)) = 0 := by
  simp only [correct, synth, split, hi, ite_false, LinearMap.comp_apply, restrict_extend, μ_R]

lemma μ_split_out {T : Finset P.Dims} {i : P.Dims} (hi : i ∉ T) (x : P.Col → ℝ) :
    P.μ (P.synth T i (P.split T i x)) = 0 := by
  simp only [synth, split, hi, ite_false, LinearMap.comp_apply, restrict_extend, μ_R]

lemma D_synth {T : Finset P.Dims} {i : P.Dims} (hi : i ∉ T) (x : P.Col → ℝ) :
    P.D (P.synth T i (P.split T i x)) = P.partialDiff (P.split T i x) := by
  rw [split, synth, ite_eq_right hi, ite_eq_right hi, LinearMap.comp_apply, restrict_extend]
  rfl

lemma D_synth_correct {T : Finset P.Dims} {i : P.Dims} (hi : i ∉ T) (x : P.Grid → ℝ) :
    P.D (P.synth T i (P.correct T i x)) = P.partialDiff (P.correct T i x) :=
  P.D_synth hi _

/-- Unweighted guard factors. A single chosen mean later acquires the common
multiplier P/T, independently of the position of that mean. -/
def base (p : ℝ) (T : Finset P.Dims) (l i : P.Dims) : Op P.Grid P.Grid :=
  if i < l then P.partialDiff else
    if i ∈ T then F.T P.k p • LinearMap.id else LinearMap.id

def boost (p : ℝ) := Scale.P P.n P.a p / F.T P.k p

lemma boost_one (hp : Valid F s p) : 1 ≤ P.boost p :=
  (one_le_div (P.tscale_pos p)).mpr (P.tscale_le hp)

lemma guardMag_base {T : Finset P.Dims} {l : P.Dims} (hl : First (F := F) T l) (p : ℝ) :
    tensor (P.guardMag p T l) = P.boost p • tensor (P.base p T l) := by
  let c (i : P.Dims) := if i = l then P.boost p else 1
  have he (i : P.Dims) : P.guardMag p T l i = c i • P.base p T l i := by
    by_cases h : i = l
    · simp [c, h, guardMag, base, hl.1, smul_smul, boost, (P.tscale_pos p).ne']
    · simp [c, h, guardMag, base]
  apply op_ext
  intro i
  funext j
  rw [tensor_single, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, tensor_single]
  simp only [he, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, prod_mul_distrib]
  simp [c]

lemma base_in (hp : Valid F s p) {T : Finset P.Dims} {l : P.Dims}
    (hl : First (F := F) T l) {i : P.Dims} (hi : i ∈ T) (x : P.Grid → ℝ) :
    countNorm p (P.base p T l i x) = F.T P.k p * countNorm p x := by
  rw [base, ite_eq_right (not_lt.mpr (hl.2 _ hi)), ite_eq_left hi, LinearMap.smul_apply,
    LinearMap.id_apply, countNorm_smul (F.W.pos hp.covers), Real.norm_of_nonneg (P.tscale_pos p).le]

lemma base_out {T : Finset P.Dims} {l i : P.Dims}
    (hl : l ≤ i) (hi : i ∉ T) (x : P.Grid → ℝ) (p : ℝ) :
    P.base p T l i x = x := by simp [base, not_lt.mpr hl, hi]

lemma face_split_bound (hp : Valid F s p) (T U : Finset P.Dims)
    (i : P.Dims) (x : P.Grid → ℝ) (hx : P.correct T i x = x) :
    countNorm p (P.letter p (P.faceWord U i) (P.synth T i x)) ≤ countNorm p (P.mag p T i x) := by
  rw [P.face_local, LinearMap.comp_apply]
  by_cases hi : i ∈ T
  · by_cases hu : i ∈ U
    · have he : P.split U i (P.synth T i x) = x := by
        simpa only [correct, LinearMap.comp_apply, split, hi, hu, ite_true] using hx
      simp only [he, mag, hi, hu, ite_true, le_refl]
    · simp only [split, hu, ite_false, LinearMap.comp_apply, P.split_synth_zero hi,
        map_zero, countNorm_zero (F.W.pos hp.covers)]
      exact countNorm_nonneg _ _
  · by_cases hu : i ∈ U
    · have he := P.μ_correct_out hi x
      rw [hx] at he
      simp only [split, hu, ite_true, LinearMap.comp_apply, he, map_zero,
        countNorm_zero (F.W.pos hp.covers)]
      exact countNorm_nonneg _ _
    · have he : P.split U i (P.synth T i x) = x := by
        simpa only [correct, LinearMap.comp_apply, split, hi, hu, ite_false] using hx
      simp only [he, mag, hi, hu, ite_false, le_refl]

lemma guard_split_bound (hB : F.Rules B) (hp : Valid F s p)
    {T : Finset P.Dims} {l j : P.Dims} (hl : First (F := F) T l) (hj : j ∈ T)
    (U : Finset P.Dims) (i : P.Dims) (x : P.Grid → ℝ) (hx : P.correct T i x = x) :
    countNorm p (P.letter p (P.guardWord j U i) (P.synth T i x)) ≤
      ((B+2) * (if i = j then P.boost p else 1)) * countNorm p (P.base p T l i x) := by
  have hp0 := F.W.pos hp.covers
  have hb : 1 ≤ B+2 := by linarith [hB.large]
  have hb' : 0 ≤ B+2 := zero_le_one.trans hb
  by_cases hi : i ∈ T
  · rw [P.base_in hp hl hi, synth, ite_eq_left hi, LinearMap.comp_apply]
    have hn := mul_le_mul_of_nonneg_left (P.unpad_norm hp0 x) (P.tscale_pos p).le
    unfold guardWord
    rcases lt_trichotomy i j with hij | rfl | hij
    · rw [ite_eq_left hij, ite_eq_right hij.ne, mul_one, letter]
      exact (P.D_fill hB hp _).trans
        ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left hn hb'))
    · rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl, ite_eq_left rfl, letter, LinearMap.comp_apply,
        pad_norm _ hp0, scaled, LinearMap.smul_apply, μ_fill, countNorm_smul hp0,
        Real.norm_of_nonneg (P.pscale_pos p).le]
      have ht := P.tscale_pos p
      rw [boost, mul_assoc (B+2), ← mul_assoc (_ / _), div_mul_cancel₀ _ ht.ne']
      exact (mul_le_mul_of_nonneg_left (P.unpad_norm hp0 x) (P.pscale_pos p).le).trans
        (le_mul_of_one_le_left (mul_nonneg (P.pscale_pos p).le (countNorm_nonneg _ _)) hb)
    · rw [ite_eq_right hij.not_gt, ite_eq_right hij.ne', ite_eq_right hij.ne', mul_one]
      split
      · rw [letter, LinearMap.comp_apply, pad_norm _ hp0, traceMean, LinearMap.smul_apply,
          μ_fill, countNorm_smul hp0, Real.norm_of_nonneg (P.tscale_pos p).le]
        exact hn.trans (le_mul_of_one_le_left (mul_nonneg (P.tscale_pos p).le (countNorm_nonneg _ _)) hb)
      · rw [letter, LinearMap.comp_apply, R_fill, map_zero, countNorm_zero hp0]
        exact mul_nonneg hb' (mul_nonneg (P.tscale_pos p).le (countNorm_nonneg _ _))
  · have hne : i ≠ j := fun h => hi (h.symm ▸ hj)
    rw [ite_eq_right hne, mul_one]
    by_cases h : i < l
    · have he := P.D_synth_correct hi x
      rw [hx] at he
      rw [guardWord, ite_eq_left (h.trans_le (hl.2 j hj)), letter, he, base, ite_eq_left h]
      exact le_mul_of_one_le_left (countNorm_nonneg _ _) hb
    rw [P.base_out (not_lt.mp h) hi]
    have hu : countNorm p (P.synth T i x) ≤ countNorm p x := by
      rw [synth, ite_eq_right hi]
      exact P.restrict_norm hp0 x
    unfold guardWord
    split
    · rw [letter]
      exact (P.D_bound hp _).trans (mul_le_mul (by linarith [hB.large]) hu
        (countNorm_nonneg _ _) hb')
    split
    · have he := P.μ_correct_out hi x
      rw [hx] at he
      simp only [letter, traceMean, LinearMap.comp_apply, LinearMap.smul_apply, he,
        smul_zero, map_zero, countNorm_zero hp0]
      exact mul_nonneg hb' (countNorm_nonneg _ _)
    · rw [letter, LinearMap.comp_apply, P.extend_norm hp0]
      exact (P.R_bound hp _).trans (mul_le_mul (by linarith [hB.large]) hu
        (countNorm_nonneg _ _) hb')

lemma correct_idem (T : Finset P.Dims) (i : P.Dims) (x : P.Grid → ℝ) :
    P.correct T i (P.correct T i x) = P.correct T i x :=
  LinearMap.congr_fun (P.correct_split T i) (P.synth T i x)

lemma restrict_tensor {U V : Type} [Fintype U] [Fintype V] (hp : Valid F s p)
    (T : Finset P.Dims) (A : P.Dims → Op P.Col U) (C : P.Dims → ℝ) (hc : ∀ i, 0 ≤ C i)
    (G : P.Dims → Op P.Grid V)
    (h : ∀ i x, P.correct T i x = x →
      countNorm p (A i (P.synth T i x)) ≤ C i * countNorm p (G i x))
    (y : P.Rows → ℝ) (hy : tensor (P.correct T) y = y) :
    countNorm p (tensor A (P.restore T y)) ≤ (∏ i, C i) * countNorm p (tensor G y) := by
  let A' (i : P.Dims) := ((A i).comp (P.synth T i)).comp (P.correct T i)
  let G' (i : P.Dims) := (G i).comp (P.correct T i)
  have he (i : P.Dims) (x : P.Grid → ℝ) :
      countNorm p (A' i x) ≤ C i * countNorm p (G' i x) := h i _ (P.correct_idem T i x)
  have hs := tensor_replace (F.W.pos hp.covers) A' G' C hc he y
  simp only [A', G', ← tensor_comp, LinearMap.comp_apply, hy] at hs
  exact hs

lemma face_restore (hp : Valid F s p) (T U : Finset P.Dims)
    (y : P.Rows → ℝ) (hy : tensor (P.correct T) y = y) :
    countNorm p (P.face p U (P.restore T y)) ≤ countNorm p (tensor (P.mag p T) y) := by
  have he := P.restrict_tensor hp T (fun i => P.letter p (P.faceWord U i)) (fun _ => 1)
    (fun _ => zero_le_one) (P.mag p T)
    (fun i x hx => by rw [one_mul]; exact P.face_split_bound hp T U i x hx) y hy
  rw [prod_const_one, one_mul] at he
  exact he

lemma guard_restore_zero {T : Finset P.Dims} {j : P.Dims}
    (hj : j ∉ T) (p : ℝ) (U : Finset P.Dims)
    (y : P.Rows → ℝ) (hy : tensor (P.correct T) y = y) :
    P.guard p j U (P.restore T y) = 0 := by
  rw [← hy, guard, observe, restore, ← LinearMap.comp_apply _ (tensor (P.correct T)), tensor_comp,
      ← LinearMap.comp_apply, tensor_comp]
  funext z
  rw [tensor_apply]
  apply sum_eq_zero
  intro t _
  apply mul_eq_zero_of_left
  refine prod_eq_zero (mem_univ j) ?_
  simp only [guardWord, lt_self_iff_false, ite_false, ite_true, letter, LinearMap.comp_apply,
    scaled, LinearMap.smul_apply, μ_correct_out _ hj, smul_zero, map_zero, Pi.zero_apply]

lemma guard_restore (hB : F.Rules B) (hp : Valid F s p) {T : Finset P.Dims} {l : P.Dims}
    (hl : First (F := F) T l) (j : P.Dims) (U : Finset P.Dims)
    (y : P.Rows → ℝ) (hy : tensor (P.correct T) y = y) :
    countNorm p (P.guard p j U (P.restore T y)) ≤
      (B+2)^F.d * countNorm p (tensor (P.guardMag p T l) y) := by
  have hb : 0 ≤ B+2 := by linarith [hB.large]
  by_cases hj : j ∈ T
  · have hc : 0 ≤ P.boost p := zero_le_one.trans (P.boost_one hp)
    let C (i : P.Dims) := (B+2) * (if i = j then P.boost p else 1)
    have hC (i : P.Dims) : 0 ≤ C i := mul_nonneg hb (by split <;> positivity)
    have he := P.restrict_tensor hp T (fun i => P.letter p (P.guardWord j U i)) C hC
      (P.base p T l) (P.guard_split_bound hB hp hl hj U) y hy
    rw [P.guardMag_base hl, LinearMap.smul_apply, countNorm_smul (F.W.pos hp.covers),
      Real.norm_of_nonneg hc, ← mul_assoc]
    have hprod : ∏ i, C i = (B+2)^F.d * P.boost p := by
      unfold C
      rw [prod_mul_distrib]
      simp
    rw [hprod] at he
    exact he
  · have hz := P.guard_restore_zero hj p U y hy
    rw [hz, countNorm_zero (F.W.pos hp.covers)]
    exact mul_nonneg (pow_nonneg hb _) (countNorm_nonneg _ _)

end Setup
end SCSUpdate.Lattice
