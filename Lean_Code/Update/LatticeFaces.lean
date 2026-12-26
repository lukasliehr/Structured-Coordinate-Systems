module

public import Lean_Code.Update.LatticeBasic

@[expose] public section

/-!
# The independent components of a coefficient array

A component chooses the mean on its selected sites and the remainder
on the others. The first selected site supplies the second measurement
needed by the decoder.
-/

noncomputable section
namespace SCSUpdate.Lattice
open Finset Sites

namespace Setup
variable {F : Scale} {s ε p : ℝ} (P : Setup F s ε)

lemma pad_apply (x : P.K → ℝ) (z : P.Grid) :
    P.pad x z = if z.2 = 0 then x z.1 else 0 := by
  by_cases h : z.2 = 0
  · have he : z = P.axis z.1 := Prod.ext rfl h
    rw [ite_eq_left h]
    exact (congrArg (P.pad x) he).trans (push_apply P.axis_inj x _)
  · rw [ite_eq_right h]
    exact push_zero (fun ⟨i,hi⟩ => h (congrArg Prod.snd hi.symm)) _

lemma left_pad (A : Op P.K P.K) (x : P.K → ℝ) :
    left A P.Z (P.pad x) = P.pad (A x) := by
  funext z
  rw [left_apply, pad_apply]
  by_cases h : z.2 = 0
  · simp only [pad_apply, h, ite_true]
  · simp only [pad_apply, h, ite_false]
    exact congrFun (map_zero A) _

lemma left_unpad (A : Op P.K P.K) (x : P.Grid → ℝ) :
    P.unpad (left A P.Z x) = A (P.unpad x) := rfl

lemma face_local (p : ℝ) (T : Finset P.Dims) (i : P.Dims) :
    P.letter p (P.faceWord T i) = (P.mag p T i).comp (P.split T i) := by
  unfold faceWord mag split
  by_cases h : i ∈ T
  · simp only [ite_eq_left h]
    apply LinearMap.ext
    intro x
    exact (P.left_pad (P.M p) (P.μ x)).symm
  · simp only [ite_eq_right h, LinearMap.id_comp]
    rfl

lemma face_eq (p : ℝ) (T : Finset P.Dims) :
    P.face p T = (tensor (P.mag p T)).comp (P.component T) := by
  simp only [face, observe, component, tensor_comp, P.face_local]

lemma synth_split (T : Finset P.Dims) (i : P.Dims) :
    (P.synth T i).comp (P.split T i) =
      if i ∈ T then P.fill.comp P.μ else P.R := by
  unfold synth split
  split
  · apply LinearMap.ext
    intro x
    exact congrArg P.fill (P.unpad_pad _)
  · exact LinearMap.ext fun x => P.restrict_extend (P.R x)

lemma full_decomposition :
    (∑ T : Finset P.Dims, (P.restore T).comp (P.component T)) = LinearMap.id := by
  have he : P.fill.comp P.μ + P.R = LinearMap.id := by
    apply LinearMap.ext
    intro x
    exact (add_comm _ _).trans (P.R_add x)
  simp only [restore, component, tensor_comp, P.synth_split]
  rw [← tensor_add (fun _ : P.Dims => P.fill.comp P.μ) (fun _ => P.R)]
  simp only [he, tensor_id]

lemma decompose (x : P.Array → ℝ) : ∑ T, P.restore T (P.component T x) = x := by
  simpa only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.id_apply] using
    LinearMap.congr_fun P.full_decomposition x

lemma correct_split (T : Finset P.Dims) (i : P.Dims) :
    (P.correct T i).comp (P.split T i) = P.split T i := by
  apply LinearMap.ext
  intro x
  rw [correct, LinearMap.comp_apply, LinearMap.comp_apply]
  by_cases hi : i ∈ T
  · simp only [synth, split, hi, ite_true, LinearMap.comp_apply, unpad_pad, μ_fill]
  · simp only [synth, split, hi, ite_false, LinearMap.comp_apply, restrict_extend, R_R]

lemma correct_component (T : Finset P.Dims) (x : P.Array → ℝ) :
    tensor (P.correct T) (P.component T x) = P.component T x := by
  rw [← LinearMap.comp_apply, component, tensor_comp]
  simp only [correct_split]

lemma correct_in {T : Finset P.Dims} {i : P.Dims} (hi : i ∈ T) (x : P.Grid → ℝ) :
    P.correct T i x = P.pad (P.unpad x) := by
  simp only [correct, split, synth, hi, ite_true, LinearMap.comp_apply, μ_fill]

lemma correct_out {T : Finset P.Dims} {i : P.Dims} (hi : i ∉ T) (x : P.Grid → ℝ) :
    P.correct T i x = right P.K project x := by
  simp only [correct, split, synth, hi, ite_false, LinearMap.comp_apply]
  rfl

lemma correct_bound (hp : Valid F s p) (T : Finset P.Dims) (i : P.Dims) (x : P.Grid → ℝ) :
    countNorm p (P.correct T i x) ≤ 13 * countNorm p x := by
  have hp0 := F.W.pos hp.covers
  by_cases hi : i ∈ T
  · rw [P.correct_in hi, P.pad_norm hp0]
    exact (P.unpad_norm hp0 x).trans (le_mul_of_one_le_left (countNorm_nonneg _ _) (by norm_num))
  · rw [P.correct_out hi]
    exact right_bound hp0 (by norm_num) _ (project_bound (F.W.one_lt hp.covers)) x

lemma correct_mag (hp : Valid F s p) (T : Finset P.Dims) (i : P.Dims) (x : P.Grid → ℝ) :
    countNorm p (P.mag p T i (P.correct T i x)) ≤ 13 * countNorm p (P.mag p T i x) := by
  have he : P.mag p T i (P.correct T i x) = P.correct T i (P.mag p T i x) := by
    by_cases hi : i ∈ T
    · simp only [mag, hi, ite_true, P.correct_in hi, left_pad, left_unpad]
    · simp [mag, hi]
  rw [he]
  exact P.correct_bound hp _ _ _

def derProject : Op P.Grid P.Grid :=
  right P.K (((diff (size P.n P.a) F.α).comp project).comp (anti (size P.n P.a) F.α))

lemma derProject_apply (x : P.Grid → ℝ) :
    P.derProject (P.partialDiff x) = P.partialDiff (right P.K project x) := by
  funext z
  simp only [derProject, partialDiff, right_apply, LinearMap.comp_apply,
    anti_diff F.ha F.alpha_lt_one]

lemma derProject_bound {B : ℝ} (hB : F.Rules B) (hp : Valid F s p) (x : P.Grid → ℝ) :
    countNorm p (P.derProject x) ≤ (27*B+48) * countNorm p x := by
  have hb : 0 ≤ B := by linarith [hB.large]
  refine right_bound (F.W.pos hp.covers) (by positivity) _ ?_ x
  intro v
  have he := project_diff (F.W.one_lt hp.covers) F.ha (F.alpha_lt hp.covers) hb
    (fun {_} hI => hB.dcut hp.covers hI) (fun x => hB.point hp.covers x 0)
    (anti (size P.n P.a) F.α v)
  rw [diff_anti F.ha F.alpha_lt_one] at he
  exact he

def First (T : Finset (Fin F.d)) (l : Fin F.d) : Prop := l ∈ T ∧ ∀ i ∈ T, l ≤ i

def cutter (l i : P.Dims) : Op P.Grid P.Grid :=
  if i < l then P.derProject else LinearMap.id

def selectGuard (l : P.Dims) : Op P.Rows P.Rows := tensor (P.cutter l)

lemma selectGuard_bound {B : ℝ} (hB : F.Rules B) (hp : Valid F s p)
    (l : P.Dims) (x : P.Rows → ℝ) :
    countNorm p (P.selectGuard l x) ≤ (27*B+48)^F.d * countNorm p x := by
  have hb := hB.large
  have hc : 1 ≤ 27*B+48 := by linarith
  have hv (i : P.Dims) (v : P.Grid → ℝ) :
      countNorm p (P.cutter l i v) ≤ (27*B+48) * countNorm p v := by
    unfold cutter
    split
    · exact P.derProject_bound hB hp v
    · exact le_mul_of_one_le_left (countNorm_nonneg _ _) hc
  simpa only [selectGuard, prod_const, card_univ, Fintype.card_fin] using
    tensor_bound (F.W.pos hp.covers) _ (fun _ => 27*B+48) (fun _ => zero_le_one.trans hc) hv x

lemma selectGuard_local {T : Finset P.Dims} {l : P.Dims} (hl : First (F := F) T l)
    (i : P.Dims) (p : ℝ) :
    (P.cutter l i).comp (P.letter p (P.guardWord l T i)) =
      (P.guardMag p T l i).comp (P.split T i) := by
  apply LinearMap.ext
  intro x
  rcases lt_trichotomy i l with h | rfl | h
  · have hi : i ∉ T := fun hi => h.not_ge (hl.2 _ hi)
    simp only [cutter, h, ite_true, guardWord, letter, guardMag, split, hi, ite_false,
      LinearMap.comp_apply]
    have he : P.D x = P.partialDiff (P.extendSites x) := rfl
    rw [he, derProject_apply]
    have hf : right P.K project (P.extendSites x) = P.extendSites (P.R x) := by
      change P.extendSites (P.R (P.restrictSites (P.extendSites x))) = _
      rw [restrict_extend]
    rw [hf]
  · simp only [cutter, lt_self_iff_false, ite_false, guardWord, ite_true, guardMag, split,
      hl.1, letter, scaled, LinearMap.comp_apply, LinearMap.id_apply, LinearMap.smul_apply, map_smul]
  · by_cases hi : i ∈ T <;>
      simp only [cutter, h.not_gt, ite_false, guardWord, h.ne', hi, ite_true, guardMag,
        split, letter, traceMean, LinearMap.comp_apply, LinearMap.id_apply,
        LinearMap.smul_apply, map_smul]

lemma selectGuard_eq {T : Finset P.Dims} {l : P.Dims} (hl : First (F := F) T l) (p : ℝ) :
    (P.selectGuard l).comp (P.guard p l T) =
      (tensor (P.guardMag p T l)).comp (P.component T) := by
  simp only [selectGuard, guard, observe, component, tensor_comp, selectGuard_local _ hl]

lemma correct_guard {B : ℝ} (hB : F.Rules B) (hp : Valid F s p)
    {T : Finset P.Dims} {l : P.Dims} (hl : First (F := F) T l) (i : P.Dims) (x : P.Grid → ℝ) :
    countNorm p (P.guardMag p T l i (P.correct T i x)) ≤
      (27*B+48) * countNorm p (P.guardMag p T l i x) := by
  by_cases hi : i < l
  · have hnot : i ∉ T := fun h => hi.not_ge (hl.2 _ h)
    rw [guardMag, ite_eq_left hi, P.correct_out hnot, ← P.derProject_apply]
    exact P.derProject_bound hB hp _
  · have he : P.guardMag p T l i (P.correct T i x) = P.correct T i (P.guardMag p T l i x) := by
      unfold guardMag
      split_ifs <;> simp_all only [LinearMap.id_apply,
        LinearMap.smul_apply, map_smul]
    rw [he]
    exact (P.correct_bound hp _ _ _).trans
      (mul_le_mul_of_nonneg_right (by linarith [hB.large]) (countNorm_nonneg _ _))

end Setup
end SCSUpdate.Lattice
