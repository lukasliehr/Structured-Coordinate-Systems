module

public import Lean_Code.Update.LatticeBounds

@[expose] public section

/-! # One-coordinate cut estimates -/

noncomputable section
namespace SCSUpdate.Lattice
open Finset Sites ShowcaseProofs.D

lemma cut_single {N : ℕ} [NeZero N] (j : ZMod N) : Cut {j} := by
  have hj := j.val_lt
  refine ⟨j.val, j.val+1, by omega, by omega, by omega, Or.inl ?_⟩
  ext i
  simp only [mem_singleton, cycleWindow, mem_filter, mem_univ, true_and]
  rw [← (ZMod.val_injective N).eq_iff]
  omega

lemma cut_all {N : ℕ} [NeZero N] : Cut (univ : Finset (ZMod N)) := by
  refine ⟨0, N, le_rfl, by omega, le_rfl, Or.inl ?_⟩
  ext i
  have hi := i.val_lt
  simp only [cycleWindow, mem_filter, mem_univ, true_and, true_iff]
  omega

lemma cut_less {N : ℕ} [NeZero N] (j : ZMod N) :
    Cut (univ.filter fun i : ZMod N => i.val < j.val) := by
  have hj := j.val_lt
  refine ⟨0, j.val, le_rfl, by omega, by omega, Or.inl ?_⟩
  ext i
  simp only [cycleWindow, mem_filter, mem_univ, true_and]
  omega

lemma mask_norm {I : Type} [Fintype I] [DecidableEq I] {p : ℝ} (hp : 0 < p)
    (J : Finset I) (x : I → ℝ) : countNorm p (mask J x) ≤ countNorm p x := by
  apply countNorm_mono hp
  intro i
  rw [mask_apply]
  split <;> simp

lemma countNorm_strip {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {p : ℝ} (hp : 0 < p) (x : I × J → ℝ) (i : I) (j : J) :
    countNorm p (mask {(i,j)} x) = |x (i,j)| := by
  have he : mask {(i,j)} x = x (i,j) • (Pi.single (i,j) 1 : I × J → ℝ) := by
    funext y
    by_cases h : y = (i,j) <;> simp [h,mask_apply]
  rw [he, countNorm_smul hp, countNorm_unit hp, Real.norm_eq_abs, mul_one]

namespace Setup
variable {F : Scale} {s ε p B : ℝ} (P : Setup F s ε)

def ICut (V : Finset P.X) : Prop :=
  ∃ S : Finset P.Z, Cut S ∧ ∀ t, t ∈ V ↔ position t ∈ S

lemma ICut_single (t : P.X) : P.ICut {t} :=
  ⟨_, cut_single (position t), fun i => by simp [position_inj.eq_iff]⟩

lemma ICut_all : P.ICut univ := ⟨_, cut_all, fun i => by simp⟩

lemma ICut_less (t : P.X) :
    P.ICut (univ.filter fun i => (position i).val < (position t).val) :=
  ⟨_, cut_less (position t), fun i => by simp⟩

def labelCut (J : Finset P.K) : Op P.Col P.Col := left (mask J) P.X

def trim (j : P.K) (V : Finset P.X) : Op P.Col P.Col :=
  (P.labelCut {j}).comp (right P.K (mask V))

lemma trim_apply (j : P.K) (V : Finset P.X) (x : P.Col → ℝ) (i : P.Col) :
    P.trim j V x i = if i.1 = j then mask V (fun t => x (j,t)) i.2 else 0 := by
  by_cases h : i.1 = j <;> simp [trim,labelCut,left_apply,right_apply,mask_apply,h]

lemma trim_single (j : P.K) (t : P.X) : P.trim j {t} = mask {(j,t)} := by
  apply LinearMap.ext
  intro x
  funext i
  rcases i with ⟨i,u⟩
  by_cases h : i = j <;> simp [trim_apply, mask_apply, h]

lemma trim_norm (hp : 0 < p) (j : P.K) (V : Finset P.X) (x : P.Col → ℝ) :
    countNorm p (P.trim j V x) ≤ countNorm p x := by
  apply countNorm_mono hp
  intro i
  rw [trim_apply, mask_apply]
  by_cases h : i.1 = j
  · rw [ite_eq_left h, ← h]
    split <;> simp
  · simp [h]

lemma left_right {I I' J J' : Type} [Fintype I] [Fintype J]
    (A : Op I I') (B : Op J J') (x : I × J → ℝ) :
    left A J' (right I B x) = right I' B (left A J x) := by
  have he := pair_comp (LinearMap.id : Op I' I') B A (LinearMap.id : Op J J)
  rw [LinearMap.id_comp, LinearMap.comp_id] at he
  exact LinearMap.congr_fun he.symm x

lemma label_local (hB : F.Rules B) (hp : Valid F s p)
    {J : Finset P.K} (hJ : Cut J) (w : Letter) (x : P.Col → ℝ) :
    countNorm p (P.letter p w (P.labelCut J x)) ≤ B * countNorm p (P.letter p w x) := by
  have hp0 := F.W.pos hp.covers
  have hb : 1 ≤ B := by linarith [hB.large]
  have hμ : P.μ (P.labelCut J x) = mask J (P.μ x) := by
    funext j
    by_cases hj : j ∈ J
    · simp [μ, labelCut, left_apply, mask_apply,hj]
    · simp [μ, labelCut, left_apply, mask_apply,hj]
      exact map_zero mean
  have he {I : Type} [Fintype I] (A : Op P.X I) :
      countNorm p (right P.K A (P.labelCut J x)) ≤ B * countNorm p (right P.K A x) := by
    rw [labelCut, ← left_right]
    exact (left_bound hp0 zero_le_one _ (fun y => (mask_norm hp0 J y).trans_eq (one_mul _).symm)
      _).trans (mul_le_mul_of_nonneg_right hb (countNorm_nonneg _ _))
  have hs (c : ℝ) :
      countNorm p (c • P.μ (P.labelCut J x)) ≤ B * countNorm p (c • P.μ x) := by
    rw [hμ, ← map_smul]
    exact (mask_norm hp0 _ _).trans (le_mul_of_one_le_left (countNorm_nonneg _ _) hb)
  cases w with
  | diff => exact he _
  | rest | coarse =>
    rw [letter, LinearMap.comp_apply, LinearMap.comp_apply, P.extend_norm hp0, P.extend_norm hp0]
    exact he _
  | scaled | trace =>
    rw [letter, LinearMap.comp_apply, LinearMap.comp_apply, P.pad_norm hp0, P.pad_norm hp0]
    exact hs _
  | marked =>
    simp only [letter, marked, LinearMap.comp_apply, hμ, P.pad_norm hp0, M,
      LinearMap.smul_apply, countNorm_smul hp0]
    rw [mul_left_comm B]
    exact mul_le_mul_of_nonneg_left (hB.mcut hp.covers hJ _) (norm_nonneg _)

lemma μ_trim (j : P.K) (V : Finset P.X) (x : P.Col → ℝ) :
    P.μ (P.trim j V x) = mean (mask V (fun t => x (j,t))) • Pi.single j 1 := by
  funext i
  by_cases h : i = j <;> simp [μ, trim_apply, h]
  exact map_zero mean

lemma D_trim (hB : F.Rules B) (hp : Valid F s p) {V : Finset P.X} (hV : P.ICut V)
    (j : P.K) (x : P.Col → ℝ) :
    countNorm p (P.D (P.trim j V x)) ≤ B * countNorm p (P.D x) := by
  obtain ⟨S, hS, he⟩ := hV
  have hv (y : P.X → ℝ) : put (mask V y) = mask S (put y) := by
    funext u
    by_cases hu : ∃ t, position t = u
    · obtain ⟨t,rfl⟩ := hu
      simp only [put, mask_apply, push_apply position_inj, he]
    · rw [put, mask_apply, push_zero hu, push_zero hu]
      simp
  have hp0 := F.W.pos hp.covers
  have hb : 1 ≤ B := by linarith [hB.large]
  rw [trim, LinearMap.comp_apply, D, labelCut, ← left_right]
  refine (left_bound hp0 zero_le_one _ (fun y => (mask_norm hp0 {j} y).trans_eq
    (one_mul _).symm) _).trans ?_
  rw [one_mul, countNorm_prod hp0, countNorm_prod hp0 (right _ _ x), ← Real.norm_of_nonneg
    (zero_le_one.trans hb), ← countNorm_smul hp0]
  apply countNorm_mono hp0
  intro i
  rw [Pi.smul_apply, smul_eq_mul, Real.norm_of_nonneg (countNorm_nonneg _ _),
    Real.norm_of_nonneg (mul_nonneg (zero_le_one.trans hb) (countNorm_nonneg _ _))]
  have hh := hB.dcut hp.covers hS (put (fun t => x (i,t)))
  rw [← hv] at hh
  exact hh

lemma marked_trim (hB : F.Rules B) (hp : Valid F s p)
    (j : P.K) (V : Finset P.X) (x : P.Col → ℝ) :
    countNorm p (P.letter p .marked (P.trim j V x)) ≤
      B * F.T P.k p * countNorm p (P.μ (P.trim j V x)) := by
  have hp0 := F.W.pos hp.covers
  simp only [letter, marked, M, LinearMap.comp_apply, P.pad_norm hp0, P.μ_trim,
    LinearMap.smul_apply, map_smul, countNorm_smul hp0, countNorm_unit hp0, mul_one]
  rw [Real.norm_of_nonneg (P.tscale_pos p).le]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (hB.unit hp.covers j) (P.tscale_pos p).le) (norm_nonneg _)) ?_
  exact le_of_eq (by ring)

lemma mean_scaled (hp : Valid F s p) (x : P.Col → ℝ) :
    Scale.P P.n P.a p * countNorm p (P.μ x) ≤ 12 * countNorm p x := by
  have he := P.scaled_bound hp x
  rwa [scaled, LinearMap.smul_apply, countNorm_smul (F.W.pos hp.covers),
    Real.norm_of_nonneg (P.pscale_pos p).le] at he

lemma point_D (hB : F.Rules B) (hp : Valid F s p) (x : P.Col → ℝ) (i : P.Col) :
    |x i| ≤ B * countNorm p (P.D x) := by
  let v (t : P.X) := x (i.1,t)
  have he := hB.point hp.covers (put v) (position i.2)
  rw [put, push_apply position_inj] at he
  exact he.trans (mul_le_mul_of_nonneg_left
    (countNorm_fiber (F.W.pos hp.covers) (P.D x) i.1) (by linarith [hB.large]))

lemma raw_trim (hB : F.Rules B) (hp : Valid F s p) (w : Letter) (hw : w ≠ .coarse)
    (j : P.K) (V : Finset P.X) (x : P.Col → ℝ) :
    countNorm p (P.letter p w (P.trim j V x)) ≤
      12*B * countNorm p (P.trim j V x) := by
  have hp0 := F.W.pos hp.covers
  have hb : 0 ≤ B := by linarith [hB.large]
  let y := P.trim j V x
  have hn := countNorm_nonneg p y
  have ht := (mul_le_mul_of_nonneg_right (P.tscale_le hp)
    (countNorm_nonneg _ _)).trans (P.mean_scaled hp y)
  cases w with
  | coarse => contradiction
  | rest =>
    rw [letter, LinearMap.comp_apply, P.extend_norm hp0]
    exact (P.R_bound hp _).trans (mul_le_mul_of_nonneg_right (by linarith [hB.large]) hn)
  | diff => exact (P.D_bound hp _).trans (mul_le_mul_of_nonneg_right (by linarith [hB.large]) hn)
  | scaled =>
    rw [letter, LinearMap.comp_apply, P.pad_norm hp0]
    exact (P.scaled_bound hp _).trans (mul_le_mul_of_nonneg_right (by linarith [hB.large]) hn)
  | trace =>
    rw [letter, LinearMap.comp_apply, P.pad_norm hp0, traceMean, LinearMap.smul_apply,
      countNorm_smul hp0, Real.norm_of_nonneg (P.tscale_pos p).le]
    exact ht.trans (mul_le_mul_of_nonneg_right (by linarith [hB.large]) hn)
  | marked =>
    refine (P.marked_trim hB hp _ _ _).trans ?_
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left ht hb).trans_eq (by ring)

lemma fixed_one (hB : F.Rules B) (hp : Valid F s p) (w : Letter) (hw : w ≠ .coarse)
    (j : P.K) (t : P.X) (x : P.Col → ℝ) :
    countNorm p (P.letter p w (P.trim j {t} x)) ≤ 12*B*B * countNorm p (P.D x) := by
  refine (P.raw_trim hB hp w hw _ _ _).trans ?_
  rw [trim_single, countNorm_strip (F.W.pos hp.covers), mul_assoc (12*B) B]
  exact mul_le_mul_of_nonneg_left (P.point_D hB hp _ _) (by linarith [hB.large])

end Setup
end SCSUpdate.Lattice
