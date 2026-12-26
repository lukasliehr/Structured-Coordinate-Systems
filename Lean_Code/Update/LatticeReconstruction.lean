module

public import Lean_Code.Update.LatticeSymbols

@[expose] public section

/-!
# Simultaneous reconstruction from finite product measurements

Every measurement is invertible, but its inverse alone need not control a
second measurement. We maintain one tentative reconstruction per measurement
and grow the set of measurements controlled by all of them. At each step a
pairwise weighted average of two such reconstructions controls both of their
distinguished measurements, and keeps control of all earlier measurements.
-/

noncomputable section
namespace SCSUpdate.Lattice
open Finset ShowcaseProofs.D

section Relations
variable {k L : ℕ} [NeZero L] {G : Type} [AddCommGroup G]
  {π : Grid k L →+ G} (hπ : Function.Surjective π)

lemma quotientAct_comm {m n : Symbol k} (hm : Smooth m) (hn : Smooth n) (x : G → ℂ) :
    quotientAct hπ m (quotientAct hπ n x) = quotientAct hπ n (quotientAct hπ m x) := by
  have he : (act (L := L) m).comp (act n) = (act n).comp (act m) := by
    apply act_ext
    intro u
    rw [LinearMap.comp_apply, LinearMap.comp_apply, act_char hn, act_char hm, map_smul,
      map_smul, act_char hm, act_char hn, smul_smul, smul_smul, mul_comm]
  apply hπ.injective_comp_right
  simp only [quotientAct_lift hπ hm, quotientAct_lift hπ hn]
  exact LinearMap.congr_fun he _

lemma quotientAct_inverse {m n : Symbol k} (hm : Smooth m) (hn : Smooth n)
    (h : ∀ t, m t * n t = 1) (x : G → ℂ) :
    quotientAct hπ m (quotientAct hπ n x) = x := by
  have he : (act (L := L) m).comp (act n) = LinearMap.id := by
    apply act_ext
    intro u
    rw [LinearMap.comp_apply, act_char hn, map_smul, act_char hm, smul_smul, mul_comm,
      h, one_smul, LinearMap.id_apply]
  apply hπ.injective_comp_right
  simp only [quotientAct_lift hπ hm, quotientAct_lift hπ hn]
  exact LinearMap.congr_fun he _

lemma quotientAct_add {m n : Symbol k} (hm : Smooth m) (hn : Smooth n)
    (h : ∀ t, m t + n t = 1) (x : G → ℂ) :
    quotientAct hπ m x + quotientAct hπ n x = x := by
  have he : act (L := L) m + act n = LinearMap.id := by
    apply act_ext
    intro u
    rw [LinearMap.add_apply, act_char hm, act_char hn, ← add_smul, h, one_smul,
      LinearMap.id_apply]
  apply hπ.injective_comp_right
  change (quotientAct hπ m x ∘ π) + (quotientAct hπ n x ∘ π) = x ∘ π
  rw [quotientAct_lift hπ hm, quotientAct_lift hπ hn]
  exact LinearMap.congr_fun he _

lemma quotientAct_cross {m n f g : Symbol k} (hm : Smooth m) (hn : Smooth n)
    (hf : Smooth f) (hg : Smooth g) (h : ∀ t, m t * n t = f t * g t) (x : G → ℂ) :
    quotientAct hπ m (quotientAct hπ n x) = quotientAct hπ f (quotientAct hπ g x) := by
  have he : (act (L := L) m).comp (act n) = (act f).comp (act g) := by
    apply act_ext
    intro u
    rw [LinearMap.comp_apply, LinearMap.comp_apply, act_char hn, act_char hg, map_smul,
      map_smul, act_char hm, act_char hf, smul_smul, smul_smul, mul_comm, h, mul_comm]
  apply hπ.injective_comp_right
  simp only [quotientAct_lift hπ hm, quotientAct_lift hπ hn, quotientAct_lift hπ hf,
    quotientAct_lift hπ hg]
  exact LinearMap.congr_fun he _

end Relations

section Pair
variable {k : ℕ} (N : Fin k → ℕ) [∀ i, NeZero (N i)] (w v : Fin k → ℝ) (a b : ℝ)

lemma weight_add (t : UnitAddTorus (Fin k)) :
    weight N (v-w) (b-a) t + weight N (w-v) (a-b) t = 1 := by
  have hn : positiveSymbol N w a t + positiveSymbol N v b t ≠ 0 := by
    change (Real.exp _ : ℂ) + (Real.exp _ : ℂ) ≠ 0
    rw [← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  apply mul_right_cancel₀ hn
  rw [add_mul, weight_mul, add_comm (positiveSymbol N w a t) (positiveSymbol N v b t), weight_mul, one_mul, add_comm]

lemma weight_cross (t : UnitAddTorus (Fin k)) :
    positiveSymbol N w a t * weight N (w-v) (a-b) t =
      weight N (v-w) (b-a) t * positiveSymbol N v b t := by
  have hw := weight_mul N w a v b t
  have he := weight_add N w v a b t
  linear_combination positiveSymbol N w a t * he - hw

end Pair

section Abstract
variable {I G : Type} [Fintype I] [Fintype G] {p C : ℝ}

/-- The input is a tuple of arrays, with one slot per measurement. -/
def dataNorm (p : ℝ) (y : I → G → ℂ) : ℝ := ∑ i, countNorm p (y i)

/-- A family decoder on arbitrary data, measured after applying each operator. -/
def Decoder (A : I → Module.End ℂ (G → ℂ)) (p C : ℝ) : Prop :=
  ∃ D : (I → G → ℂ) →ₗ[ℂ] (G → ℂ), (∀ x, D (fun i => A i x) = x) ∧
    ∀ y i, countNorm p (A i (D y)) ≤ C * dataNorm p y

lemma decoder_of_pairs [Nonempty I] (hp : 1 ≤ p)
    (A B : I → Module.End ℂ (G → ℂ)) (P : I → I → Module.End ℂ (G → ℂ))
    (hAB : ∀ i x, A i (B i x) = x) (hBA : ∀ i x, B i (A i x) = x)
    (hP : ∀ i j x, P i j x + P j i x = x)
    (hcomm : ∀ i j l x, A l (P i j x) = P i j (A l x))
    (hcross : ∀ i j x, A i (P j i x) = P i j (A j x))
    (hC : 0 ≤ C) (hbound : ∀ i j x, countNorm p (P i j x) ≤ C * countNorm p x) :
    Decoder A p ((2*C) ^ Fintype.card I) := by
  classical
  have aux (s : Finset I) (i : I) :
      ∃ D : (I → G → ℂ) →ₗ[ℂ] (G → ℂ), (∀ x, D (fun l => A l x) = x) ∧
        ∀ y l, l = i ∨ l ∈ s →
          countNorm p (A l (D y)) ≤ (2*C) ^ s.card * dataNorm p y := by
    induction s using Finset.induction_on generalizing i with
    | empty =>
      refine ⟨(B i).comp (LinearMap.proj i), hBA i, ?_⟩
      intro y l hl
      obtain rfl : l = i := hl.resolve_right (notMem_empty _)
      change countNorm p (A l (B l (y l))) ≤ _
      rw [hAB, card_empty, pow_zero, one_mul]
      exact single_le_sum (f := fun i => countNorm p (y i))
        (fun i _ => countNorm_nonneg _ _) (mem_univ l)
    | @insert j s hj ih =>
      obtain ⟨D, hD, hDi⟩ := ih i
      obtain ⟨E, hE, hEj⟩ := ih j
      refine ⟨(P i j).comp D + (P j i).comp E, ?_, ?_⟩
      · intro x
        rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, hD, hE, hP]
      intro y l hl
      have h₁ : countNorm p (A l (P i j (D y))) ≤ C * ((2*C) ^ s.card * dataNorm p y) := by
        rcases hl with h | h
        · rw [hcomm]
          exact (hbound _ _ _).trans (mul_le_mul_of_nonneg_left (hDi y l (.inl h)) hC)
        rcases mem_insert.mp h with rfl | h
        · rw [hcross]
          exact (hbound _ _ _).trans (mul_le_mul_of_nonneg_left (hDi y i (.inl rfl)) hC)
        · rw [hcomm]
          exact (hbound _ _ _).trans (mul_le_mul_of_nonneg_left (hDi y l (.inr h)) hC)
      have h₂ : countNorm p (A l (P j i (E y))) ≤ C * ((2*C) ^ s.card * dataNorm p y) := by
        rcases hl with rfl | h
        · rw [hcross]
          exact (hbound _ _ _).trans (mul_le_mul_of_nonneg_left (hEj y j (.inl rfl)) hC)
        · rw [hcomm]
          exact (hbound _ _ _).trans (mul_le_mul_of_nonneg_left (hEj y l (mem_insert.mp h)) hC)
      rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, map_add, card_insert_of_notMem hj,
        pow_succ]
      exact ((countNorm_add_le hp _ _).trans (add_le_add h₁ h₂)).trans_eq (by ring)
  obtain ⟨D, hD, h⟩ := aux univ (Classical.arbitrary I)
  exact ⟨D, hD, fun y i => h y i (.inr (mem_univ i))⟩

end Abstract

/-- Reconstruction for arbitrary positive product symbols. The powers are fixed,
while every scalar normalization, cycle length and exponent in the window may vary. -/
theorem exists_decoder (W : Window) {k : ℕ} [NeZero k] {I : Type} [Fintype I] [Nonempty I]
    (w : I → Fin k → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : Fin k → ℕ} [∀ i, NeZero (N i)], (∀ i, 2 ≤ N i) →
      ∀ {L : ℕ} [NeZero L] {G : Type} [AddCommGroup G] [Fintype G]
        {π : Grid k L →+ G} (hπ : Function.Surjective π) (a : I → ℝ) (p : ℝ), W.covers p →
        Decoder (fun i => quotientAct hπ (positiveSymbol N (w i) (a i))) p C := by
  choose D hD h using fun i j => exists_weight_bound W (w j - w i)
  let B := ∑ i, ∑ j, D i j
  have hB : 0 ≤ B := sum_nonneg fun i _ => sum_nonneg fun j _ => (hD i j).le
  have hle (i j : I) : D i j ≤ B :=
    (single_le_sum (f := D i) (fun l _ => (hD i l).le) (mem_univ j)).trans
      (single_le_sum (f := fun i => ∑ j, D i j)
        (fun i _ => sum_nonneg fun j _ => (hD i j).le) (mem_univ i))
  refine ⟨(2*B) ^ Fintype.card I, by positivity, ?_⟩
  intro N _ hN L _ G _ _ π hπ a p hp
  let A (i : I) := quotientAct hπ (positiveSymbol N (w i) (a i))
  let A' (i : I) := quotientAct hπ (positiveSymbol N (-(w i)) (-(a i)))
  let P (i j : I) := quotientAct hπ (weight N (w j - w i) (a j - a i))
  refine decoder_of_pairs (W.one_lt hp).le A A' P ?_ ?_ ?_ ?_ ?_ hB ?_
  · intro i
    exact quotientAct_inverse hπ (positiveSymbol_smooth _ _ _) (positiveSymbol_smooth _ _ _)
      (fun t => (mul_comm _ _).trans (positiveSymbol_inverse N (w i) (a i) t))
  · intro i
    exact quotientAct_inverse hπ (positiveSymbol_smooth _ _ _) (positiveSymbol_smooth _ _ _)
      (positiveSymbol_inverse N (w i) (a i))
  · intro i j
    exact quotientAct_add hπ (weight_smooth _ _ _) (weight_smooth _ _ _)
      (weight_add N (w i) (w j) (a i) (a j))
  · intro i j l
    exact quotientAct_comm hπ (positiveSymbol_smooth _ _ _) (weight_smooth _ _ _)
  · intro i j
    exact quotientAct_cross hπ (positiveSymbol_smooth _ _ _) (weight_smooth _ _ _)
      (weight_smooth _ _ _) (positiveSymbol_smooth _ _ _) (weight_cross N (w i) (w j) (a i) (a j))
  · intro i j x
    exact (h i j hN hπ (a j - a i) p hp x).trans
      (mul_le_mul_of_nonneg_right (hle i j) (countNorm_nonneg _ _))

end SCSUpdate.Lattice
