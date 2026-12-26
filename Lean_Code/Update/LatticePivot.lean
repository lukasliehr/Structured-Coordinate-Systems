module

public import Lean_Code.Update.LatticeMasks

@[expose] public section

/-!
# Site cuts

At a fixed label tuple a box has a distinguished site j. Every preceding
site is restricted to one value. At j we need a bound by the full input
norm. On the remaining sites the mean carries only its trace weight.
-/

noncomputable section
namespace SCSUpdate.Lattice
open Finset Sites
namespace Setup
variable {F : Scale} {s ε p B H : ℝ} (P : Setup F s ε) {r : ℕ}

def tailSize (p : ℝ) (x : P.Col → ℝ) :=
  countNorm p (P.R x) + F.T P.k p * countNorm p (P.μ x)

def pivotSize (p : ℝ) (j i : P.Dims) (x : P.Col → ℝ) :=
  if i < j then countNorm p (P.D x) else
  if i = j then countNorm p x else P.tailSize p x

lemma tail_in (hp : Valid F s p) {T : Finset P.Dims} {i : P.Dims} (hi : i ∈ T)
    (v : P.Grid → ℝ) :
    P.tailSize p (P.synth T i v) = F.T P.k p * countNorm p (P.unpad v) := by
  rw [tailSize, P.split_synth_zero hi, P.μ_synth hi, countNorm_zero (F.W.pos hp.covers), zero_add]

lemma tail_out (hp : Valid F s p) {T : Finset P.Dims} {i : P.Dims} (hi : i ∉ T)
    (v : P.Grid → ℝ) (hv : P.correct T i v = v) :
    P.tailSize p (P.synth T i v) ≤ 13 * countNorm p v := by
  have he := P.μ_correct_out hi v
  rw [hv] at he
  rw [tailSize, he, countNorm_zero (F.W.pos hp.covers), mul_zero, add_zero, synth, ite_eq_right hi]
  exact (P.R_bound hp _).trans (mul_le_mul_of_nonneg_left (P.restrict_norm (F.W.pos hp.covers) _)
    (by norm_num))

lemma pivot_restore_out (hB : F.Rules B) (hp : Valid F s p) {T : Finset P.Dims}
    {i : P.Dims} (hi : i ∉ T) (j : P.Dims)
    (v : P.Grid → ℝ) (hv : P.correct T i v = v) :
    P.pivotSize p j i (P.synth T i v) ≤ (B+2) * countNorm p v := by
  have hv' : countNorm p (P.synth T i v) ≤ countNorm p v := by
    rw [synth, ite_eq_right hi]
    exact P.restrict_norm (F.W.pos hp.covers) _
  unfold pivotSize
  split
  · exact (P.D_bound hp _).trans ((mul_le_mul_of_nonneg_left hv' (by norm_num : (0:ℝ) ≤ 2)).trans
      (mul_le_mul_of_nonneg_right (by linarith [hB.large]) (countNorm_nonneg _ _)))
  split
  · exact hv'.trans (le_mul_of_one_le_left (countNorm_nonneg _ _) (by linarith [hB.large]))
  · exact (P.tail_out hp hi v hv).trans
      (mul_le_mul_of_nonneg_right (by linarith [hB.large]) (countNorm_nonneg _ _))

lemma pivot_restore_in (hB : F.Rules B) (hp : Valid F s p) {T : Finset P.Dims}
    {i : P.Dims} (hi : i ∈ T) {j : P.Dims} (hne : i ≠ j) (v : P.Grid → ℝ) :
    P.pivotSize p j i (P.synth T i v) ≤ (B+2) * (F.T P.k p * countNorm p (P.unpad v)) := by
  unfold pivotSize
  split
  · rw [synth, ite_eq_left hi, LinearMap.comp_apply, ← mul_assoc]
    exact P.D_fill hB hp _
  rw [P.tail_in hp hi]
  exact le_mul_of_one_le_left (mul_nonneg (P.tscale_pos p).le (countNorm_nonneg _ _))
    (by linarith [hB.large])

lemma pivot_mag (hB : F.Rules B) (hp : Valid F s p) {T : Finset P.Dims}
    {j : P.Dims} (hj : j ∉ T) (i : P.Dims) (v : P.Grid → ℝ) (hv : P.correct T i v = v) :
    P.pivotSize p j i (P.synth T i v) ≤ 2*(B+2) * countNorm p (P.mag p T i v) := by
  have hb : 0 ≤ B+2 := by linarith [hB.large]
  by_cases hi : i ∈ T
  · have hne : i ≠ j := fun h => hj (h ▸ hi)
    exact (P.pivot_restore_in hB hp hi hne v).trans
      ((mul_le_mul_of_nonneg_left (P.mag_lower hp hi v) hb).trans_eq (by ring))
  · rw [mag, ite_eq_right hi, LinearMap.id_apply]
    exact (P.pivot_restore_out hB hp hi j v hv).trans
      (mul_le_mul_of_nonneg_right (by linarith) (countNorm_nonneg _ _))

lemma pivot_base (hB : F.Rules B) (hp : Valid F s p)
    {T : Finset P.Dims} {j l : P.Dims} (hj : j ∈ T) (hl : First (F := F) T l)
    (i : P.Dims) (v : P.Grid → ℝ) (hv : P.correct T i v = v) :
    P.pivotSize p j i (P.synth T i v) ≤
      (2*(B+2) * (if i = j then P.boost p else 1)) * countNorm p (P.base p T l i v) := by
  have hp0 := F.W.pos hp.covers
  have hb : 1 ≤ B+2 := by linarith [hB.large]
  have hb' := zero_le_one.trans hb
  by_cases hi : i ∈ T
  · rw [P.base_in hp hl hi]
    by_cases h : i = j
    · subst i
      rw [pivotSize, ite_eq_right (lt_irrefl _), ite_eq_left rfl, ite_eq_left rfl, synth, ite_eq_left hj,
        LinearMap.comp_apply, boost, mul_assoc (2*(B+2)), ← mul_assoc (_ / _),
        div_mul_cancel₀ _ (P.tscale_pos p).ne']
      have he : countNorm p (P.fill (P.unpad v)) =
          countNorm p (P.unpad v) * countNorm p (profile (n:=P.n) (a:=P.a)) :=
        countNorm_pure p (P.unpad v) profile
      rw [he, mul_comm]
      exact (mul_le_mul (profile_norm hp0) (P.unpad_norm hp0 _) (countNorm_nonneg _ _)
        (P.pscale_pos p).le).trans (le_mul_of_one_le_left
          (mul_nonneg (P.pscale_pos p).le (countNorm_nonneg p v)) (by linarith))
    rw [ite_eq_right h, mul_one]
    exact (P.pivot_restore_in hB hp hi h v).trans
      (mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left (P.unpad_norm hp0 _) (P.tscale_pos p).le)
        (mul_nonneg (P.tscale_pos p).le (countNorm_nonneg _ _)) (by linarith))
  · have hne : i ≠ j := fun h => hi (h.symm ▸ hj)
    rw [ite_eq_right hne, mul_one]
    by_cases h : i < l
    · have he := P.D_synth_correct hi v
      rw [hv] at he
      rw [pivotSize, ite_eq_left (h.trans_le (hl.2 _ hj)), he, base, ite_eq_left h]
      exact le_mul_of_one_le_left (countNorm_nonneg _ _) (by linarith)
    rw [P.base_out (not_lt.mp h) hi]
    exact (P.pivot_restore_out hB hp hi j v hv).trans
      (mul_le_mul_of_nonneg_right (by linarith) (countNorm_nonneg _ _))

def pivotLoss (F : Scale) (B : ℝ) : ℝ :=
  (2*(B+2))^F.d * (27*B+48)^F.d

lemma pivot_loss_ge (hB : F.Rules B) : (2*(B+2))^F.d ≤ pivotLoss F B := by
  have hb := hB.large
  exact le_mul_of_one_le_right (pow_nonneg (by linarith) _) (one_le_pow₀ (by linarith))

lemma pivot_component (hB : F.Rules B) (hp : Valid F s p) (j : P.Dims)
    (A : P.Dims → Op P.Col P.Grid) (C : P.Dims → ℝ) (hc : ∀ i, 0 ≤ C i)
    (ha : ∀ i v, countNorm p (A i v) ≤ C i * P.pivotSize p j i v)
    (σ : Fin r → ℝ) (H : ℝ) (x : P.Input r → ℝ) (T : Finset P.Dims) :
    countNorm p (left (tensor A) (Fin r) (left (P.restore T) (Fin r)
      (left (P.component T) (Fin r) x))) ≤
      (∏ i, C i) * pivotLoss F B * P.W σ p H x := by
  have hb : 0 ≤ 2*(B+2) := by linarith [hB.large]
  have hw := P.W_nonneg σ p H x
  have hC := prod_nonneg (s := univ) (fun i _ => hc i)
  by_cases hj : j ∈ T
  swap
  · have he := P.tensor_local_left hp T A (P.mag p T) (fun i => C i * (2*(B+2)))
      (fun i => mul_nonneg (hc i) hb) (fun i v hv =>
        (ha i _).trans ((mul_le_mul_of_nonneg_left (P.pivot_mag hB hp hj i v hv) (hc i)).trans_eq
          (mul_assoc _ _ _).symm)) x
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin] at he
    exact he.trans (mul_le_mul (mul_le_mul_of_nonneg_left (pivot_loss_ge hB) hC)
      (P.mag_read p H T x) (countNorm_nonneg _ _) (mul_nonneg hC ((pow_nonneg hb _).trans
        (pivot_loss_ge hB))))
  let l := T.min' ⟨j,hj⟩
  have hl : First (F := F) T l := ⟨T.min'_mem _, fun i hi => T.min'_le i hi⟩
  have hu := zero_le_one.trans (P.boost_one hp)
  have he := P.tensor_local_left hp T A (P.base p T l)
    (fun i => C i * (2*(B+2) * (if i = j then P.boost p else 1)))
    (fun i => mul_nonneg (hc i) (mul_nonneg hb (by split <;> positivity)))
    (fun i v hv => (ha i _).trans
      ((mul_le_mul_of_nonneg_left (P.pivot_base hB hp hj hl i v hv) (hc i)).trans_eq
        (mul_assoc _ _ _).symm)) x
  rw [prod_mul_distrib, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
    prod_ite_eq' univ j, ite_eq_left (mem_univ j)] at he
  have hg := P.guard_read hB hp (σ:=σ) H hl x
  rw [P.guardMag_base hl] at hg
  have heq : left (P.boost p • tensor (P.base p T l)) (Fin r)
        (left (P.component T) (Fin r) x) =
      P.boost p • left (tensor (P.base p T l)) (Fin r) (left (P.component T) (Fin r) x) := rfl
  rw [heq, countNorm_smul (F.W.pos hp.covers), Real.norm_of_nonneg hu] at hg
  exact he.trans (by
    unfold pivotLoss
    linarith only [mul_le_mul_of_nonneg_left hg (mul_nonneg hC (pow_nonneg hb F.d))])

lemma pivot_bound (hB : F.Rules B) (hp : Valid F s p) (j : P.Dims)
    (A : P.Dims → Op P.Col P.Grid) (C : P.Dims → ℝ) (hc : ∀ i, 0 ≤ C i)
    (ha : ∀ i v, countNorm p (A i v) ≤ C i * P.pivotSize p j i v)
    (σ : Fin r → ℝ) (H : ℝ) (x : P.Input r → ℝ) :
    countNorm p (left (tensor A) (Fin r) x) ≤
      numFaces F * ((∏ i, C i) * pivotLoss F B) * P.W σ p H x := by
  conv_lhs => rw [← P.left_decompose x, map_sum]
  refine (countNorm_sum_le (F.W.one_lt hp.covers).le _ _).trans ?_
  refine (sum_le_card_nsmul _ _ _
    (fun T _ => P.pivot_component hB hp j A C hc ha σ H x T)).trans_eq ?_
  rw [card_univ, nsmul_eq_mul, ← mul_assoc]

end Setup
end SCSUpdate.Lattice
