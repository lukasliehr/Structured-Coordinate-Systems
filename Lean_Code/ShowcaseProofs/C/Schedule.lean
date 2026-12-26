module

public import Lean_Code.ShowcaseProofs.Basic

@[expose] public section

/-! Chronological packet indexing and the rounds of visits to the roots. -/

noncomputable section

open Filter Finset
open scoped Topology

namespace ShowcaseProofs

section Chronology

variable (size : ℕ → ℕ)

/-- The number of indices born strictly before block t. The singleton is block zero. -/
def blockOffset (t : ℕ) : ℕ := ∑ s ∈ range t, size s

@[simp] theorem blockOffset_zero : blockOffset size 0 = 0 := sum_range_zero _

theorem blockOffset_succ (t : ℕ) :
    blockOffset size (t + 1) = blockOffset size t + size t :=
  sum_range_succ _ _

variable {size}

theorem blockOffset_strictMono (hsize : ∀ t, 0 < size t) : StrictMono (blockOffset size) := by
  apply strictMono_nat_of_lt_succ
  intro t
  rw [blockOffset_succ]
  exact Nat.lt_add_of_pos_right (hsize t)

theorem exists_lt_blockOffset (hsize : ∀ t, 0 < size t) (n : ℕ) :
    ∃ t, n < blockOffset size (t + 1) :=
  ⟨n, (blockOffset_strictMono hsize).id_le (n + 1)⟩

/-- The unique block containing a chronological index. -/
def birthBlock (hsize : ∀ t, 0 < size t) (n : ℕ) : ℕ :=
  Nat.find (exists_lt_blockOffset hsize n)

theorem birthBlock_le_iff (hsize : ∀ t, 0 < size t) (n t : ℕ) :
    birthBlock hsize n ≤ t ↔ n < blockOffset size (t + 1) := by
  constructor
  · intro h
    exact (Nat.find_spec (exists_lt_blockOffset hsize n)).trans_le
      ((blockOffset_strictMono hsize).monotone (Nat.succ_le_succ h))
  · exact Nat.find_min' (exists_lt_blockOffset hsize n)

theorem blockOffset_birthBlock_le (hsize : ∀ t, 0 < size t) (n : ℕ) :
    blockOffset size (birthBlock hsize n) ≤ n := by
  unfold birthBlock
  generalize heq : Nat.find (exists_lt_blockOffset hsize n) = t
  cases t with
  | zero => simp
  | succ t =>
      apply le_of_not_gt
      exact Nat.find_min (exists_lt_blockOffset hsize n) (heq ▸ Nat.lt_succ_self t)

theorem birthBlock_eq_iff (hsize : ∀ t, 0 < size t) (n t : ℕ) :
    birthBlock hsize n = t ↔ blockOffset size t ≤ n ∧ n < blockOffset size (t + 1) := by
  constructor
  · intro h
    subst t
    exact ⟨blockOffset_birthBlock_le hsize n, (birthBlock_le_iff hsize n _).mp le_rfl⟩
  · rintro ⟨hlo, hhi⟩
    apply le_antisymm ((birthBlock_le_iff hsize n t).mpr hhi)
    apply le_of_not_gt
    intro hl
    exact (not_lt_of_ge hlo) (((birthBlock_le_iff hsize n _).mp le_rfl).trans_le
      ((blockOffset_strictMono hsize).monotone hl))

theorem card_le_size_of_birthBlock (hsize : ∀ t, 0 < size t) (t : ℕ) (s : Finset ℕ)
    (hs : ∀ i ∈ s, birthBlock hsize i = t) : s.card ≤ size t := by
  have hsub : s ⊆ Ico (blockOffset size t) (blockOffset size (t + 1)) := by
    intro i hi
    exact mem_Ico.mpr ((birthBlock_eq_iff hsize i t).mp (hs i hi))
  exact (card_le_card hsub).trans_eq (by rw [Nat.card_Ico, blockOffset_succ, Nat.add_sub_cancel_left])

/-- The dependent packet indices and the chronological indices are in bijection. -/
def blockIndexEquiv (hsize : ∀ t, 0 < size t) : (Σ t, Fin (size t)) ≃ ℕ where
  toFun j := blockOffset size j.1 + j.2
  invFun n :=
    ⟨birthBlock hsize n, ⟨n - blockOffset size (birthBlock hsize n), by
      have hn := (birthBlock_le_iff hsize n _).mp le_rfl
      rw [blockOffset_succ] at hn
      have hlo := blockOffset_birthBlock_le hsize n
      omega⟩⟩
  left_inv j := by
    rcases j with ⟨t, i⟩
    have ht : birthBlock hsize (blockOffset size t + i) = t :=
      (birthBlock_eq_iff hsize _ t).mpr ⟨Nat.le_add_right _ _, by
        rw [blockOffset_succ]
        exact Nat.add_lt_add_left i.isLt _⟩
    refine Sigma.ext ht ?_
    exact (Fin.heq_ext_iff (congrArg size ht)).mpr (by simp [ht])
  right_inv n := Nat.add_sub_of_le (blockOffset_birthBlock_le hsize n)

end Chronology

/-- Number of visits to each old root at the beginning of a round.
Round j introduces root j, with zero-based indexing. -/
structure VisitDepths (β : ℝ) where
  depth : ℕ → ℕ
  zero : depth 0 = 0
  strictMono : StrictMono depth
  decay : ∀ j, 3 * β ^ depth (j + 1) ≤ (1 / 2 : ℝ) ^ (j + 1)

theorem exists_visitDepths {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    Nonempty (VisitDepths β) := by
  have hnext (j m : ℕ) : ∃ d, m < d ∧ 3 * β ^ d ≤ (1 / 2 : ℝ) ^ (j + 1) := by
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0 hβ1).const_mul (3 : ℝ)
    rw [mul_zero] at ht
    have he := (tendsto_order.mp ht).2 _ (show 0 < (1 / 2 : ℝ) ^ (j + 1) by positivity)
    obtain ⟨d, hd⟩ := eventually_atTop.mp he
    exact ⟨max d (m + 1), (Nat.lt_succ_self m).trans_le (le_max_right _ _),
      (hd _ (le_max_left _ _)).le⟩
  let L : ℕ → ℕ := Nat.rec 0 (fun j m => Classical.choose (hnext j m))
  have hL (j : ℕ) : L j < L (j + 1) ∧ 3 * β ^ L (j + 1) ≤ (1 / 2 : ℝ) ^ (j + 1) :=
    Classical.choose_spec (hnext j (L j))
  exact ⟨⟨L, rfl, strictMono_nat_of_lt_succ (fun j => (hL j).1), fun j => (hL j).2⟩⟩

namespace VisitDepths

variable {β : ℝ} (D : VisitDepths β)

/-- Either the new root catches up on an earlier level or all current roots visit a new level. -/
def IsVisit (J : ℕ) (v : ℕ × ℕ) : Prop :=
  (v.1 = J ∧ v.2 < D.depth J) ∨
    (v.1 ≤ J ∧ D.depth J ≤ v.2 ∧ v.2 < D.depth (J + 1))

theorem isVisit_root_le {J v} (hv : D.IsVisit J v) : v.1 ≤ J := by
  rcases hv with h | h
  · exact h.1.le
  · exact h.1

theorem isVisit_level_lt {J v} (hv : D.IsVisit J v) : v.2 < D.depth (J + 1) := by
  rcases hv with h | h
  · exact h.2.trans (D.strictMono (Nat.lt_succ_self J))
  · exact h.2.2

theorem existsUnique_visitRound (v : ℕ × ℕ) : ∃! J, D.IsVisit J v := by
  have hex : ∃ J, v.1 ≤ J ∧ v.2 < D.depth (J + 1) := by
    refine ⟨max v.1 v.2, le_max_left _ _, ?_⟩
    exact (le_max_right v.1 v.2).trans_lt
      ((Nat.lt_succ_self _).trans_le (D.strictMono.id_le _))
  let J := Nat.find hex
  have hj : v.1 ≤ J ∧ v.2 < D.depth (J + 1) := Nat.find_spec hex
  have hV : D.IsVisit J v := by
    by_cases hlevel : v.2 < D.depth J
    · left
      refine ⟨le_antisymm hj.1 (le_of_not_gt ?_), hlevel⟩
      intro hroot
      have hJ : J - 1 + 1 = J := by omega
      have hlt : J - 1 < J := by omega
      apply Nat.find_min hex hlt
      rw [hJ]
      exact ⟨by omega, hlevel⟩
    · exact Or.inr ⟨hj.1, le_of_not_gt hlevel, hj.2⟩
  have hinj (i j : ℕ) (hij : i < j) (hi : D.IsVisit i v) (hj : D.IsVisit j v) : False := by
    have hr := (D.isVisit_root_le hi).trans_lt hij
    have hlevel := (D.isVisit_level_lt hi).trans_le (D.strictMono.monotone hij)
    rcases hj with hh | hh
    · exact hr.ne hh.1
    · exact (not_lt_of_ge hh.2.1) hlevel
  refine ⟨J, hV, fun J' hJ' => ?_⟩
  rcases lt_trichotomy J' J with h | h | h
  · exact (hinj J' J h hJ' hV).elim
  · exact h
  · exact (hinj J J' h hV hJ').elim

/-- Local size of round J, including the initial catch-up visits. -/
def roundSize (J : ℕ) : ℕ :=
  D.depth J + (J + 1) * (D.depth (J + 1) - D.depth J)

theorem roundSize_pos (J : ℕ) : 0 < D.roundSize J := by
  have h := D.strictMono (Nat.lt_succ_self J)
  unfold roundSize
  exact Nat.add_pos_right _ (Nat.mul_pos (Nat.succ_pos J) (Nat.sub_pos_of_lt h))

def roundVisit (J : ℕ) (i : ℕ) : ℕ × ℕ :=
  if i < D.depth J then (J, i)
  else ((i - D.depth J) % (J + 1), D.depth J + (i - D.depth J) / (J + 1))

theorem isVisit_roundVisit (J : ℕ) (i : Fin (D.roundSize J)) : D.IsVisit J (D.roundVisit J i) := by
  unfold roundVisit
  split_ifs with hi
  · exact Or.inl ⟨rfl, hi⟩
  · right
    have hdiff := i.isLt
    change (i : ℕ) < D.depth J + (J + 1) * (D.depth (J + 1) - D.depth J) at hdiff
    have hlt : (i : ℕ) - D.depth J < (J + 1) * (D.depth (J + 1) - D.depth J) := by omega
    have hdiv : ((i : ℕ) - D.depth J) / (J + 1) < D.depth (J + 1) - D.depth J :=
      (Nat.div_lt_iff_lt_mul (Nat.succ_pos J)).2 (by rwa [Nat.mul_comm])
    refine ⟨Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos J)), Nat.le_add_right _ _, ?_⟩
    change D.depth J + ((i : ℕ) - D.depth J) / (J + 1) < D.depth (J + 1)
    exact (Nat.add_lt_add_left hdiv _).trans_le
      (Nat.add_sub_of_le (D.strictMono (Nat.lt_succ_self J)).le).le

/-- The order within a round is catch-up, then levels with roots increasing within each level. -/
def roundVisitEquiv (J : ℕ) : Fin (D.roundSize J) ≃ {v : ℕ × ℕ // D.IsVisit J v} where
  toFun i := ⟨D.roundVisit J i, D.isVisit_roundVisit J i⟩
  invFun v := ⟨if v.1.2 < D.depth J then v.1.2
    else D.depth J + ((J + 1) * (v.1.2 - D.depth J) + v.1.1), by
      have hp := v.2
      split_ifs with hv
      · exact hv.trans_le (Nat.le_add_right _ _)
      · have ht := D.isVisit_level_lt hp
        have hroot := D.isVisit_root_le hp
        have hmul := Nat.mul_lt_mul_of_pos_left
          (show v.1.2 - D.depth J < D.depth (J + 1) - D.depth J by omega) (Nat.succ_pos J)
        have hstep := Nat.mul_le_mul_left (J + 1)
          (show (v.1.2 - D.depth J) + 1 ≤ D.depth (J + 1) - D.depth J by omega)
        rw [Nat.mul_add, Nat.mul_one] at hstep
        unfold roundSize
        omega⟩
  left_inv i := by
    apply Fin.ext
    change (if (D.roundVisit J i).2 < D.depth J then (D.roundVisit J i).2 else
      D.depth J + ((J + 1) * ((D.roundVisit J i).2 - D.depth J) + (D.roundVisit J i).1)) = i
    unfold roundVisit
    by_cases hi : (i : ℕ) < D.depth J
    · simp only [ite_eq_left hi]
    · rw [ite_eq_right hi]
      simp only [ite_eq_right (not_lt_of_ge (Nat.le_add_right _ _)),
        Nat.add_sub_cancel_left, Nat.div_add_mod]
      omega
  right_inv v := by
    apply Subtype.ext
    obtain ⟨⟨j, n⟩, hv⟩ := v
    have hr := D.isVisit_root_le hv
    change D.roundVisit J (if n < D.depth J then n else
      D.depth J + ((J + 1) * (n - D.depth J) + j)) = (j, n)
    unfold roundVisit
    by_cases hn : n < D.depth J
    · have hj : j = J := by
        rcases hv with hv | hv
        · exact hv.1
        · exact False.elim ((not_lt_of_ge hv.2.1) hn)
      simp [hn, hj]
    · have h := Nat.le_of_not_gt hn
      simp only [ite_eq_right hn, ite_eq_right (not_lt_of_ge (Nat.le_add_right _ _)), Nat.add_sub_cancel_left,
        Nat.mul_add_div (Nat.succ_pos J), Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hr),
        Nat.div_eq_of_lt (Nat.lt_succ_of_le hr), Nat.add_zero]
      congr 1
      omega



/-- Exhaustive chronological visit sequence, with each root/visit pair appearing once. -/
def stageVisit : ℕ ≃ ℕ × ℕ :=
  let e := Equiv.sigmaCongrRight (fun J => D.roundVisitEquiv J)
  let flat := blockIndexEquiv D.roundSize_pos
  flat.symm.trans (e.trans (Equiv.ofBijective (fun v => v.2.val) (by
    constructor
    · intro x y h
      change x.2.val = y.2.val at h
      obtain ⟨_, _, hu⟩ := D.existsUnique_visitRound y.2.val
      have hx : D.IsVisit x.1 y.2.val := h ▸ x.2.property
      exact Sigma.ext ((hu x.1 hx).trans (hu y.1 y.2.property).symm)
        (by
          have heq := (hu x.1 hx).trans (hu y.1 y.2.property).symm
          cases x with
          | mk x z =>
            cases y with
            | mk y w =>
              dsimp at heq h ⊢
              subst y
              exact heq_of_eq (Subtype.ext h))
    · intro v
      obtain ⟨J, hJ, _⟩ := D.existsUnique_visitRound v
      exact ⟨⟨J, ⟨v, hJ⟩⟩, rfl⟩)))


/-- Completed visits before position i of round J. The active root is
`(D.roundVisit J i).1`. -/
def visitsBefore (J i j : ℕ) : ℕ :=
  if i < D.depth J then
    if j < J then D.depth J else if j = J then i else 0
  else if j ≤ J then
    D.depth J + (i - D.depth J) / (J + 1) +
      if j < (i - D.depth J) % (J + 1) then 1 else 0
  else 0

def rootWeight (n : ℕ) (u : ℝ) : ℝ := 1 - (1 / 2 : ℝ) ^ n * (1 - u / 2)

private theorem rootWeight_mono (n : ℕ) {u v : ℝ} (h : u ≤ v) :
    rootWeight n u ≤ rootWeight n v := by
  unfold rootWeight
  nlinarith [mul_nonneg (show 0 ≤ (1 / 2 : ℝ) ^ n by positivity) (sub_nonneg.mpr h)]

private theorem rootWeight_one (n : ℕ) : rootWeight n 1 = rootWeight (n + 1) 0 := by
  unfold rootWeight
  rw [pow_succ]
  ring

private theorem rootWeight_zero_mono : Monotone (fun n => rootWeight n 0) := by
  intro i j hij
  have h := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hij
  unfold rootWeight
  linarith

def prefixWeight (J i j : ℕ) (u : ℝ) : ℝ :=
  rootWeight (D.visitsBefore J i j) (if j = (D.roundVisit J i).1 then u else 0)

theorem prefixWeight_bounds (J i j : ℕ) {u : ℝ} (h₀ : 0 ≤ u) (h₁ : u ≤ 1) :
    0 ≤ D.prefixWeight J i j u ∧ D.prefixWeight J i j u ≤ 1 := by
  let n := D.visitsBefore J i j
  let w := if j = (D.roundVisit J i).1 then u else 0
  have hw : 0 ≤ w ∧ w ≤ 1 := by
    dsimp [w]
    split_ifs <;> constructor <;> linarith
  have hpow0 : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
  have hpow1 := pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (n := n)
  change 0 ≤ rootWeight n w ∧ rootWeight n w ≤ 1
  unfold rootWeight
  constructor
  · nlinarith [mul_nonneg hpow0 hw.1]
  · nlinarith [mul_nonneg hpow0 (show 0 ≤ 1 - w / 2 by linarith)]

theorem prefixWeight_antitone (J i : ℕ) {u : ℝ} (h₀ : 0 ≤ u) (h₁ : u ≤ 1)
    {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ J) :
    D.prefixWeight J i k u ≤ D.prefixWeight J i j u := by
  have hj : j ≤ J := hjk.trans hk
  by_cases hi : i < D.depth J
  · by_cases he : j = k
    · subst k
      rfl
    · have hj' : j < J := (lt_of_le_of_ne hjk he).trans_le hk
      have hnj : j ≠ J := hj'.ne
      simp only [prefixWeight, roundVisit, ite_eq_left hi, visitsBefore, ite_eq_left hj', ite_eq_right hnj]
      by_cases hkj : k < J
      · simp only [ite_eq_left hkj, ite_eq_right hkj.ne, le_rfl]
      · have hkJ : k = J := le_antisymm hk (le_of_not_gt hkj)
        subst k
        simp only [lt_irrefl, ite_false, ite_true]
        calc
          rootWeight i u ≤ rootWeight i 1 := rootWeight_mono _ h₁
          _ = rootWeight (i + 1) 0 := rootWeight_one i
          _ ≤ _ := rootWeight_zero_mono (Nat.succ_le_of_lt hi)
  · let n := D.depth J + (i - D.depth J) / (J + 1)
    let a := (i - D.depth J) % (J + 1)
    have he (l : ℕ) (hl : l ≤ J) :
        D.prefixWeight J i l u =
          if l < a then rootWeight (n + 1) 0 else if l = a then rootWeight n u else rootWeight n 0 := by
      simp only [prefixWeight, roundVisit, ite_eq_right hi, visitsBefore, ite_eq_left hl]
      change rootWeight (n + if l < a then 1 else 0) (if l = a then u else 0) = _
      by_cases hla : l < a
      · simp [hla, hla.ne]
      · by_cases hEq : l = a <;> simp [hla, hEq]
    have hbot : rootWeight n 0 ≤ rootWeight n u := rootWeight_mono n h₀
    have htop : rootWeight n u ≤ rootWeight (n + 1) 0 := by
      rw [← rootWeight_one n]
      exact rootWeight_mono n h₁
    have hmid := hbot.trans htop
    rw [he k hk, he j hj]
    split_ifs <;> first | omega | exact le_rfl

theorem sum_olderRoot_decay (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (J i : ℕ) :
    3 * ∑ j ∈ range J, β ^ D.visitsBefore J i j ≤ 1 := by
  have hcount (j : ℕ) (hj : j < J) : D.depth J ≤ D.visitsBefore J i j := by
    unfold visitsBefore
    by_cases hi : i < D.depth J
    · simp [hi, hj]
    · rw [ite_eq_right hi, ite_eq_left hj.le]
      exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  rw [mul_sum]
  have hsum :
      ∑ j ∈ range J, 3 * β ^ D.visitsBefore J i j ≤ ∑ j ∈ range J, (1 / 2 : ℝ) ^ (j + 1) := by
    apply sum_le_sum
    intro j hj
    have hj' := mem_range.mp hj
    have hn := (D.strictMono.monotone (Nat.succ_le_of_lt hj')).trans (hcount j hj')
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hβ0 hβ1 hn) (by norm_num)).trans
      (D.decay j)
  have hgeom : ∑ j ∈ range J, (1 / 2 : ℝ) ^ (j + 1) = 1 - (1 / 2 : ℝ) ^ J := by
    clear hsum hcount
    induction J with
    | zero => norm_num
    | succ J ih =>
      rw [sum_range_succ, ih, pow_succ]
      ring
  exact hsum.trans (by rw [hgeom]; exact sub_le_self _ (by positivity))


theorem stageVisit_at_round (J : ℕ) (i : Fin (D.roundSize J)) :
    D.stageVisit (blockIndexEquiv D.roundSize_pos ⟨J, i⟩) = D.roundVisit J i := by
  simp only [stageVisit, Equiv.trans_apply, Equiv.symm_apply_apply,
    Equiv.sigmaCongrRight]
  rfl

theorem stageIndex_at_round {J : ℕ} {v : ℕ × ℕ} (hv : D.IsVisit J v) :
    D.stageVisit.symm v = blockOffset D.roundSize J +
      ((D.roundVisitEquiv J).symm ⟨v, hv⟩ : ℕ) := by
  apply D.stageVisit.injective
  rw [D.stageVisit.apply_symm_apply]
  change v = D.stageVisit (blockIndexEquiv D.roundSize_pos
    ⟨J, (D.roundVisitEquiv J).symm ⟨v, hv⟩⟩)
  rw [D.stageVisit_at_round]
  exact (congrArg Subtype.val ((D.roundVisitEquiv J).apply_symm_apply ⟨v, hv⟩)).symm

private theorem stageIndex_lt_of_round_lt {J J' : ℕ} {v v' : ℕ × ℕ}
    (hJ : J < J') (hv : D.IsVisit J v) (hv' : D.IsVisit J' v') :
    D.stageVisit.symm v < D.stageVisit.symm v' := by
  rw [D.stageIndex_at_round hv, D.stageIndex_at_round hv']
  have hi : (((D.roundVisitEquiv J).symm ⟨v, hv⟩) : ℕ) < D.roundSize J :=
    ((D.roundVisitEquiv J).symm ⟨v, hv⟩).isLt
  have hbound := (blockOffset_strictMono D.roundSize_pos).monotone (Nat.succ_le_of_lt hJ)
  rw [blockOffset_succ] at hbound
  omega

theorem stageIndex_first_strictMono : StrictMono (fun j => D.stageVisit.symm (j, 0)) := by
  have hV (J : ℕ) : D.IsVisit J (J, 0) := by
    by_cases h : 0 < D.depth J
    · exact Or.inl ⟨rfl, h⟩
    · exact Or.inr ⟨le_rfl, le_of_not_gt h,
        (Nat.zero_le _).trans_lt (D.strictMono (Nat.lt_succ_self J))⟩
  intro J J' hJ
  exact D.stageIndex_lt_of_round_lt hJ (hV J) (hV J')

theorem stageIndex_root_strictMono (j : ℕ) : StrictMono (fun n => D.stageVisit.symm (j, n)) := by
  intro n m hnm
  obtain ⟨J, hJ, _⟩ := D.existsUnique_visitRound (j, n)
  obtain ⟨J', hJ', _⟩ := D.existsUnique_visitRound (j, m)
  have hJJ : J ≤ J' := by
    by_contra! h
    have hroot := (D.isVisit_root_le hJ').trans_lt h
    have hlevel := (D.isVisit_level_lt hJ').trans_le
      (D.strictMono.monotone (Nat.succ_le_of_lt h))
    rcases hJ with hc | hl
    · exact hroot.ne hc.1
    · exact (not_lt_of_ge hl.2.1) (hnm.trans hlevel)
  by_cases h : J < J'
  · exact D.stageIndex_lt_of_round_lt h hJ hJ'
  · have he := le_antisymm hJJ (le_of_not_gt h)
    subst J'
    change D.stageVisit.symm (j, n) < D.stageVisit.symm (j, m)
    rw [D.stageIndex_at_round hJ, D.stageIndex_at_round hJ']
    apply Nat.add_lt_add_left
    change (if n < D.depth J then n else
      D.depth J + ((J + 1) * (n - D.depth J) + j)) <
      (if m < D.depth J then m else
      D.depth J + ((J + 1) * (m - D.depth J) + j))
    split_ifs with hn hm hm
    · exact hnm
    · omega
    · omega
    · exact Nat.add_lt_add_left (Nat.add_lt_add_right
        (Nat.mul_lt_mul_of_pos_left (by omega) (Nat.succ_pos J)) _) _

end VisitDepths


/-- Least unused priority is fair once every priority eventually stays available.
The priority is a natural number so only finitely many choices can delay it. -/
theorem surjective_of_least_unused (available : ℕ → ℕ → Prop) (choose : ℕ → ℕ)
    (hinj : Function.Injective choose)
    (havailable : ∀ k, ∃ T, ∀ t ≥ T, available t k)
    (hleast : ∀ t k, available t k → (∀ s < t, choose s ≠ k) → choose t ≤ k) :
    Function.Surjective choose := by
  intro k
  by_contra! h
  obtain ⟨T, hT⟩ := havailable k
  let f (i : Fin (k + 2)) : Fin (k + 1) :=
    ⟨choose (i + T), Nat.lt_succ_of_le (hleast _ _ (hT _ (Nat.le_add_left _ _)) (fun s _ => h s))⟩
  have hf : Function.Injective f := by
    intro i j heq
    have he := hinj (congrArg Fin.val heq)
    apply Fin.ext
    exact Nat.add_right_cancel he
  have hc := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fin] at hc
  omega

/-- Nonincreasing weights in [0,1] preserve the bound of the ordinary prefixes. -/
theorem weighted_root_prefix_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (v : ℕ → X) (w : ℕ → ℝ) (n : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (hprefix : ∀ m ≤ n + 1, ‖∑ i ∈ range m, v i‖ ≤ M)
    (hstep : ∀ i < n, w (i + 1) ≤ w i) (hw0 : w 0 ≤ 1) (hwn : 0 ≤ w n) :
    ‖∑ i ∈ range (n + 1), w i • v i‖ ≤ M := by
  have he :
      (∑ i ∈ range (n + 1), w i • v i) =
        w n • (∑ i ∈ range (n + 1), v i) +
          ∑ i ∈ range n, (w i - w (i + 1)) • ∑ j ∈ range (i + 1), v j := by
    rw [sum_range_by_parts, Nat.add_sub_cancel, sub_eq_add_neg, ← sum_neg_distrib]
    congr 1
    exact sum_congr rfl (fun i _ => by rw [← neg_smul, neg_sub])
  rw [he]
  apply (norm_add_le _ _).trans
  have htail : ‖∑ i ∈ range n, (w i - w (i + 1)) • ∑ j ∈ range (i + 1), v j‖ ≤
      (w 0 - w n) * M := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ i ∈ range n, (w i - w (i + 1)) * M := by
        apply sum_le_sum
        intro i hi
        have hm := mem_range.mp hi
        have hwi := sub_nonneg.mpr (hstep i hm)
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hwi]
        exact mul_le_mul_of_nonneg_left (hprefix _ (by omega)) hwi
      _ = (w 0 - w n) * M := by rw [← sum_mul, sum_range_sub']
  have hhead : ‖w n • ∑ i ∈ range (n + 1), v i‖ ≤ w n * M := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hwn]
    exact mul_le_mul_of_nonneg_left (hprefix _ le_rfl) hwn
  calc
    _ ≤ w n * M + (w 0 - w n) * M := add_le_add hhead htail
    _ = w 0 * M := by ring
    _ ≤ M := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hw0 hM

end ShowcaseProofs
