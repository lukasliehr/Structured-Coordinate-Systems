module

public import Lean_Code.ShowcaseProofs.D.StageReferenceProjection

@[expose] public section

/-! Convert whole-block and within-block prefix bounds into the chronological basis. -/

noncomputable section
open Finset Set StructuredBases
open scoped ENNReal

namespace ShowcaseProofs.D

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def stageReferenceAtom {N : ℕ → ℕ} (hN : ∀ j, 0 < N j)
    (Φ : ∀ j, (Fin (N j) → ℝ) →ₗ[ℝ] E) (n : ℕ) : E :=
  let i := (blockIndexEquiv hN).symm n
  Φ i.1 (Pi.single i.2 1)

theorem stageReferenceAtom_apply_block {N : ℕ → ℕ} (hN : ∀ j, 0 < N j)
    (Φ : ∀ j, (Fin (N j) → ℝ) →ₗ[ℝ] E) (j : ℕ) (i : Fin (N j)) :
    stageReferenceAtom hN Φ (blockIndexEquiv hN ⟨j,i⟩) = Φ j (Pi.single i 1) := by
  unfold stageReferenceAtom
  rw [Equiv.symm_apply_apply]

private def referenceTruncate {n : ℕ} (k : ℕ) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun := truncate k
  map_add' b c := by ext i; by_cases h : (i : ℕ) < k <;> simp [truncate,h]
  map_smul' a b := by ext i; by_cases h : (i : ℕ) < k <;> simp [truncate,h]

private theorem truncate_single {n : ℕ} (k : ℕ) (i : Fin n) :
    truncate k (Pi.single i (1 : ℝ)) = if (i : ℕ) < k then Pi.single i 1 else 0 := by
  funext l
  by_cases h : l = i
  · subst l
    by_cases hi : (i : ℕ) < k <;> simp [truncate,hi]
  · by_cases hi : (i : ℕ) < k <;> by_cases hl : (l : ℕ) < k <;>
      simp [truncate,hi,hl,Pi.single_eq_of_ne h]

private def localReferencePrefix {n : ℕ} {C : ℝ} (_hC : 0 ≤ C)
    (Φ : (Fin n → ℝ) →ₗ[ℝ] E) (hΦ : Function.Injective Φ) (k : ℕ) (_hk : k ≤ n)
    (hbound : ∀ b, ‖Φ (truncate k b)‖ ≤ C * ‖Φ b‖) :
    LinearMap.range Φ →L[ℝ] E := by
  let A := LinearEquiv.ofInjective Φ hΦ
  let T := (Φ.comp (referenceTruncate k)).comp A.symm.toLinearMap
  refine T.mkContinuous C (fun y => ?_)
  change ‖Φ (truncate k (A.symm y))‖ ≤ _
  exact (hbound (A.symm y)).trans_eq (by
    rw [show Φ (A.symm y) = y.val from congrArg Subtype.val (A.apply_symm_apply y)]
    rfl)

private theorem localReferencePrefix_apply {n : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (Φ : (Fin n → ℝ) →ₗ[ℝ] E) (hΦ : Function.Injective Φ) (k : ℕ) (hk : k ≤ n)
    (hbound : ∀ b, ‖Φ (truncate k b)‖ ≤ C * ‖Φ b‖) (b : Fin n → ℝ) :
    localReferencePrefix hC Φ hΦ k hk hbound ⟨Φ b, LinearMap.mem_range_self Φ b⟩ =
      Φ (truncate k b) := by
  change Φ (truncate k ((LinearEquiv.ofInjective Φ hΦ).symm ((LinearEquiv.ofInjective Φ hΦ) b))) = _
  rw [LinearEquiv.symm_apply_apply]

section Reference

variable {N : ℕ → ℕ} {C K : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hN : ∀ j, 0 < N j) (Φ : ∀ j, (Fin (N j) → ℝ) →ₗ[ℝ] E)
    (hΦ : ∀ j, Function.Injective (Φ j))
    (whole : ℕ → E →L[ℝ] E) (hwhole : ∀ n, ‖whole n‖ ≤ K)
    (hwhole_apply : ∀ n j b, whole n (Φ j b) = if j < n then Φ j b else 0)
    (hlocal : ∀ j k, k ≤ N j → ∀ b, ‖Φ j (truncate k b)‖ ≤ C * ‖Φ j b‖)


def stageBlockExtraction (j : ℕ) : E →L[ℝ] E := whole (j+1) - whole j

include hwhole_apply in
theorem stageBlockExtraction_apply_block (j i : ℕ) (b : Fin (N i) → ℝ) :
    stageBlockExtraction whole j (Φ i b) = if i = j then Φ i b else 0 := by
  classical
  change whole (j+1) (Φ i b) - whole j (Φ i b) = _
  rw [hwhole_apply, hwhole_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h, h.trans (Nat.lt_succ_self j), h.ne]
  · simp
  · simp [Nat.not_lt_of_ge h, h.not_gt, h.ne']

include hwhole in
theorem stageBlockExtraction_norm (j : ℕ) : ‖stageBlockExtraction whole j‖ ≤ 2*K := by
  exact (norm_sub_le _ _).trans ((add_le_add (hwhole _) (hwhole _)).trans_eq (two_mul K).symm)

include hwhole hwhole_apply in
theorem stageBlockExtraction_finite_bound (n : ℕ) (b : ∀ j, Fin (N j) → ℝ) {j : ℕ} (hj : j < n) :
    ‖Φ j (b j)‖ ≤ 2*K * ‖∑ i ∈ range n, Φ i (b i)‖ := by
  classical
  have he : stageBlockExtraction whole j (∑ i ∈ range n, Φ i (b i)) = Φ j (b j) := by
    rw [map_sum]
    simp_rw [stageBlockExtraction_apply_block Φ whole hwhole_apply]
    rw [sum_eq_single_of_mem j (mem_range.mpr hj)]
    · simp
    · intro i _ hi
      rw [ite_eq_right hi]
  rw [← he]
  exact ((stageBlockExtraction whole j).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (stageBlockExtraction_norm whole hwhole j) (norm_nonneg _))

variable (hd : Dense (Submodule.span ℝ (Set.range (stageReferenceAtom hN Φ)) : Set E))

include hN hwhole_apply hd in
private theorem stageBlockExtraction_mem_range (j : ℕ) (y : E) :
    stageBlockExtraction whole j y ∈ LinearMap.range (Φ j) := by
  let Q := (LinearMap.range (Φ j)).comap (stageBlockExtraction whole j).toLinearMap
  have hQ : IsClosed (Q : Set E) := (LinearMap.range (Φ j)).closed_of_finiteDimensional.preimage
    (stageBlockExtraction whole j).continuous
  have hs : Submodule.span ℝ (Set.range (stageReferenceAtom hN Φ)) ≤ Q := by
    apply Submodule.span_le.mpr
    rintro x ⟨k,rfl⟩
    obtain ⟨⟨i,l⟩,rfl⟩ := ((blockIndexEquiv hN)).surjective k
    change stageBlockExtraction whole j ((stageReferenceAtom hN Φ) (((blockIndexEquiv hN)) ⟨i,l⟩)) ∈ LinearMap.range (Φ j)
    rw [stageReferenceAtom_apply_block, stageBlockExtraction_apply_block Φ whole hwhole_apply]
    split_ifs with hij
    · subst i
      exact LinearMap.mem_range_self _ _
    · exact Submodule.zero_mem _
  have ht := closure_minimal hs hQ
  rw [hd.closure_eq] at ht
  exact ht (mem_univ y)

private def wholeReferencePartial (n : ℕ) : E →L[ℝ] E :=
  let j := birthBlock hN n
  let k := n - blockOffset N j
  have hk : k ≤ N j := by
    have h := (birthBlock_le_iff hN n j).mp le_rfl
    rw [blockOffset_succ] at h
    omega
  whole j + (localReferencePrefix hC (Φ j) (hΦ j) k hk (hlocal j k hk)).comp
    ((stageBlockExtraction whole j).codRestrict _ (stageBlockExtraction_mem_range hN Φ whole hwhole_apply hd j))

include hK hwhole in
private theorem wholeReferencePartial_bound (n : ℕ) :
    ‖wholeReferencePartial hC hN Φ hΦ whole hwhole_apply hlocal hd n‖ ≤ (1+2*C)*K := by
  let j := birthBlock hN n
  let k := n - blockOffset N j
  have hk : k ≤ N j := by
    have h := (birthBlock_le_iff hN n j).mp le_rfl
    rw [blockOffset_succ] at h
    omega
  let L := localReferencePrefix hC (Φ j) (hΦ j) k hk (hlocal j k hk)
  let Δ := (stageBlockExtraction whole j).codRestrict _ (stageBlockExtraction_mem_range hN Φ whole hwhole_apply hd j)
  have hL : ‖L‖ ≤ C := by
    apply ContinuousLinearMap.opNorm_le_bound _ hC
    intro y
    obtain ⟨b,hb⟩ := y.property
    have hy : y = ⟨Φ j b, LinearMap.mem_range_self _ _⟩ := Subtype.ext hb.symm
    rw [hy]
    change ‖localReferencePrefix hC (Φ j) (hΦ j) k hk (hlocal j k hk) _‖ ≤ C * ‖Φ j b‖
    rw [localReferencePrefix_apply]
    exact hlocal j k hk b
  have hΔ : ‖Δ‖ ≤ 2*K := ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => by
    change ‖stageBlockExtraction whole j y‖ ≤ _
    exact ((stageBlockExtraction whole j).le_opNorm y).trans
      (mul_le_mul_of_nonneg_right (stageBlockExtraction_norm whole hwhole j) (norm_nonneg _))
  change ‖whole j + L.comp Δ‖ ≤ _
  calc
    _ ≤ ‖whole j‖ + ‖L.comp Δ‖ := norm_add_le _ _
    _ ≤ K + C * (2*K) := add_le_add (hwhole j) ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hL hΔ (norm_nonneg Δ) hC))
    _ = _ := by ring

private theorem wholeReferencePartial_apply (n l : ℕ) :
    wholeReferencePartial hC hN Φ hΦ whole hwhole_apply hlocal hd n ((stageReferenceAtom hN Φ) l) =
      if l < n then (stageReferenceAtom hN Φ) l else 0 := by
  classical
  obtain ⟨⟨i,b⟩,rfl⟩ := ((blockIndexEquiv hN)).surjective l
  rw [stageReferenceAtom_apply_block]
  let j := birthBlock hN n
  let k := n - blockOffset N j
  have hk : k ≤ N j := by
    have h := (birthBlock_le_iff hN n j).mp le_rfl
    rw [blockOffset_succ] at h
    omega
  let L := localReferencePrefix hC (Φ j) (hΦ j) k hk (hlocal j k hk)
  let Δ := (stageBlockExtraction whole j).codRestrict _ (stageBlockExtraction_mem_range hN Φ whole hwhole_apply hd j)
  have hlow := blockOffset_birthBlock_le hN n
  have hhigh := (birthBlock_le_iff hN n j).mp le_rfl
  have hidx : ((blockIndexEquiv hN)) ⟨i,b⟩ = blockOffset N i + b.val := rfl
  change whole j (Φ i (Pi.single b 1)) + L (Δ (Φ i (Pi.single b 1))) = _
  rw [hidx,hwhole_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · have hlt : blockOffset N i + b.val < n := by
      have hi : blockOffset N i + b.val < blockOffset N (i+1) := by
        rw [blockOffset_succ]
        exact Nat.add_lt_add_left b.isLt _
      exact hi.trans_le (((blockOffset_strictMono hN).monotone h).trans hlow)
    have hz : Δ (Φ i (Pi.single b 1)) = 0 := by
      apply Subtype.ext
      exact (stageBlockExtraction_apply_block Φ whole hwhole_apply j i _).trans (ite_eq_right h.ne)
    rw [ite_eq_left h, ite_eq_left hlt, hz, map_zero, add_zero]
  · have hb : Δ (Φ j (Pi.single b 1)) = ⟨Φ j (Pi.single b 1), LinearMap.mem_range_self _ _⟩ := by
      apply Subtype.ext
      exact (stageBlockExtraction_apply_block Φ whole hwhole_apply j j _).trans (ite_eq_left rfl)
    rw [ite_eq_right (lt_irrefl j), hb, zero_add]
    change localReferencePrefix hC (Φ j) (hΦ j) k hk (hlocal j k hk)
      ⟨Φ j (Pi.single b 1), LinearMap.mem_range_self _ _⟩ = _
    rw [localReferencePrefix_apply, truncate_single]
    have he : (b.val < k) ↔ blockOffset N j + b.val < n := by
      dsimp [k]
      omega
    by_cases h : blockOffset N j + b.val < n <;> simp [he,h]
  · have hlt : ¬blockOffset N i + b.val < n := by
      have hi : blockOffset N (j+1) ≤ blockOffset N i := (blockOffset_strictMono hN).monotone h
      exact not_lt_of_ge (hhigh.le.trans (hi.trans (Nat.le_add_right _ _)))
    have hz : Δ (Φ i (Pi.single b 1)) = 0 := by
      apply Subtype.ext
      exact (stageBlockExtraction_apply_block Φ whole hwhole_apply j i _).trans (ite_eq_right h.ne')
    rw [ite_eq_right h.not_gt, ite_eq_right hlt, hz, map_zero, zero_add]

variable [CompleteSpace E]

include hd hwhole hK hΦ hlocal hC hwhole_apply in
/-- The chronological basis and its prefix bound from the two levels of projections. -/
theorem exists_stageReferenceBasis :
    ∃ b : SchauderBasis ℝ E, (∀ j i, b (((blockIndexEquiv hN)) ⟨j,i⟩) = Φ j (Pi.single i 1)) ∧
      (∀ n, ‖b.proj n‖ ≤ (1+2*C)*K) := by
  have hn (l : ℕ) : (stageReferenceAtom hN Φ) l ≠ 0 := by
    obtain ⟨⟨j,i⟩,rfl⟩ := ((blockIndexEquiv hN)).surjective l
    rw [stageReferenceAtom_apply_block]
    intro hz
    have he : Pi.single i (1 : ℝ) = 0 := hΦ j (hz.trans (map_zero (Φ j)).symm)
    exact (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using congrFun he i)
  have hbound (n m : ℕ) (a : ℕ → ℝ) (hnm : n ≤ m) :
      ‖∑ l ∈ range n, a l • stageReferenceAtom hN Φ l‖ ≤
        (1+2*C)*K * ‖∑ l ∈ range m, a l • stageReferenceAtom hN Φ l‖ := by
    let P := wholeReferencePartial hC hN Φ hΦ whole hwhole_apply hlocal hd n
    have hP : ‖P‖ ≤ (1+2*C)*K := wholeReferencePartial_bound hC hK hN Φ hΦ whole hwhole hwhole_apply hlocal hd n
    have hc : P (∑ l ∈ range m, a l • (stageReferenceAtom hN Φ) l) = ∑ l ∈ range n, a l • (stageReferenceAtom hN Φ) l := by
      rw [map_sum]
      simp_rw [map_smul, show ∀ l, P ((stageReferenceAtom hN Φ) l) = _ from wholeReferencePartial_apply hC hN Φ hΦ whole hwhole_apply hlocal hd n,
        smul_ite, smul_zero]
      rw [← sum_filter]
      congr 1
      ext l
      simp only [Finset.mem_filter,Finset.mem_range]
      exact ⟨And.right,fun h => ⟨h.trans_le hnm,h⟩⟩
    rw [← hc]
    exact (P.le_opNorm _).trans (mul_le_mul_of_nonneg_right hP (norm_nonneg _))

  obtain ⟨b,hb,hnorm⟩ := exists_schauderBasis_of_prefix_bound' (stageReferenceAtom hN Φ) hn hd hbound
  exact ⟨b, fun j i => (congrFun hb (blockIndexEquiv hN ⟨j,i⟩)).trans
    (stageReferenceAtom_apply_block hN Φ j i), hnorm⟩

end Reference

end ShowcaseProofs.D
