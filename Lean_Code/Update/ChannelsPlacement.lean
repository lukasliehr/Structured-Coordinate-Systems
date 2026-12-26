module

public import Lean_Code.Update.ChannelsTiles

@[expose] public section

/-! Realize prescribed masses without altering the distances between centers.
Split each interval into many short pieces, then translate each copy of the
entire configuration by a large common spacing. -/
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter
open scoped ENNReal Topology
namespace SCSUpdate.Channels

variable {α ι : Type} [Fintype α] [Fintype ι]

theorem finite_bound (x : α → ℝ) : ∃ K : ℝ, 1 ≤ K ∧ ∀ i, |x i| ≤ K := by
  obtain ⟨K,hK⟩ := (Set.finite_range (fun i => |x i|)).bddAbove
  exact ⟨max 1 K, le_max_left _ _, fun i => (hK (Set.mem_range_self i)).trans (le_max_right _ _)⟩

/-- Distinct labels separate whole copies of any fixed bounded configuration. -/
theorem separated {u v M : ℝ} (hu : |u| ≤ M) (hv : |v| ≤ M) {i j : ℕ} (h : i < j) :
    u + i * (2*M + 1) + 1 ≤ v + j * (2*M + 1) := by
  have ht : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
  have hp := (abs_nonneg _).trans hu
  nlinarith [(abs_le.mp hu).2, (abs_le.mp hv).1]

theorem separate_copies (x : ι → ℝ) (hx : Function.Injective x) (α : Type) [Fintype α] :
    ∃ offset : α → ℝ, ∀ {i j : ι} {a b : α}, offset a + x i = offset b + x j → a = b ∧ i = j := by
  obtain ⟨M,_,hM⟩ := finite_bound x
  let idx (a : α) := ((Fintype.equivFin α) a).val
  refine ⟨fun a => (idx a : ℝ) * (2*M+1), ?_⟩
  intro i j a b he
  rcases lt_trichotomy (idx a) (idx b) with h | h | h
  · linarith [separated (hM i) (hM j) h]
  · have hab := (Fintype.equivFin α).injective (Fin.ext h)
    subst b
    exact ⟨rfl, hx (add_left_cancel he)⟩
  · linarith [separated (hM j) (hM i) h]

structure Placement (m e : α → ℝ) (lam : ι → ℝ) (B T : ℝ) (A : Tiles α m) : Prop where
  top : B < T
  support : ∀ a, A.cell a ⊆ Set.Icc B T
  shifted : ∀ a i x, x - lam i ∈ A.cell a → x ∈ Set.Icc B T
  moves : ∀ a b t, m a = m b → e b = e a + t → ∀ x, x - t ∈ A.cell a ↔ x ∈ A.cell b

theorem place (m e : α → ℝ) (hm : ∀ i, 0 < m i) (he : Function.Injective e)
    (lam : ι → ℝ) (B : ℝ) : ∃ (T : ℝ) (A : Tiles α m), Placement m e lam B T A := by
  have thin : ∀ᶠ L : ℕ in atTop, ∀ a, m a / (L : ℝ) < 1 ∧
      ∀ b, e a < e b → m a / L < e b - e a := by
    refine eventually_all.mpr fun a => ?_
    have ht := tendsto_natCast_atTop_atTop.const_div_atTop (m a)
    refine (ht.eventually (gt_mem_nhds zero_lt_one)).and (eventually_all.mpr fun b => ?_)
    by_cases h : e a < e b
    · exact (ht.eventually (gt_mem_nhds (sub_pos.mpr h))).mono fun _ hv _ => hv
    · exact Eventually.of_forall fun _ h' => (h h').elim
  obtain ⟨L,hL,hthin⟩ := ((eventually_gt_atTop 0).and thin).exists
  obtain ⟨M,hM,hx⟩ := finite_bound e
  obtain ⟨K,hK,hlam⟩ := finite_bound lam
  let wd (a : α) := m a / (L : ℝ)
  let c (a : α) (j : Fin L) := B + M + K + (e a + j.val * (2*M+1))
  let V (a : α) (j : Fin L) := Set.Ico (c a j) (c a j + wd a)
  have hlo (a : α) (j : Fin L) : B + K ≤ c a j := by
    unfold c
    nlinarith [(abs_le.mp (hx a)).1, Nat.cast_nonneg (α := ℝ) j.val]
  have hhi (a : α) (j : Fin L) : c a j + wd a ≤ B + 2*M + K + L*(2*M+1) + 1 := by
    unfold c
    have hj : (j.val : ℝ) ≤ L := by exact_mod_cast j.isLt.le
    have hw : wd a < 1 := (hthin a).1
    nlinarith [(abs_le.mp (hx a)).2]
  have dis (a b : α) (i j : Fin L) (hne : a ≠ b ∨ i ≠ j) : Disjoint (V a i) (V b j) := by
    rw [Set.disjoint_left]
    rintro x ⟨h₁,h₂⟩ ⟨h₃,h₄⟩
    unfold c at h₁ h₂ h₃ h₄
    unfold wd at h₂ h₄
    rcases lt_trichotomy i.val j.val with h | h | h
    · linarith [separated (hx a) (hx b) h, (hthin a).1]
    · have h' := hne.resolve_right (not_not.mpr (Fin.ext h))
      rcases lt_or_gt_of_ne (he.ne h') with hl | hl
      · rw [h] at h₂
        linarith [(hthin a).2 b hl]
      · rw [h] at h₁
        linarith [(hthin b).2 a hl]
    · linarith [separated (hx b) (hx a) h, (hthin b).1]
  have hmeas (a : α) (j : Fin L) : MeasurableSet (V a j) := measurableSet_Ico
  let A : Tiles α m := {
    cell a := ⋃ j, V a j
    disjoint a b h := Set.disjoint_iUnion_left.mpr fun i =>
      Set.disjoint_iUnion_right.mpr fun j => dis a b i j (.inl h)
    meas a := MeasurableSet.iUnion (hmeas a)
    pos := hm
    mass a := by
      rw [measure_iUnion (fun i j h => dis a a i j (.inr h)) (hmeas a), tsum_fintype]
      simp only [V, Real.volume_Ico, add_sub_cancel_left, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg L)]
      rw [show (L : ℝ) * wd a = m a from mul_div_cancel₀ _ (by positivity)]
    step a := by
      have ht : (⋃ j, V a j).indicator (fun _ => (1 : ℝ)) =
          ∑ j, (V a j).indicator (fun _ => (1 : ℝ)) := by
        funext x
        rw [Finset.sum_apply]
        by_cases h : x ∈ ⋃ j, V a j
        · rw [Set.indicator_of_mem h]
          obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
          rw [Finset.sum_eq_single i, Set.indicator_of_mem hi]
          · intro j _ hj
            exact Set.indicator_of_notMem
              (fun h => Set.disjoint_left.mp (dis a a j i (.inr hj)) h hi) _
          · simp
        · rw [Set.indicator_of_notMem h]
          exact (Finset.sum_eq_zero fun j _ => Set.indicator_of_notMem
            (fun ht => h (Set.mem_iUnion.mpr ⟨j,ht⟩)) _).symm
      rw [ht]
      exact Submodule.sum_mem _ (fun j _ => Submodule.subset_span
        ⟨(c a j, c a j + wd a), rfl⟩) }
  let T := B + 2*M + K + L*(2*M+1) + 1 + K
  refine ⟨T, A, ?_, ?_, ?_, ?_⟩
  · unfold T
    nlinarith [Nat.cast_nonneg (α := ℝ) L]
  · intro a x h
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp h
    change c a j ≤ x ∧ x < c a j + wd a at hj
    unfold T
    exact ⟨by linarith [hlo a j], by linarith [hhi a j]⟩
  · intro a i x h
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp h
    change c a j ≤ x - lam i ∧ x - lam i < c a j + wd a at hj
    unfold T
    exact ⟨by linarith [hlo a j, (abs_le.mp (hlam i)).1],
      by linarith [hhi a j, (abs_le.mp (hlam i)).2]⟩
  · intro a b t h₁ h₂ x
    change x-t ∈ ⋃ j, V a j ↔ x ∈ ⋃ j, V b j
    simp only [Set.mem_iUnion, V, Set.mem_Ico, c, wd, h₂, h₁]
    apply exists_congr
    intro i
    constructor <;> intro hx <;> constructor <;> linarith

end SCSUpdate.Channels
