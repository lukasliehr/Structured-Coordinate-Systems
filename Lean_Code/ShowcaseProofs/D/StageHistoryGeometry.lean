module

public import Lean_Code.ShowcaseProofs.D.StageHistoryRegion

@[expose] public section

/-! The three fresh regions and the expanding stage windows. -/

noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace ShowcaseProofs.D

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {C ε cutoff : ℝ} {I : Set ℝ} {v h : RealLp p}
variable (R : StageResult C I v h ε cutoff) (j : ℕ)

def historyNextLeft : ℝ := min R.left (-((j+1 : ℕ) : ℝ)) - 1
def historyNextRight : ℝ := max (R.right + 1) ((j+1 : ℕ) : ℝ) + 1
def historyNextWindow : Set ℝ := Ioo (historyNextLeft R j) (historyNextRight R j)

def historyPositiveShell : Set ℝ := Ico R.right (R.right+1)
def historyFreshSet : Fin 3 → Set ℝ :=
  ![R.shellRegion ∪ historyPositiveShell R, Ioc (historyNextLeft R j) R.left,
    Ico (R.right+1) (historyNextRight R j)]

theorem historyNextLeft_lt : historyNextLeft R j < R.left :=
  (sub_lt_self _ zero_lt_one).trans_le (min_le_left _ _)

theorem historyNextRight_gt : R.right+1 < historyNextRight R j :=
  (le_max_left _ _).trans_lt (lt_add_of_pos_right _ zero_lt_one)

theorem historyStageWindow_subset : Ioo R.left R.right ⊆ historyNextWindow R j :=
  Ioo_subset_Ioo (historyNextLeft_lt R j).le (by linarith [historyNextRight_gt R j])

theorem historyNextWindow_exhausts :
    Ioo (-((j+1 : ℕ) : ℝ)) ((j+1 : ℕ) : ℝ) ⊆ historyNextWindow R j :=
  Ioo_subset_Ioo ((sub_le_self _ zero_le_one).trans (min_le_right _ _))
    ((le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one))

private theorem leftGap_disjoint_stage : Disjoint (Ioc (historyNextLeft R j) R.left) (Ioo R.left R.right) :=
  disjoint_left.mpr fun _ hx hy => hy.1.not_ge hx.2

private theorem shellRight_disjoint_stage : Disjoint (historyPositiveShell R) (Ioo R.left R.right) :=
  disjoint_left.mpr fun _ hx hy => hy.2.not_ge hx.1

private theorem rightGap_disjoint_stage :
    Disjoint (Ico (R.right+1) (historyNextRight R j)) (Ioo R.left R.right) :=
  disjoint_left.mpr fun _ hx hy => hy.2.not_ge ((le_add_of_nonneg_right zero_le_one).trans hx.1)

theorem shellRight_disjoint_shell : Disjoint R.shellRegion (historyPositiveShell R) :=
  ((shellRight_disjoint_stage R).symm).mono_left sdiff_subset

theorem historyFreshSet_disjoint_old (i : Fin 3) : Disjoint I (historyFreshSet R j i) := by
  fin_cases i
  · apply disjoint_union_right.mpr
    exact ⟨disjoint_sdiff_right, (shellRight_disjoint_stage R).symm.mono_left R.contains⟩
  · exact (leftGap_disjoint_stage R j).symm.mono_left R.contains
  · exact (rightGap_disjoint_stage R j).symm.mono_left R.contains

theorem historyFreshSet_pairwise :
    Pairwise (fun i k => Disjoint (historyFreshSet R j i) (historyFreshSet R j k)) := by
  have hleft (x : ℝ) (hx : x ∈ historyFreshSet R j 1) : x ≤ R.left := hx.2
  have hmid (x : ℝ) (hx : x ∈ historyFreshSet R j 0) :
      R.left < x ∧ x < R.right+1 := by
    change x ∈ R.shellRegion ∨ x ∈ historyPositiveShell R at hx
    rcases hx with hx | hx
    · exact ⟨hx.1.1, hx.1.2.trans (lt_add_of_pos_right _ zero_lt_one)⟩
    · exact ⟨R.interval_nonempty.trans_le hx.1,hx.2⟩
  have hright (x : ℝ) (hx : x ∈ historyFreshSet R j 2) : R.right+1 ≤ x := hx.1
  have hlm : Disjoint (historyFreshSet R j 1) (historyFreshSet R j 0) :=
    disjoint_left.mpr fun x hx hy => (hmid x hy).1.not_ge (hleft x hx)
  have hmr : Disjoint (historyFreshSet R j 0) (historyFreshSet R j 2) :=
    disjoint_left.mpr fun x hx hy => (hmid x hx).2.not_ge (hright x hy)
  have hlr : Disjoint (historyFreshSet R j 1) (historyFreshSet R j 2) :=
    disjoint_left.mpr fun x hx hy => R.interval_nonempty.not_ge
      ((le_add_of_nonneg_right zero_le_one).trans ((hright x hy).trans (hleft x hx)))
  intro i k hik
  fin_cases i <;> fin_cases k
  all_goals
    first
    | exact (hik rfl).elim
    | exact hlm
    | exact hlm.symm
    | exact hmr
    | exact hmr.symm
    | exact hlr
    | exact hlr.symm

theorem historyFreshSet_subset (i : Fin 3) : historyFreshSet R j i ⊆ historyNextWindow R j := by
  have hleft := historyNextLeft_lt R j
  have hright := historyNextRight_gt R j
  fin_cases i
  · apply union_subset
    · exact sdiff_subset.trans (historyStageWindow_subset R j)
    · intro x hx
      exact ⟨hleft.trans (R.interval_nonempty.trans_le hx.1), hx.2.trans hright⟩
  · intro x hx
    exact ⟨hx.1, hx.2.trans_lt (by linarith [R.interval_nonempty])⟩
  · intro x hx
    exact ⟨(show historyNextLeft R j < R.right+1 by linarith [R.interval_nonempty]).trans_le hx.1, hx.2⟩

theorem historyNextWindow_cover (x : ℝ) :
    x ∈ historyNextWindow R j ↔ x ∈ I ∨ ∃ i : Fin 3, x ∈ historyFreshSet R j i := by
  constructor
  · intro hx
    by_cases hI : x ∈ I
    · exact Or.inl hI
    · apply Or.inr
      rcases le_or_gt x R.left with hl | hl
      · exact ⟨1,hx.1,hl⟩
      · rcases lt_or_ge x R.right with hm | hm
        · exact ⟨0,Or.inl ⟨⟨hl,hm⟩,hI⟩⟩
        · rcases lt_or_ge x (R.right+1) with hr | hr
          · exact ⟨0,Or.inr ⟨hm,hr⟩⟩
          · exact ⟨2,hr,hx.2⟩
  · rintro (hi | ⟨i,hi⟩)
    · exact historyStageWindow_subset R j (R.contains hi)
    · exact historyFreshSet_subset R j i hi

/-- The distinguished kernel region followed by the two full interval regions. -/
def historyFreshRegion (hp : p ≠ ∞) (hC : 1 ≤ C) (hI : MeasurableSet I) (i : Fin 3) : HistoryRegion p C :=
  let W := R.shellRegion
  let Wplus := historyPositiveShell R
  let P₀ := HistoryRegion.kernel hp W Wplus (measurableSet_Ioo.diff hI) measurableSet_Ico
    (shellRight_disjoint_shell R) ((Metric.isBounded_Ioo _ _).subset sdiff_subset)
    (Metric.isBounded_Ico _ _) R.shellRegion_volume_ne_zero
    (by simp [Wplus, historyPositiveShell, Real.volume_Ico]) R.shellEnd R.shellEnd_id R.shellEnd_norm
  let P₁ := HistoryRegion.full hp hC (Ioc (historyNextLeft R j) R.left) measurableSet_Ioc
    (historyNextLeft_lt R j).le Ioc_subset_Icc_self
    (by rw [Real.volume_Ioc, ENNReal.ofReal_ne_zero_iff]; exact sub_pos.mpr (historyNextLeft_lt R j))
  let P₂ := HistoryRegion.full hp hC (Ico (R.right+1) (historyNextRight R j)) measurableSet_Ico
    (historyNextRight_gt R j).le Ico_subset_Icc_self
    (by rw [Real.volume_Ico, ENNReal.ofReal_ne_zero_iff]; exact sub_pos.mpr (historyNextRight_gt R j))
  ![P₀, P₁, P₂] i

theorem historyFreshRegion_set (hp : p ≠ ∞) (hC : 1 ≤ C) (hI : MeasurableSet I) (i : Fin 3) :
    (historyFreshRegion R j hp hC hI i).set = historyFreshSet R j i := by
  fin_cases i <;> rfl

end ShowcaseProofs.D
