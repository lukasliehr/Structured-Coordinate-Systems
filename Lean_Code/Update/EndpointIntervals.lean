module

public import Lean_Code.Update.EndpointAbstract
public import Lean_Code.PositiveL1.Intervals

@[expose] public section

/-! The interval construction of `StructuredBases.PositiveL1` with a separate
splitting proportion at every parent. We use its original cells, L¹ indicators,
set integrals and enumeration of the children. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Set Function
open scoped ENNReal NNReal ComplexOrder
open StructuredBases.PositiveL1 (splitSeq splitSeq_induction setIntegralCLM setIntegralCLM_apply
  sum_norm_setIntegral_le cellVec cellVec_nonneg norm_cellVec setIntegral_cellVec
  indL indL_union cellVec_eq_smul_indL indL_eq_smul_cellVec Cell cell_induction disjoint_unit)

namespace SCSUpdate.Endpoint

section Measurable

variable {α : Type*} [MeasurableSpace α] {𝕜 : Type*} [RCLike 𝕜] {μ : Measure α}

/-- A sequence of measurable sets following the splitting scheme: the sets with index in
`Finset.Icc n (3 * n)` are pairwise disjoint, `A n` is the disjoint union of `A (3 * n + 1)`
and `A (3 * n + 2)`, and the first of these has the proportion `θ n` of the measure of
`A n`. -/
structure SplitCells (μ : Measure α) (θ : ℕ → ℝ) (A : ℕ → Set α) : Prop where
  theta_pos : ∀ n, 0 < θ n
  theta_lt_one : ∀ n, θ n < 1
  measurable : ∀ k, MeasurableSet (A k)
  measure_ne_top : ∀ k, μ (A k) ≠ ∞
  measure_ne_zero : ∀ k, μ (A k) ≠ 0
  disjoint : ∀ n i j, n ≤ i → i ≤ 3 * n → n ≤ j → j ≤ 3 * n → i ≠ j → Disjoint (A i) (A j)
  union : ∀ n, A (3 * n + 1) ∪ A (3 * n + 2) = A n
  measure_left : ∀ n, μ.real (A (3 * n + 1)) = θ n * μ.real (A n)
  measure_right : ∀ n, μ.real (A (3 * n + 2)) = (1 - θ n) * μ.real (A n)

namespace SplitCells

variable {θ : ℕ → ℝ} {A : ℕ → Set α}

variable (𝕜) in
/-- The normalised indicators of the cells. -/
def vec (h : SplitCells μ θ A) (k : ℕ) : Lp 𝕜 1 μ :=
  cellVec 𝕜 (A k) (h.measurable k) (h.measure_ne_top k)

variable (𝕜) in
/-- The integrals over the cells. -/
def fn (_h : SplitCells μ θ A) (k : ℕ) : Lp 𝕜 1 μ →L[𝕜] 𝕜 :=
  setIntegralCLM 𝕜 μ (A k)

theorem measureReal_pos (h : SplitCells μ θ A) (k : ℕ) : 0 < μ.real (A k) :=
  ENNReal.toReal_pos (h.measure_ne_zero k) (h.measure_ne_top k)

theorem vec_nonneg (h : SplitCells μ θ A) (k : ℕ) : ∀ᵐ x ∂μ, 0 ≤ h.vec 𝕜 k x :=
  cellVec_nonneg _ _

theorem vec_split (h : SplitCells μ θ A) (n : ℕ) :
    h.vec 𝕜 n = (θ n : 𝕜) • h.vec 𝕜 (3 * n + 1) + (1 - (θ n : 𝕜)) • h.vec 𝕜 (3 * n + 2) := by
  have hm := (h.measureReal_pos n).ne'
  have hd : Disjoint (A (3 * n + 1)) (A (3 * n + 2)) :=
    h.disjoint (n + 1) _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
  have hu : indL 𝕜 μ (A n) = indL 𝕜 μ (A (3 * n + 1)) + indL 𝕜 μ (A (3 * n + 2)) := by
    rw [← h.union n, indL_union (h.measurable _) (h.measurable _) (h.measure_ne_top _)
      (h.measure_ne_top _) hd]
  have hc1 : (((μ.real (A n))⁻¹ : ℝ) : 𝕜) * ((μ.real (A (3 * n + 1)) : ℝ) : 𝕜) = (θ n : 𝕜) := by
    rw [h.measure_left, ← RCLike.ofReal_mul]
    congr 1
    field_simp
  have hc2 : (((μ.real (A n))⁻¹ : ℝ) : 𝕜) * ((μ.real (A (3 * n + 2)) : ℝ) : 𝕜) =
      1 - (θ n : 𝕜) := by
    have h1 : ((1 - θ n : ℝ) : 𝕜) = 1 - (θ n : 𝕜) := by rw [RCLike.ofReal_sub, RCLike.ofReal_one]
    rw [h.measure_right, ← RCLike.ofReal_mul, ← h1]
    congr 1
    field_simp
  rw [vec, cellVec_eq_smul_indL, hu,
    indL_eq_smul_cellVec (h.measurable (3 * n + 1)) (h.measure_ne_top _) (h.measure_ne_zero _),
    indL_eq_smul_cellVec (h.measurable (3 * n + 2)) (h.measure_ne_top _) (h.measure_ne_zero _),
    smul_add, smul_smul, smul_smul, hc1, hc2]
  rfl

/-- The normalised indicators and the set integrals of a splitting scheme of sets form a
`SplitSystem` in `L¹(μ)`. -/
theorem splitSystem (h : SplitCells μ θ A) : SplitSystem θ (h.vec 𝕜) (h.fn 𝕜) where
  theta_nonneg n := (h.theta_pos n).le
  theta_le_one n := (h.theta_lt_one n).le
  norm_le k := (norm_cellVec _ _ (h.measure_ne_zero k)).le
  sum_le n f := by
    simp only [fn, setIntegralCLM_apply]
    refine sum_norm_setIntegral_le _ A (fun i _ => h.measurable i) ?_ f
    intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_Icc] at hi hj
    exact h.disjoint n i j hi.1 hi.2 hj.1 hj.2 hij
  dual n i hi j hj := by
    rw [Finset.mem_Icc] at hi hj
    rw [fn, setIntegralCLM_apply, vec, setIntegral_cellVec (h.measurable i)]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, inter_self, mul_inv_cancel₀ (h.measureReal_pos i).ne', RCLike.ofReal_one]
    · rw [ite_eq_right hij, (h.disjoint n j i hj.1 hj.2 hi.1 hi.2 (Ne.symm hij)).inter_eq]
      simp
  split := h.vec_split

/-- The functions of the sequence built from a splitting scheme of sets are non-negative. -/
theorem splitSeq_nonneg (h : SplitCells μ θ A) (k : ℕ) :
    ∀ᵐ x ∂μ, 0 ≤ splitSeq (h.vec 𝕜) k x := by
  refine splitSeq_induction (h.vec 𝕜) (P := fun f : Lp 𝕜 1 μ => ∀ᵐ x ∂μ, 0 ≤ f x)
    (fun i => h.vec_nonneg i) (fun i j => ?_) k
  filter_upwards [h.vec_nonneg (𝕜 := 𝕜) i, h.vec_nonneg (𝕜 := 𝕜) j,
    Lp.coeFn_add (h.vec 𝕜 i) (h.vec 𝕜 j)] with x hi hj hx
  rw [hx]
  exact add_nonneg hi hj

/-- The indicators of the cells lie in the span of the sequence. -/
theorem indL_mem_span (h : SplitCells μ θ A) (k : ℕ) :
    indL 𝕜 μ (A k) ∈ Submodule.span 𝕜 (Set.range (splitSeq (h.vec 𝕜))) := by
  rw [h.splitSystem.span_splitSeq,
    indL_eq_smul_cellVec (h.measurable k) (h.measure_ne_top k) (h.measure_ne_zero k)]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

end SplitCells

end Measurable

/-! ### The queue of interval cells -/

variable (z : ℕ → ℤ) (θ : ℕ → ℝ)

/-- The cells in the order of their creation. -/
def cell : ℕ → Cell
  | 0 => Cell.fresh z 0
  | k + 1 =>
    if k % 3 = 0 then (cell (k / 3)).left (θ (k / 3))
    else if k % 3 = 1 then (cell (k / 3)).right (θ (k / 3))
    else Cell.fresh z (k / 3 + 1)
  decreasing_by all_goals omega

theorem cell_zero : cell z θ 0 = Cell.fresh z 0 := by
  rw [cell]

theorem cell_left (n : ℕ) : cell z θ (3 * n + 1) = (cell z θ n).left (θ n) := by
  have h1 : 3 * n % 3 = 0 := by omega
  have h2 : 3 * n / 3 = n := by omega
  rw [cell]
  simp [h1, h2]

theorem cell_right (n : ℕ) : cell z θ (3 * n + 2) = (cell z θ n).right (θ n) := by
  have h1 : (3 * n + 1) % 3 = 1 := by omega
  have h2 : (3 * n + 1) / 3 = n := by omega
  rw [cell]
  simp [h1, h2]

theorem cell_fresh (n : ℕ) : cell z θ (3 * n + 3) = Cell.fresh z (n + 1) := by
  have h1 : (3 * n + 2) % 3 = 2 := by omega
  have h2 : (3 * n + 2) / 3 = n := by omega
  rw [cell]
  simp [h1, h2]

/-- The set of the `k`-th cell. -/
def cellSet (k : ℕ) : Set ℝ := (cell z θ k).carrier

theorem cellSet_def (k : ℕ) :
    cellSet z θ k = Ioc (cell z θ k).lo ((cell z θ k).lo + (cell z θ k).len) := rfl

theorem measurableSet_cellSet (k : ℕ) : MeasurableSet (cellSet z θ k) := measurableSet_Ioc

theorem volume_cellSet (k : ℕ) : volume (cellSet z θ k) = ENNReal.ofReal (cell z θ k).len := by
  rw [cellSet_def, Real.volume_Ioc, add_sub_cancel_left]

theorem volume_cellSet_ne_top (k : ℕ) : volume (cellSet z θ k) ≠ ∞ := by
  rw [volume_cellSet]
  exact ENNReal.ofReal_ne_top

/-! ### The data of the cells -/

theorem unit_zero : (cell z θ 0).unit = 0 := by rw [cell_zero]; rfl

theorem lo_zero : (cell z θ 0).lo = z 0 := by rw [cell_zero]; rfl

theorem len_zero : (cell z θ 0).len = 1 := by rw [cell_zero]; rfl

theorem unit_left (n : ℕ) : (cell z θ (3 * n + 1)).unit = (cell z θ n).unit := by
  rw [cell_left]; rfl

theorem lo_left (n : ℕ) : (cell z θ (3 * n + 1)).lo = (cell z θ n).lo := by
  rw [cell_left]; rfl

theorem len_left (n : ℕ) : (cell z θ (3 * n + 1)).len = θ n * (cell z θ n).len := by
  rw [cell_left]; rfl

theorem unit_right (n : ℕ) : (cell z θ (3 * n + 2)).unit = (cell z θ n).unit := by
  rw [cell_right]; rfl

theorem lo_right (n : ℕ) :
    (cell z θ (3 * n + 2)).lo = (cell z θ n).lo + θ n * (cell z θ n).len := by
  rw [cell_right]; rfl

theorem len_right (n : ℕ) : (cell z θ (3 * n + 2)).len = (1 - θ n) * (cell z θ n).len := by
  rw [cell_right]; rfl

theorem unit_fresh (n : ℕ) : (cell z θ (3 * n + 3)).unit = n + 1 := by
  rw [cell_fresh]; rfl

theorem lo_fresh (n : ℕ) : (cell z θ (3 * n + 3)).lo = z (n + 1) := by
  rw [cell_fresh]; rfl

theorem len_fresh (n : ℕ) : (cell z θ (3 * n + 3)).len = 1 := by
  rw [cell_fresh]; rfl

variable {θ}

/-- The basic facts about the cells: positive length, position inside the unit interval,
and a bound for the number of the unit interval. -/
theorem cell_facts (hθ : ∀ n, 0 < θ n) (hθ1 : ∀ n, θ n < 1) (k : ℕ) :
    0 < (cell z θ k).len ∧ (z (cell z θ k).unit : ℝ) ≤ (cell z θ k).lo ∧
      (cell z θ k).lo + (cell z θ k).len ≤ z (cell z θ k).unit + 1 ∧
      3 * (cell z θ k).unit ≤ k := by
  induction k using cell_induction with
  | zero =>
    rw [unit_zero, lo_zero, len_zero]
    exact ⟨one_pos, le_rfl, le_rfl, le_rfl⟩
  | left n ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    rw [unit_left, lo_left, len_left]
    exact ⟨mul_pos (hθ n) h1, h2, by nlinarith [hθ1 n], by omega⟩
  | right n ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    rw [unit_right, lo_right, len_right]
    exact ⟨mul_pos (sub_pos.mpr (hθ1 n)) h1, by nlinarith [mul_pos (hθ n) h1], by nlinarith, by omega⟩
  | fresh n =>
    rw [unit_fresh, lo_fresh, len_fresh]
    exact ⟨one_pos, le_rfl, le_rfl, by omega⟩

theorem len_pos (hθ : ∀ n, 0 < θ n) (hθ1 : ∀ n, θ n < 1) (k : ℕ) : 0 < (cell z θ k).len :=
  (cell_facts z hθ hθ1 k).1

theorem unit_le_lo (hθ : ∀ n, 0 < θ n) (hθ1 : ∀ n, θ n < 1) (k : ℕ) :
    (z (cell z θ k).unit : ℝ) ≤ (cell z θ k).lo :=
  (cell_facts z hθ hθ1 k).2.1

theorem hi_le_unit (hθ : ∀ n, 0 < θ n) (hθ1 : ∀ n, θ n < 1) (k : ℕ) :
    (cell z θ k).lo + (cell z θ k).len ≤ z (cell z θ k).unit + 1 :=
  (cell_facts z hθ hθ1 k).2.2.1

theorem three_mul_unit_le (hθ : ∀ n, 0 < θ n) (hθ1 : ∀ n, θ n < 1) (k : ℕ) : 3 * (cell z θ k).unit ≤ k :=
  (cell_facts z hθ hθ1 k).2.2.2

theorem cellSet_zero : cellSet z θ 0 = Ioc (z 0 : ℝ) (z 0 + 1) := by
  rw [cellSet_def, lo_zero, len_zero]

theorem cellSet_fresh (n : ℕ) : cellSet z θ (3 * n + 3) = Ioc (z (n + 1) : ℝ) (z (n + 1) + 1) := by
  rw [cellSet_def, lo_fresh, len_fresh]

theorem cellSet_subset_unit (hθ : ∀ n, 0 < θ n) (hθ1 : ∀ n, θ n < 1) (k : ℕ) :
    cellSet z θ k ⊆ Ioc (z (cell z θ k).unit : ℝ) (z (cell z θ k).unit + 1) :=
  Ioc_subset_Ioc (unit_le_lo z hθ hθ1 k) (hi_le_unit z hθ hθ1 k)

theorem volume_real_cellSet (hθ : ∀ n, 0 < θ n) (hθ1 : ∀ n, θ n < 1) (k : ℕ) :
    volume.real (cellSet z θ k) = (cell z θ k).len := by
  rw [measureReal_def, volume_cellSet, ENNReal.toReal_ofReal (len_pos z hθ hθ1 k).le]

theorem volume_cellSet_ne_zero (hθ : ∀ n, 0 < θ n) (hθ1 : ∀ n, θ n < 1) (k : ℕ) :
    volume (cellSet z θ k) ≠ 0 := by
  rw [volume_cellSet]
  exact (ENNReal.ofReal_pos.mpr (len_pos z hθ hθ1 k)).ne'

theorem cellSet_left_union_right (hθ : ∀ n, 0 < θ n) (hθ1 : ∀ n, θ n < 1) (n : ℕ) :
    cellSet z θ (3 * n + 1) ∪ cellSet z θ (3 * n + 2) = cellSet z θ n := by
  have hl := len_pos z hθ hθ1 n
  rw [cellSet_def, cellSet_def, cellSet_def, lo_left, len_left, lo_right, len_right,
    Ioc_union_Ioc_eq_Ioc (by nlinarith [hθ n]) (by nlinarith [hθ1 n])]
  congr 1
  ring

theorem disjoint_left_right (n : ℕ) :
    Disjoint (cellSet z θ (3 * n + 1)) (cellSet z θ (3 * n + 2)) := by
  rw [cellSet_def, cellSet_def, lo_left, len_left, lo_right]
  exact Ioc_disjoint_Ioc_of_le le_rfl

theorem cellSet_left_subset (hθ : ∀ n, 0 < θ n) (hθ1 : ∀ n, θ n < 1) (n : ℕ) :
    cellSet z θ (3 * n + 1) ⊆ cellSet z θ n := by
  rw [← cellSet_left_union_right z hθ hθ1 n]
  exact subset_union_left

theorem cellSet_right_subset (hθ : ∀ n, 0 < θ n) (hθ1 : ∀ n, θ n < 1) (n : ℕ) :
    cellSet z θ (3 * n + 2) ⊆ cellSet z θ n := by
  rw [← cellSet_left_union_right z hθ hθ1 n]
  exact subset_union_right

variable {z}

/-- A fresh unit interval is disjoint from all cells created before. -/
theorem disjoint_fresh (hz : Function.Injective z) (hθ : ∀ n, 0 < θ n) (hθ1 : ∀ n, θ n < 1) {n k : ℕ}
    (hk : k < 3 * n + 3) : Disjoint (cellSet z θ k) (cellSet z θ (3 * n + 3)) := by
  have hu := three_mul_unit_le z hθ hθ1 k
  rw [cellSet_fresh]
  exact (disjoint_unit hz (by omega)).mono_left (cellSet_subset_unit z hθ hθ1 k)

/-- The cells alive at time `n` are pairwise disjoint. -/
theorem cellSet_disjoint (hz : Function.Injective z) (hθ : ∀ n, 0 < θ n) (hθ1 : ∀ n, θ n < 1) (n : ℕ) :
    ∀ i j, n ≤ i → i ≤ 3 * n → n ≤ j → j ≤ 3 * n → i ≠ j →
      Disjoint (cellSet z θ i) (cellSet z θ j) := by
  induction n with
  | zero =>
    intro i j _ hi _ hj hij
    omega
  | succ n ih =>
    have key : ∀ i j, n + 1 ≤ i → i < j → j ≤ 3 * (n + 1) →
        Disjoint (cellSet z θ i) (cellSet z θ j) := by
      intro i j hi hij hj
      by_cases hj' : j ≤ 3 * n
      · exact ih i j (by omega) (by omega) (by omega) hj' (by omega)
      · obtain rfl | rfl | rfl : j = 3 * n + 1 ∨ j = 3 * n + 2 ∨ j = 3 * n + 3 := by omega
        · exact (ih i n (by omega) (by omega) le_rfl (by omega) (by omega)).mono_right
            (cellSet_left_subset z hθ hθ1 n)
        · rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hij) with rfl | hi'
          · exact disjoint_left_right z n
          · exact (ih i n (by omega) (by omega) le_rfl (by omega) (by omega)).mono_right
              (cellSet_right_subset z hθ hθ1 n)
        · exact disjoint_fresh hz hθ hθ1 hij
    intro i j hi hi' hj hj' hij
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · exact key i j hi h hj'
    · exact (key j i hj h hi').symm

/-- The interval cells form a splitting scheme of sets. -/
theorem splitCells (hz : Function.Injective z) (hθ : ∀ n, 0 < θ n) (hθ1 : ∀ n, θ n < 1) :
    SplitCells (volume : Measure ℝ) θ (cellSet z θ) where
  theta_pos := hθ
  theta_lt_one := hθ1
  measurable := measurableSet_cellSet z θ
  measure_ne_top := volume_cellSet_ne_top z θ
  measure_ne_zero := volume_cellSet_ne_zero z hθ hθ1
  disjoint := cellSet_disjoint hz hθ hθ1
  union := cellSet_left_union_right z hθ hθ1
  measure_left n := by
    rw [volume_real_cellSet z hθ hθ1, volume_real_cellSet z hθ hθ1, len_left]
  measure_right n := by
    rw [volume_real_cellSet z hθ hθ1, volume_real_cellSet z hθ hθ1, len_right]

end SCSUpdate.Endpoint
