module

public import Lean_Code.PositiveL1.Abstract

@[expose] public section

/-! The splitting argument of `StructuredBases.PositiveL1` with proportions indexed
by the parent. Completing a pair is contractive, so each bound involves just the
proportion of the pair at the cut. -/

noncomputable section
set_option autoImplicit false

open StructuredBases.PositiveL1 (splitSeq splitSeq_odd splitSeq_even splitSeq_zero
  splitSeq_induction index_cases sVec rVec cellOp cellOp_apply cellSpan)

namespace SCSUpdate.Endpoint

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- At odd cuts all pairs are complete. At an even positive cut one vector of
the current pair is present. -/
def excess (θ : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => if k % 2 = 0 then 0 else 2 * θ (k / 2)

@[simp] theorem excess_odd (θ : ℕ → ℝ) (n : ℕ) : excess θ (2 * n + 1) = 0 := by
  simp [excess]

@[simp] theorem excess_even (θ : ℕ → ℝ) (n : ℕ) : excess θ (2 * n + 2) = 2 * θ n := by
  simp [excess, show (2 * n + 1) % 2 = 1 by omega, show (2 * n + 1) / 2 = n by omega]

/-- Hypotheses on the normalised cell vectors `e k` and the cell functionals `φ k`.
The cells alive at time `n` are those with index in `Finset.Icc n (3 * n)`. -/
structure SplitSystem (θ : ℕ → ℝ) (e : ℕ → X) (φ : ℕ → X →L[𝕜] 𝕜) : Prop where
  theta_nonneg : ∀ n, 0 ≤ θ n
  theta_le_one : ∀ n, θ n ≤ 1
  /-- The cell vectors have norm at most one. -/
  norm_le : ∀ k, ‖e k‖ ≤ 1
  /-- The functionals of the cells alive at a given time have total size at most one. -/
  sum_le : ∀ n f, ∑ k ∈ Finset.Icc n (3 * n), ‖φ k f‖ ≤ ‖f‖
  /-- The vectors and the functionals of the cells alive at a given time are biorthogonal. -/
  dual : ∀ n, ∀ i ∈ Finset.Icc n (3 * n), ∀ j ∈ Finset.Icc n (3 * n),
    φ i (e j) = if i = j then 1 else 0
  /-- The vector of a cell is a convex combination of the vectors of its two parts. -/
  split : ∀ n, e n = (θ n : 𝕜) • e (3 * n + 1) + (1 - (θ n : 𝕜)) • e (3 * n + 2)

namespace SplitSystem

variable {θ : ℕ → ℝ} {e : ℕ → X} {φ : ℕ → X →L[𝕜] 𝕜}

theorem norm_theta (h : SplitSystem θ e φ) (n : ℕ) : ‖(θ n : 𝕜)‖ = θ n := by
  rw [RCLike.norm_ofReal, abs_of_nonneg (h.theta_nonneg n)]

theorem norm_one_sub_theta (h : SplitSystem θ e φ) (n : ℕ) : ‖1 - (θ n : 𝕜)‖ = 1 - θ n := by
  have : (1 - (θ n : 𝕜)) = ((1 - θ n : ℝ) : 𝕜) := by push_cast; ring
  rw [this, RCLike.norm_ofReal, abs_of_nonneg (by linarith [h.theta_le_one n])]

theorem cellOp_cell (h : SplitSystem θ e φ) (t : ℕ → X) {m j : ℕ}
    (hj : j ∈ Finset.Icc m (3 * m)) : cellOp φ t m (e j) = t j := by
  rw [cellOp_apply, Finset.sum_congr rfl fun k hk => by rw [h.dual m k hk j hj]]
  simp [hj]

theorem norm_cellOp_le (h : SplitSystem θ e φ) (t : ℕ → X) (m : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (ht : ∀ k ∈ Finset.Icc m (3 * m), ‖t k‖ ≤ C) (f : X) : ‖cellOp φ t m f‖ ≤ C * ‖f‖ := by
  rw [cellOp_apply]
  calc ‖∑ k ∈ Finset.Icc m (3 * m), φ k f • t k‖
      ≤ ∑ k ∈ Finset.Icc m (3 * m), ‖φ k f • t k‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.Icc m (3 * m), ‖φ k f‖ * C := Finset.sum_le_sum fun k hk => by
        rw [norm_smul]; exact mul_le_mul_of_nonneg_left (ht k hk) (norm_nonneg _)
    _ = (∑ k ∈ Finset.Icc m (3 * m), ‖φ k f‖) * C := by rw [Finset.sum_mul]
    _ ≤ ‖f‖ * C := mul_le_mul_of_nonneg_right (h.sum_le m f) hC
    _ = C * ‖f‖ := mul_comm _ _

theorem norm_rVec_le (h : SplitSystem θ e φ) (n k : ℕ) : ‖rVec e n k‖ ≤ 1 := by
  unfold rVec
  split_ifs
  · exact h.norm_le k
  · rw [norm_neg]; exact h.norm_le n
  · exact h.norm_le n

theorem norm_sVec_le (h : SplitSystem θ e φ) (n k : ℕ) : ‖sVec 𝕜 (θ n) e n k‖ ≤ 1 + 2 * θ n := by
  have h0 := h.theta_nonneg n
  have h1 := h.theta_le_one n
  have ha : ∀ x : X, ‖x‖ ≤ 1 → ‖(θ n : 𝕜) • x‖ ≤ θ n := fun x hx => by
    rw [norm_smul, h.norm_theta]
    exact mul_le_of_le_one_right h0 hx
  have hb : ∀ x : X, ‖x‖ ≤ 1 → ‖(1 - (θ n : 𝕜)) • x‖ ≤ 1 - θ n := fun x hx => by
    rw [norm_smul, h.norm_one_sub_theta]
    exact mul_le_of_le_one_right (by linarith) hx
  unfold sVec
  split_ifs
  · linarith [h.norm_le k]
  · linarith [norm_sub_le ((θ n : 𝕜) • e (3 * n + 1)) ((1 - (θ n : 𝕜)) • e (3 * n + 3)),
      ha _ (h.norm_le (3 * n + 1)), hb _ (h.norm_le (3 * n + 3))]
  · linarith [norm_add₃_le (a := (θ n : 𝕜) • e (3 * n + 1)) (b := e (3 * n + 2))
        (c := (θ n : 𝕜) • e (3 * n + 3)),
      ha _ (h.norm_le (3 * n + 1)), h.norm_le (3 * n + 2), ha _ (h.norm_le (3 * n + 3))]
  · linarith [norm_sub_le ((1 - (θ n : 𝕜)) • e (3 * n + 3)) ((θ n : 𝕜) • e (3 * n + 1)),
      ha _ (h.norm_le (3 * n + 1)), hb _ (h.norm_le (3 * n + 3))]

/-! ### The operator `R` -/

/-- The norm one operator of step `n`: it fixes the cells alive at time `n` and kills the
two new vectors of step `n`. -/
def R (_h : SplitSystem θ e φ) (n : ℕ) : X →L[𝕜] X := cellOp φ (rVec e n) (n + 1)

theorem norm_R_le (h : SplitSystem θ e φ) (n : ℕ) (f : X) : ‖h.R n f‖ ≤ ‖f‖ := by
  have := h.norm_cellOp_le (rVec e n) (n + 1) zero_le_one (fun k _ => h.norm_rVec_le n k) f
  rwa [one_mul] at this

theorem R_cell (h : SplitSystem θ e φ) {n j : ℕ} (h1 : n + 1 ≤ j) (h2 : j ≤ 3 * n) :
    h.R n (e j) = e j := by
  rw [R, h.cellOp_cell _ (Finset.mem_Icc.mpr ⟨h1, by omega⟩), rVec, ite_eq_left h2]

theorem R_left (h : SplitSystem θ e φ) (n : ℕ) : h.R n (e (3 * n + 1)) = e n := by
  rw [R, h.cellOp_cell _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), rVec,
    ite_eq_right (by omega), ite_eq_right (by omega)]

theorem R_right (h : SplitSystem θ e φ) (n : ℕ) : h.R n (e (3 * n + 2)) = e n := by
  rw [R, h.cellOp_cell _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), rVec,
    ite_eq_right (by omega), ite_eq_right (by omega)]

theorem R_fresh (h : SplitSystem θ e φ) (n : ℕ) : h.R n (e (3 * n + 3)) = -e n := by
  rw [R, h.cellOp_cell _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), rVec,
    ite_eq_right (by omega), ite_eq_left rfl]

theorem R_parent (h : SplitSystem θ e φ) (n : ℕ) : h.R n (e n) = e n := by
  conv_lhs => rw [h.split n]
  rw [map_add, map_smul, map_smul, h.R_left, h.R_right, ← add_smul]
  simp

theorem R_odd (h : SplitSystem θ e φ) (n : ℕ) : h.R n (splitSeq e (2 * n + 1)) = 0 := by
  rw [splitSeq_odd, map_add, h.R_right, h.R_fresh, add_neg_cancel]

theorem R_even (h : SplitSystem θ e φ) (n : ℕ) : h.R n (splitSeq e (2 * n + 2)) = 0 := by
  rw [splitSeq_even, map_add, h.R_left, h.R_fresh, add_neg_cancel]

/-! ### The operator `S` -/

/-- The operator of step `n` of norm at most `1 + 2 θ n`: it fixes the cells alive at time
`n` and the first new vector of step `n`, and kills the second one. -/
def S (_h : SplitSystem θ e φ) (n : ℕ) : X →L[𝕜] X := cellOp φ (sVec 𝕜 (θ n) e n) (n + 1)

theorem norm_S_le (h : SplitSystem θ e φ) (n : ℕ) (f : X) : ‖h.S n f‖ ≤ (1 + 2 * θ n) * ‖f‖ :=
  h.norm_cellOp_le (sVec 𝕜 (θ n) e n) (n + 1) (by linarith [h.theta_nonneg n])
    (fun k _ => h.norm_sVec_le n k) f

theorem S_cell (h : SplitSystem θ e φ) {n j : ℕ} (h1 : n + 1 ≤ j) (h2 : j ≤ 3 * n) :
    h.S n (e j) = e j := by
  rw [S, h.cellOp_cell _ (Finset.mem_Icc.mpr ⟨h1, by omega⟩), sVec, ite_eq_left h2]

theorem S_left (h : SplitSystem θ e φ) (n : ℕ) :
    h.S n (e (3 * n + 1)) = (θ n : 𝕜) • e (3 * n + 1) - (1 - (θ n : 𝕜)) • e (3 * n + 3) := by
  rw [S, h.cellOp_cell _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), sVec,
    ite_eq_right (by omega), ite_eq_left rfl]

theorem S_right (h : SplitSystem θ e φ) (n : ℕ) :
    h.S n (e (3 * n + 2)) =
      (θ n : 𝕜) • e (3 * n + 1) + e (3 * n + 2) + (θ n : 𝕜) • e (3 * n + 3) := by
  rw [S, h.cellOp_cell _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), sVec,
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]

theorem S_fresh (h : SplitSystem θ e φ) (n : ℕ) :
    h.S n (e (3 * n + 3)) = (1 - (θ n : 𝕜)) • e (3 * n + 3) - (θ n : 𝕜) • e (3 * n + 1) := by
  rw [S, h.cellOp_cell _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), sVec,
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

theorem S_parent (h : SplitSystem θ e φ) (n : ℕ) : h.S n (e n) = e n := by
  conv_lhs => rw [h.split n]
  rw [map_add, map_smul, map_smul, h.S_left, h.S_right]
  conv_rhs => rw [h.split n]
  module

theorem S_odd (h : SplitSystem θ e φ) (n : ℕ) :
    h.S n (splitSeq e (2 * n + 1)) = splitSeq e (2 * n + 1) := by
  rw [splitSeq_odd, map_add, h.S_right, h.S_fresh]
  module

theorem S_even (h : SplitSystem θ e φ) (n : ℕ) : h.S n (splitSeq e (2 * n + 2)) = 0 := by
  rw [splitSeq_even, map_add, h.S_left, h.S_fresh]
  module

/-! ### The spans of the cells alive at a given time -/

theorem cell_mem_cellSpan (_h : SplitSystem θ e φ) {n k : ℕ} (h1 : n ≤ k) (h2 : k ≤ 3 * n) :
    e k ∈ cellSpan 𝕜 e n :=
  Submodule.subset_span ⟨k, ⟨h1, h2⟩, rfl⟩

theorem cellSpan_le_succ (h : SplitSystem θ e φ) (n : ℕ) :
    cellSpan 𝕜 e n ≤ cellSpan 𝕜 e (n + 1) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨k, ⟨h1, h2⟩, rfl⟩
  rcases Nat.eq_or_lt_of_le h1 with rfl | h1'
  · rw [SetLike.mem_coe, h.split n]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (h.cell_mem_cellSpan (by omega) (by omega)))
      (Submodule.smul_mem _ _ (h.cell_mem_cellSpan (by omega) (by omega)))
  · exact h.cell_mem_cellSpan (by omega) (by omega)

theorem R_eq_self (h : SplitSystem θ e φ) {n : ℕ} {x : X} (hx : x ∈ cellSpan 𝕜 e n) :
    h.R n x = x := by
  have key : Set.EqOn (h.R n : X →ₗ[𝕜] X) (LinearMap.id : X →ₗ[𝕜] X) (e '' Set.Icc n (3 * n)) := by
    rintro _ ⟨k, ⟨h1, h2⟩, rfl⟩
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1'
    · exact h.R_parent _
    · exact h.R_cell h1' h2
  exact LinearMap.eqOn_span key hx

theorem S_eq_self (h : SplitSystem θ e φ) {n : ℕ} {x : X} (hx : x ∈ cellSpan 𝕜 e n) :
    h.S n x = x := by
  have key : Set.EqOn (h.S n : X →ₗ[𝕜] X) (LinearMap.id : X →ₗ[𝕜] X) (e '' Set.Icc n (3 * n)) := by
    rintro _ ⟨k, ⟨h1, h2⟩, rfl⟩
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1'
    · exact h.S_parent _
    · exact h.S_cell h1' h2
  exact LinearMap.eqOn_span key hx

theorem splitSeq_mem_cellSpan (h : SplitSystem θ e φ) (n : ℕ) :
    ∀ k < 2 * n + 1, splitSeq e k ∈ cellSpan 𝕜 e n := by
  induction n with
  | zero =>
    intro k hk
    obtain rfl : k = 0 := by omega
    exact h.cell_mem_cellSpan le_rfl (by omega)
  | succ n ih =>
    intro k hk
    by_cases hk' : k < 2 * n + 1
    · exact h.cellSpan_le_succ n (ih k hk')
    · obtain rfl | rfl : k = 2 * n + 1 ∨ k = 2 * n + 2 := by omega
      · rw [splitSeq_odd]
        exact Submodule.add_mem _ (h.cell_mem_cellSpan (by omega) (by omega))
          (h.cell_mem_cellSpan (by omega) (by omega))
      · rw [splitSeq_even]
        exact Submodule.add_mem _ (h.cell_mem_cellSpan (by omega) (by omega))
          (h.cell_mem_cellSpan (by omega) (by omega))

theorem partialSum_mem_cellSpan (h : SplitSystem θ e φ) (a : ℕ → 𝕜) (n : ℕ) :
    ∑ k ∈ Finset.range (2 * n + 1), a k • splitSeq e k ∈ cellSpan 𝕜 e n :=
  Submodule.sum_mem _ fun k hk =>
    Submodule.smul_mem _ _ (h.splitSeq_mem_cellSpan n k (Finset.mem_range.mp hk))

/-! ### Prefix bounds -/

theorem R_partialSum (h : SplitSystem θ e φ) (a : ℕ → 𝕜) (n : ℕ) :
    h.R n (∑ k ∈ Finset.range (2 * (n + 1) + 1), a k • splitSeq e k) =
      ∑ k ∈ Finset.range (2 * n + 1), a k • splitSeq e k := by
  have hn : 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 := by ring
  rw [hn, Finset.sum_range_succ, Finset.sum_range_succ, map_add, map_add, map_smul, map_smul,
    h.R_eq_self (h.partialSum_mem_cellSpan a n), h.R_odd, h.R_even]
  simp

theorem S_partialSum (h : SplitSystem θ e φ) (a : ℕ → 𝕜) (n : ℕ) :
    h.S n (∑ k ∈ Finset.range (2 * (n + 1) + 1), a k • splitSeq e k) =
      ∑ k ∈ Finset.range (2 * n + 2), a k • splitSeq e k := by
  have hn : 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 := by ring
  rw [hn, Finset.sum_range_succ, Finset.sum_range_succ, map_add, map_add, map_smul, map_smul,
    h.S_eq_self (h.partialSum_mem_cellSpan a n), h.S_odd, h.S_even]
  simp

theorem norm_partialSum_odd_mono (h : SplitSystem θ e φ) (a : ℕ → 𝕜) {n m : ℕ} (hnm : n ≤ m) :
    ‖∑ k ∈ Finset.range (2 * n + 1), a k • splitSeq e k‖ ≤
      ‖∑ k ∈ Finset.range (2 * m + 1), a k • splitSeq e k‖ := by
  induction m, hnm using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih =>
    refine ih.trans ?_
    rw [← h.R_partialSum a m]
    exact h.norm_R_le m _

theorem norm_partialSum_le_odd (h : SplitSystem θ e φ) (a : ℕ → 𝕜) {N m : ℕ}
    (hN : N ≤ 2 * m + 1) :
    ‖∑ k ∈ Finset.range N, a k • splitSeq e k‖ ≤
      (1 + excess θ N) * ‖∑ k ∈ Finset.range (2 * m + 1), a k • splitSeq e k‖ := by
  induction N using index_cases with
  | zero => simp [excess]
  | odd n =>
    rw [excess_odd, add_zero, one_mul]
    exact h.norm_partialSum_odd_mono a (by omega)
  | even n =>
    rw [excess_even, ← h.S_partialSum a n]
    exact (h.norm_S_le n _).trans
      (mul_le_mul_of_nonneg_left (h.norm_partialSum_odd_mono a (by omega))
        (by linarith [h.theta_nonneg n]))

/-- **Prefix bound** for the sequence `splitSeq e`. -/
theorem prefix_bound (h : SplitSystem θ e φ) (N M : ℕ) (a : ℕ → 𝕜) (hNM : N ≤ M) :
    ‖∑ k ∈ Finset.range N, a k • splitSeq e k‖ ≤
      (1 + excess θ N) * ‖∑ k ∈ Finset.range M, a k • splitSeq e k‖ := by
  set a' : ℕ → 𝕜 := fun k => if k < M then a k else 0 with ha'
  have h1 : ∑ k ∈ Finset.range N, a k • splitSeq e k =
      ∑ k ∈ Finset.range N, a' k • splitSeq e k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have : k < M := lt_of_lt_of_le (Finset.mem_range.mp hk) hNM
    simp [ha', this]
  have h2 : ∑ k ∈ Finset.range M, a k • splitSeq e k =
      ∑ k ∈ Finset.range (2 * M + 1), a' k • splitSeq e k := by
    have hsub : Finset.range M ⊆ Finset.range (2 * M + 1) :=
      Finset.range_subset_range.mpr (by omega)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun k hk => ?_
      simp [ha', Finset.mem_range.mp hk]
    · intro k _ hk
      have : ¬ k < M := fun hlt => hk (Finset.mem_range.mpr hlt)
      simp [ha', this]
  rw [h1, h2]
  exact h.norm_partialSum_le_odd a' (by omega)

/-! ### Nonvanishing and spans -/

theorem cell_ne_zero (h : SplitSystem θ e φ) (k : ℕ) : e k ≠ 0 := by
  intro hk
  have hmem : k ∈ Finset.Icc k (3 * k) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have := h.dual k k hmem k hmem
  rw [hk, map_zero, ite_eq_left rfl] at this
  exact zero_ne_one this

theorem add_fresh_ne_zero (h : SplitSystem θ e φ) {n i : ℕ} (h1 : n + 1 ≤ i)
    (h2 : i < 3 * n + 3) : e i + e (3 * n + 3) ≠ 0 := by
  intro hz
  have hm : ∀ j, n + 1 ≤ j → j ≤ 3 * n + 3 → j ∈ Finset.Icc (n + 1) (3 * (n + 1)) :=
    fun j hj hj' => Finset.mem_Icc.mpr ⟨hj, by omega⟩
  have := congrArg (φ (3 * n + 3)) hz
  rw [map_add, map_zero, h.dual (n + 1) _ (hm _ (by omega) le_rfl) _ (hm _ h1 h2.le),
    h.dual (n + 1) _ (hm _ (by omega) le_rfl) _ (hm _ (by omega) le_rfl),
    ite_eq_right (by omega), ite_eq_left rfl, zero_add] at this
  exact one_ne_zero this

theorem splitSeq_ne_zero (h : SplitSystem θ e φ) (k : ℕ) : splitSeq e k ≠ 0 := by
  induction k using index_cases with
  | zero => simpa using h.cell_ne_zero 0
  | odd n =>
    rw [splitSeq_odd]
    exact h.add_fresh_ne_zero (by omega) (by omega)
  | even n =>
    rw [splitSeq_even]
    exact h.add_fresh_ne_zero (by omega) (by omega)

/-- Every cell vector lies in the span of the sequence `splitSeq e`. -/
theorem cell_mem_span_splitSeq (h : SplitSystem θ e φ) (n : ℕ) :
    ∀ k ≤ 3 * n, e k ∈ Submodule.span 𝕜 (Set.range (splitSeq e)) := by
  set W := Submodule.span 𝕜 (Set.range (splitSeq e)) with hW
  have hb : ∀ k, splitSeq e k ∈ W := fun k => Submodule.subset_span ⟨k, rfl⟩
  induction n with
  | zero =>
    intro k hk
    obtain rfl : k = 0 := by omega
    simpa using hb 0
  | succ n ih =>
    intro k hk
    have hD : e n ∈ W := ih n (by omega)
    have hu : e (3 * n + 2) + e (3 * n + 3) ∈ W := by
      simpa [splitSeq_odd] using hb (2 * n + 1)
    have hv : e (3 * n + 1) + e (3 * n + 3) ∈ W := by
      simpa [splitSeq_even] using hb (2 * n + 2)
    have hJ : e (3 * n + 3) ∈ W := by
      have : e (3 * n + 3) = (1 - (θ n : 𝕜)) • (e (3 * n + 2) + e (3 * n + 3)) +
          (θ n : 𝕜) • (e (3 * n + 1) + e (3 * n + 3)) - e n := by
        rw [h.split n]; module
      rw [this]
      exact Submodule.sub_mem _
        (Submodule.add_mem _ (Submodule.smul_mem _ _ hu) (Submodule.smul_mem _ _ hv)) hD
    by_cases hk' : k ≤ 3 * n
    · exact ih k hk'
    · obtain rfl | rfl | rfl : k = 3 * n + 1 ∨ k = 3 * n + 2 ∨ k = 3 * n + 3 := by omega
      · have : e (3 * n + 1) = e (3 * n + 1) + e (3 * n + 3) - e (3 * n + 3) := by abel
        rw [this]; exact Submodule.sub_mem _ hv hJ
      · have : e (3 * n + 2) = e (3 * n + 2) + e (3 * n + 3) - e (3 * n + 3) := by abel
        rw [this]; exact Submodule.sub_mem _ hu hJ
      · exact hJ

/-- The sequence `splitSeq e` and the cell vectors have the same linear span. -/
theorem span_splitSeq (h : SplitSystem θ e φ) :
    Submodule.span 𝕜 (Set.range (splitSeq e)) = Submodule.span 𝕜 (Set.range e) := by
  have hc : ∀ i, e i ∈ Submodule.span 𝕜 (Set.range e) := fun i => Submodule.subset_span ⟨i, rfl⟩
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    exact splitSeq_induction e (P := fun x => x ∈ Submodule.span 𝕜 (Set.range e)) hc
      (fun i j => Submodule.add_mem _ (hc i) (hc j)) k
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    exact h.cell_mem_span_splitSeq k k (by omega)

end SplitSystem

end SCSUpdate.Endpoint
