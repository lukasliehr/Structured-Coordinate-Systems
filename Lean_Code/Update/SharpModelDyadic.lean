module

public import Lean_Code.Update.SharpModelGuards
public import Lean_Code.Update.SharpModelTriples

@[expose] public section

/-!
# Consecutive block averages on a finite interval

Indices start at zero. Block lengths divide the size of the interval when we
use the projection identities. Divisibility between two lengths yields nesting.
-/
noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace

namespace SCSUpdate.SharpModel.Dyadic

abbrev Vec (N : ℕ) := EuclideanSpace ℝ (Fin N)

def cell (N L u : ℕ) := Finset.univ.filter fun i : Fin N => i.val / L = u

variable {N L M u : ℕ}

@[simp] theorem mem_cell {i : Fin N} : i ∈ cell N L u ↔ i.val / L = u := by simp [cell]

theorem cell_bounds (hL : 0 < L) {i : Fin N} :
    i ∈ cell N L u ↔ u * L ≤ i.val ∧ i.val < u * L + L := by
  rw [mem_cell, le_antisymm_iff, ← Nat.lt_succ_iff,
    Nat.div_lt_iff_lt_mul hL, Nat.le_div_iff_mul_le hL, Nat.succ_mul, and_comm]

theorem cell_card (hL : 0 < L) (hu : (u + 1) * L ≤ N) : (cell N L u).card = L := by
  conv_rhs => rw [← Finset.card_range L]
  apply Finset.card_bij' (fun i _ => i.val - u * L) (fun j hj => ⟨u * L + j, by
    rw [Nat.succ_mul] at hu
    have := Finset.mem_range.mp hj
    omega⟩)
  · intro i hi
    have := (cell_bounds hL).mp hi
    exact Fin.ext (by dsimp; omega)
  · intro i hi
    exact Nat.add_sub_cancel_left _ _
  · intro i hi
    have := (cell_bounds hL).mp hi
    exact Finset.mem_range.mpr (by omega)
  · intro j hj
    apply (cell_bounds hL).mpr
    have := Finset.mem_range.mp hj
    simp [this]

theorem cell_card_at (hL : 0 < L) (hd : L ∣ N) (i : Fin N) :
    (cell N L (i.val / L)).card = L := by
  apply cell_card hL
  obtain ⟨m, hm⟩ := hd
  have hi : i.val / L < m := (Nat.div_lt_iff_lt_mul hL).mpr (by rw [mul_comm, ← hm]; exact i.isLt)
  exact (Nat.mul_le_mul_right L hi).trans_eq ((Nat.mul_comm m _).trans hm.symm)

theorem cell_card_le (hL : 0 < L) (hd : L ∣ N) : (cell N L u).card ≤ L := by
  rcases (cell N L u).eq_empty_or_nonempty with h | ⟨i, hi⟩
  · simp [h]
  · rw [← mem_cell.mp hi, cell_card_at hL hd]

theorem cell_coarser {i j : Fin N} (h : L ∣ M) (he : i.val / L = j.val / L) :
    i.val / M = j.val / M := by
  obtain ⟨k, rfl⟩ := h
  rw [← Nat.div_div_eq_div_mul, he, Nat.div_div_eq_div_mul]

def C (L : ℕ) (x : Vec N) : Vec N :=
  WithLp.toLp 2 fun i => (L : ℝ)⁻¹ * ∑ j ∈ cell N L (i.val / L), x j

theorem C_apply (x : Vec N) (i : Fin N) :
    C L x i = (L : ℝ)⁻¹ * ∑ j ∈ cell N L (i.val / L), x j := rfl

theorem C_one (x : Vec N) : C 1 x = x := by
  apply PiLp.ext
  intro i
  have h : cell N 1 i.val = {i} := by
    ext j
    simp [Fin.ext_iff]
  simp [C_apply, h]

theorem C_const (x : Vec N) {i j : Fin N} (h : i.val / L = j.val / L) :
    C L x i = C L x j := by rw [C_apply, C_apply, h]

theorem C_nested (hL : 0 < L) (hd : L ∣ N) (hLM : L ∣ M) (x : Vec N) :
    C L (C M x) = C M x := by
  apply PiLp.ext
  intro i
  rw [C_apply]
  have h (j : Fin N) (hj : j ∈ cell N L (i.val / L)) :
      C M x j = C M x i := C_const x (cell_coarser hLM (mem_cell.mp hj))
  rw [Finset.sum_congr rfl h, Finset.sum_const, cell_card_at hL hd, nsmul_eq_mul,
    inv_mul_cancel_left₀ (by positivity : (L : ℝ) ≠ 0)]

theorem C_symm (L : ℕ) (x y : Vec N) : ⟪C L x, y⟫_ℝ = ⟪x, C L y⟫_ℝ := by
  simp only [PiLp.inner_apply, Real.inner_apply, C_apply, cell, Finset.sum_filter,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i.val / L = j.val / L
  · simp only [h, ite_true]
    ring
  · simp [h, Ne.symm h]

def averages (s N : ℕ) (len : ℕ → ℕ) (pos : ∀ i < s, 0 < len i)
    (div : ∀ i < s, len i ∣ N) (nested : ∀ i j, i ≤ j → j < s → len i ∣ len j) :
    Averages (Vec N) s where
  C i := C (len i)
  symm _ _ := C_symm _
  nested i j hij hj := C_nested (pos i (hij.trans_lt hj)) (div i (hij.trans_lt hj))
    (nested i j hij hj)

end SCSUpdate.SharpModel.Dyadic
