module

public import Lean_Code.Update.SharpModelCuts

@[expose] public section

/-!
# Changing a single row in a weighted Haar norm

The terms beyond the Euclidean energy depend on block sums. A perturbation
at one site affects a single block at each scale. Summing the two boundary
fragment estimates gives uniform bounds for this error.
-/
noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace
namespace SCSUpdate.SharpModel.Dyadic

variable {N L m : ℕ}

theorem point_bound (hd : 2^m ∣ N) {q : ℝ} (h₁ : 8/9 ≤ q) (h₂ : q ≤ 9/8)
    (x : Vec N) (i : Fin N) : x i ^ 2 ≤ 128 * W m q x := by
  have hq : 0 < q := by linarith
  have hh := weighted_piece hd h₁ h₂ i.val false x
  have hp : piece 1 i.val false x = x i := by
    have hg : fragment N 1 i.val false = {i} := by
      ext j
      simp [fragment, Fin.ext_iff]
      omega
    simp [piece, hg]
  have hle := (Finset.single_le_sum (f := fun j => q^j * piece (2^j) i.val false x ^ 2)
    (fun j _ => by positivity) (Finset.mem_range.mpr (Nat.succ_pos m))).trans hh
  simpa only [pow_zero, one_mul, hp] using hle

def localEnergy (L t : ℕ) (x : Vec N) : ℝ :=
  (∑ i ∈ cell N L (t / L), x i)^2 / (L : ℝ)

theorem localEnergy_nonneg (L t : ℕ) (x : Vec N) : 0 ≤ localEnergy L t x := by
  unfold localEnergy
  positivity

theorem localEnergy_le (L t : ℕ) (x : Vec N) :
    localEnergy L t x ≤ 2 * (piece L t true x ^ 2 + piece L t false x ^ 2) := by
  have hs : ∑ i ∈ cell N L (t / L), x i =
      ∑ i ∈ fragment N L t true, x i + ∑ i ∈ fragment N L t false, x i := by
    simpa only [fragment, Bool.false_eq_true, ite_true, ite_false] using
      (Finset.sum_filter_add_sum_filter_not (cell N L (t / L)) (fun i => i.val < t) (fun i => x i)).symm
  rw [localEnergy, hs, piece_sq, piece_sq, ← add_div, mul_div_assoc']
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  nlinarith [sq_nonneg ((∑ i ∈ fragment N L t true, x i) - ∑ i ∈ fragment N L t false, x i)]

theorem localEnergy_weighted (hd : 2^m ∣ N) {q : ℝ} (h₁ : 8/9 ≤ q) (h₂ : q ≤ 9/8)
    (t : ℕ) (x : Vec N) :
    ∑ j ∈ Finset.range m, q^j * localEnergy (2^(j+1)) t x ≤ 576 * W m q x := by
  have hq : 0 < q := by linarith
  refine (Finset.sum_le_sum (s := Finset.range m) (fun j _ =>
    mul_le_mul_of_nonneg_left (localEnergy_le (2^(j+1)) t x) (pow_nonneg hq.le j))).trans ?_
  simp only [mul_add, Finset.sum_add_distrib, mul_left_comm (q ^ _) (2:ℝ),
    ← Finset.mul_sum]
  linarith [shifted_piece hd h₁ h₂ t true x, shifted_piece hd h₁ h₂ t false x]

theorem localEnergy_diff (hL : 0 < L) (hd : L ∣ N) (i : Fin N) (x y : Vec N)
    (he : ∀ j, j ≠ i → x j = y j) :
    ‖C L x‖^2 - ‖C L y‖^2 = localEnergy L i.val x - localEnergy L i.val y := by
  rw [C_energy hL hd _ i.val, C_energy hL hd _ i.val, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem (i.val / L)
      (Finset.mem_range.mpr (by have := Nat.div_le_self i.val L; omega))]
  · rfl
  · intro j _ hj
    have hh (l : Fin N) (hl : l ∈ cell N L j) : x l = y l :=
      he l (by intro h; subst l; exact hj (mem_cell.mp hl).symm)
    rw [Finset.sum_congr rfl hh, sub_self]


theorem row_change (hd : 2^m ∣ N) {q : ℝ} (h₁ : 8/9 ≤ q) (h₂ : q ≤ 9/8)
    (i : Fin N) (x y : Vec N) (he : ∀ j, j ≠ i → x j = y j) :
    |(W m q x - W m q y) - (‖x‖^2 - ‖y‖^2)| ≤
      576 * |q - 1| * (W m q x + W m q y) := by
  let F (z : Vec N) := ∑ j ∈ Finset.range m, q^j * localEnergy (2^(j+1)) i.val z
  have ha : (W m q x - W m q y) - (‖x‖^2 - ‖y‖^2) = (q-1) * (F x - F y) := by
    rw [W_alt hd q x, W_alt hd q y]
    have hsum : ∑ j ∈ Finset.range m, q^j * ‖C (2^(j+1)) x‖^2 -
        ∑ j ∈ Finset.range m, q^j * ‖C (2^(j+1)) y‖^2 = F x - F y := by
      unfold F
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      have hd' : 2^(j+1) ∣ N := (pow_dvd_pow _ (Finset.mem_range.mp hj)).trans hd
      rw [← mul_sub, ← mul_sub, localEnergy_diff (by positivity) hd' i _ _ he]
    rw [← hsum]
    ring
  have hq : 0 < q := by linarith
  have hf (z : Vec N) : |F z| ≤ 576 * W m q z := by
    rw [abs_of_nonneg (show 0 ≤ F z from Finset.sum_nonneg fun j _ =>
      mul_nonneg (pow_nonneg hq.le j) (localEnergy_nonneg _ _ _))]
    exact localEnergy_weighted hd h₁ h₂ _ z
  rw [ha, abs_mul]
  exact (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hf x) (hf y)))
    (abs_nonneg _)).trans_eq (by ring)

/-- A finite collection of row changes with an auxiliary energy. The
auxiliary and Euclidean changes together cost at most ε times the input. -/
theorem row_changes {ι : Type*} [Fintype ι] (hd : 2^m ∣ N) {q : ℝ}
    (h₁ : 8/9 ≤ q) (h₂ : q ≤ 9/8) (i : Fin N) (x y : ι → Vec N)
    (he : ∀ l j, j ≠ i → x l j = y l j)
    {A B ε : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hE : (A + ∑ l, ‖x l‖^2) - (B + ∑ l, ‖y l‖^2) ≤ ε * (B + ∑ l, W m q (y l))) :
    (1 - 576 * |q-1|) * (A + ∑ l, W m q (x l)) ≤
      (1 + ε + 576 * |q-1|) * (B + ∑ l, W m q (y l)) := by
  have hh := Finset.sum_le_sum (s := Finset.univ) fun l _ =>
    (le_abs_self _).trans (row_change hd h₁ h₂ i (x l) (y l) (he l))
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib] at hh
  linarith [mul_nonneg (abs_nonneg (q-1)) hA, mul_nonneg (abs_nonneg (q-1)) hB]

end SCSUpdate.SharpModel.Dyadic
