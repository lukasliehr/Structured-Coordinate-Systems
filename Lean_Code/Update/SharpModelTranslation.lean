module

public import Lean_Code.Update.SharpModelCycle

@[expose] public section

/-!
# Translation modulus of a block-constant vector

Within each length-L block only a strip of width t can change when shifting
by t. Both ends of the interval are treated before reindexing cyclically.
-/
noncomputable section
set_option autoImplicit false
open Finset
namespace SCSUpdate.SharpModel.Cycle
open SCSUpdate.Lattice SCSUpdate.Lattice.Kernel Scalar SCSUpdate.SharpModel.Dyadic

variable {Q L t : ℕ} [NeZero Q]

theorem cell_strip (hL : 0 < L) (hd : L ∣ Q)
    (x : Arr Q) (S : Finset ℕ) {t : ℕ} (ht : S.card ≤ t) (u : ℕ) :
    (∑ i ∈ cell Q L u, if i.val % L ∈ S then (proj L x (idx Q i))^2 else 0) ≤
      ((t : ℝ) / L) * ∑ i ∈ cell Q L u, (proj L x (idx Q i))^2 := by
  rcases (cell Q L u).eq_empty_or_nonempty with h | ⟨j,hj⟩
  · simp [h]
  let G := (cell Q L u).filter fun i => i.val % L ∈ S
  have hcard : G.card ≤ t := by
    refine le_trans (card_le_card_of_injOn (fun i : Fin Q => i.val % L) ?_ ?_) ht
    · exact fun i hi => (mem_filter.mp hi).2
    · intro a ha b hb he
      have ha' := mem_cell.mp (mem_filter.mp ha).1
      have hb' := mem_cell.mp (mem_filter.mp hb).1
      have h := Nat.div_add_mod a.val L
      have h' := Nat.div_add_mod b.val L
      rw [ha'] at h
      rw [hb'] at h'
      change a.val % L = b.val % L at he
      omega
  have hcoord (i : Fin Q) (hi : i ∈ cell Q L u) : proj L x (idx Q i) = proj L x (idx Q j) :=
    proj_coord x (by rw [idx_val, idx_val, mem_cell.mp hi, mem_cell.mp hj])
  have he : (cell Q L u).card = L := by
    rw [← mem_cell.mp hj]
    exact cell_card_at hL hd _
  rw [← sum_filter]
  change ∑ i ∈ G, (proj L x (idx Q i))^2 ≤ _
  rw [sum_congr rfl (fun i hi => congrArg (· ^ 2) (hcoord i (mem_filter.mp hi).1)),
    sum_congr (s₁ := cell Q L u) rfl (fun i hi => congrArg (· ^ 2) (hcoord i hi)),
    sum_const, sum_const, he, nsmul_eq_mul, nsmul_eq_mul, ← mul_assoc,
    div_mul_cancel₀ _ (by positivity : (L : ℝ) ≠ 0)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _)

theorem strip (hL : 0 < L) (hd : L ∣ Q) (x : Arr Q) (S : Finset ℕ) {t : ℕ} (ht : S.card ≤ t) :
    (∑ i, if i.val % L ∈ S then (proj L x (i : ZMod Q))^2 else 0) ≤
      ((t : ℝ) / L) * (countNorm 2 (proj L x))^2 := by
  rw [count_sq, ← Equiv.sum_comp (idx Q) (fun i => (proj L x i)^2),
    ← Equiv.sum_comp (idx Q) (fun i => if i.val % L ∈ S then (proj L x i)^2 else 0)]
  simp only [idx_val]
  rw [fibers L 0, fibers L 0 (fun i => (proj L x (idx Q i))^2), mul_sum]
  exact sum_le_sum fun u _ => cell_strip hL hd x S ht u


theorem left_same (hL : 0 < L) (i : ZMod Q) (h : t ≤ i.val % L) :
    (i - t).val / L = i.val / L := by
  have ht := h.trans (Nat.mod_le _ _)
  have he : i - t = ((i.val - t : ℕ) : ZMod Q) := by
    rw [Nat.cast_sub ht, ZMod.natCast_zmod_val]
  rw [he, ZMod.val_natCast, Nat.mod_eq_of_lt ((Nat.sub_le _ _).trans_lt i.val_lt)]
  refine le_antisymm (Nat.div_le_div_right (Nat.sub_le _ _)) ?_
  rw [Nat.le_div_iff_mul_le hL, Nat.mul_comm]
  have := Nat.div_add_mod i.val L
  omega

theorem right_same (hL : 0 < L) (hd : L ∣ Q) (i : ZMod Q) (h : i.val % L + t < L) :
    (i + t).val / L = i.val / L := by
  have hm := Nat.div_add_mod i.val L
  have hu : i.val + t < (i.val / L + 1) * L := by
    rw [Nat.succ_mul, Nat.mul_comm (i.val/L)]
    omega
  have hi : i.val + t < Q := by
    obtain ⟨k, hk⟩ := hd
    have hl : i.val / L + 1 ≤ k := (Nat.div_lt_iff_lt_mul hL).mpr
      (by rw [Nat.mul_comm, ← hk]; exact i.val_lt)
    exact hu.trans_le ((Nat.mul_le_mul_right L hl).trans_eq ((Nat.mul_comm k _).trans hk.symm))
  have he : i + t = ((i.val + t : ℕ) : ZMod Q) := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val]
  rw [he, ZMod.val_natCast, Nat.mod_eq_of_lt hi]
  exact le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hL).mpr hu))
    (Nat.div_le_div_right (Nat.le_add_right _ _))

theorem strip_change (hL : 0 < L) (hd : L ∣ Q) (ht : t ≤ L) (x : Arr Q) (i : ZMod Q) :
    (move 1 (t : ℤ) (proj L x) i - proj L x i)^2 ≤
      2 * ((if i.val % L ∈ range t then (proj L x i)^2 else 0) +
        (if (i-t).val % L ∈ Ico (L-t) L then (proj L x (i-t))^2 else 0)) := by
  rw [move_apply_one, Int.cast_natCast]
  by_cases he : proj L x (i-t) = proj L x i
  · rw [he, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    split_ifs <;> positivity
  have hl : i.val % L < t := by
    by_contra! h
    exact he (proj_coord x (left_same hL i h))
  have hr : L - t ≤ (i-t).val % L := by
    by_contra! h
    have hh := right_same hL hd (i-t) (t := t) (by omega)
    rw [sub_add_cancel] at hh
    exact he (proj_coord x hh.symm)
  rw [ite_eq_left (mem_range.mpr hl), ite_eq_left (mem_Ico.mpr ⟨hr, Nat.mod_lt _ hL⟩)]
  nlinarith [sq_nonneg (proj L x (i-t) + proj L x i)]

theorem move_proj_sq (hL : 0 < L) (hd : L ∣ Q) (ht : t ≤ L) (x : Arr Q) :
    countNorm 2 (move 1 (t:ℤ) (proj L x) - proj L x)^2 ≤
      4 * (t : ℝ) / L * countNorm 2 x ^ 2 := by
  rw [count_sq]
  simp only [Pi.sub_apply]
  refine (sum_le_sum (fun i _ => strip_change hL hd ht x i)).trans ?_
  have he := Equiv.sum_comp (Equiv.subRight (t : ZMod Q))
    (fun i => if i.val % L ∈ Ico (L-t) L then (proj L x i)^2 else 0)
  simp only [Equiv.subRight_apply] at he
  rw [← mul_sum, sum_add_distrib, he]
  have hh := strip hL hd x (range t) (card_range t).le
  have hh' := strip hL hd x (Ico (L-t) L) (show (Ico (L-t) L).card ≤ t by rw [Nat.card_Ico]; omega)
  refine (mul_le_mul_of_nonneg_left (add_le_add hh hh') (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
  rw [show 4 * (t : ℝ) / L = 4 * ((t : ℝ) / L) by ring]
  nlinarith [mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (countNorm_nonneg _ _) (proj_norm hL hd x) 2)
      (by positivity : 0 ≤ (t:ℝ) / L)]


theorem move_proj (hL : 0 < L) (hd : L ∣ Q) (x : Arr Q) {i : ℤ} {D : ℕ}
    (hi : |(i : ℝ)| ≤ D) (hD : D ≤ L) :
    countNorm 2 (move 1 i (proj L x) - proj L x) ≤ 2 * Real.sqrt (D / (L:ℝ)) * countNorm 2 x := by
  have ht : i.natAbs ≤ D := by
    exact_mod_cast (show (i.natAbs : ℝ) ≤ D by simpa using hi)
  have he : countNorm 2 (move 1 i (proj L x) - proj L x) =
      countNorm 2 (move 1 (i.natAbs : ℤ) (proj L x) - proj L x) := by
    rcases le_total 0 i with hp | hn
    · rw [Int.natCast_natAbs, abs_of_nonneg hp]
    · rw [Int.natCast_natAbs, abs_of_nonpos hn,
        ← move_norm (by norm_num : (0:ℝ) < 2) (by simp : |(1:ℝ)| = 1) i
          (move 1 (-i) (proj L x) - proj L x), map_sub, move_add (by simp),
        add_neg_cancel, move_zero, ← neg_sub, countNorm_neg]
  rw [he]
  have hx := countNorm_nonneg 2 x
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  refine (move_proj_sq hL hd (ht.trans hD) x).trans ?_
  rw [show (2 : ℝ)^2 * (D / (L:ℝ)) = 4 * (D : ℝ) / L by ring]
  gcongr

end SCSUpdate.SharpModel.Cycle
