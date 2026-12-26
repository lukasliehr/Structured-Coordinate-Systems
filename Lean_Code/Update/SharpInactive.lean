module

public import Lean_Code.Update.SharpAxes

@[expose] public section

/-! Bounds for contributions from inactive copies. Off the origin the lines
are disjoint, so in each mixed product at least one factor is an error. -/
noncomputable section
open Finset
namespace SCSUpdate.SharpModel.Axis
variable {G : Type} [Fintype G] [DecidableEq G] [Zero G] {k : ℕ}
    {a : G → ℝ} (w : Fin k → G → ℝ)

def mixTerm (a : G → ℝ) (w : Fin k → G → ℝ) (i j : Fin k) (z : Fin k → G) :=
  if i = j then 0 else |arm a w i z| * |arm a w j z|

lemma diff_tail (ha : a 0 = 1) (i : Fin k) :
    tail (arm a w i - line w i) = (energy a ^ (k-1) - 1) * energy (w i) := by
  have hh := diagonal w i ha
  rw [split, Pi.sub_apply, arm_zero _ _ ha] at hh
  simpa [line] using hh

lemma mass_tail (ha : a 0 = 1) :
    (∑ z ∈ univ.erase 0, ∑ i, arm a w i z ^ 2) =
      (∑ i, tail (w i)) + (energy a ^ (k-1) - 1) * total w := by
  rw [sum_comm,total,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have hh := arm_energy w i a
  rw [split (arm _ _ _), arm_zero _ _ ha] at hh
  change tail (arm a w i) = _
  linarith [split (w i)]

lemma punctured (_ha : a 0 = 1) (i : Fin k) :
    tail (arm a w i) ≤ energy (w i) * energy a ^ (k-1) := by
  rw [← arm_energy w i a,split (arm _ _ _)]
  exact le_add_of_nonneg_right (sq_nonneg _)

lemma pair_bound (ha : a 0 = 1) (i j : Fin k) {t : ℝ} (ht : 0 < t)
    (hs : energy a ^ (k-1) - 1 ≤ t^2) (hb : energy a ^ (k-1) ≤ 2) :
    (∑ z ∈ univ.erase 0, mixTerm a w i j z) ≤ 3*t*(energy (w i) + energy (w j)) := by
  let f (i) := arm a w i
  let R (i) := f i - line w i
  have aux (z) :
      t * mixTerm a w i j z ≤ R i z ^ 2 + R j z ^ 2 + t^2 * (f i z ^ 2 + f j z ^ 2) := by
    change t * (if i = j then 0 else |f i z| * |f j z|) ≤ _
    by_cases h : i = j
    · rw [ite_eq_left h,mul_zero]
      positivity
    rw [ite_eq_right h]
    by_cases hi : line w i z = 0
    · have he : R i z = f i z := by simp [R,hi]
      rw [he]
      nlinarith [sq_nonneg (|f i z| - t * |f j z|),sq_abs (f i z),sq_abs (f j z),
        sq_nonneg (R j z),sq_nonneg (t*f i z)]
    · have hj : line w j z = 0 := by
        unfold line at *
        split at hi
        · next h' =>
            rw [ite_eq_right]
            exact fun hn => h'.2 (hn.1 i h)
        · exact (hi rfl).elim
      have he : R j z = f j z := by simp [R,hj]
      rw [he]
      nlinarith [sq_nonneg (t * |f i z| - |f j z|),sq_abs (f i z),sq_abs (f j z),
        sq_nonneg (R i z),sq_nonneg (t*f j z)]

  have hx (i) : tail (R i) ≤ t^2 * energy (w i) := by
    unfold R f
    rw [diff_tail w ha]
    exact mul_le_mul_of_nonneg_right hs (energy_pos _)
  have hy (i) : tail (f i) ≤ energy (w i) * 2 :=
    (punctured w ha i).trans (mul_le_mul_of_nonneg_left hb (energy_pos _))
  apply le_of_mul_le_mul_left _ ht
  have hu := sum_le_sum (s := univ.erase 0) fun z _ => aux z
  simp only [sum_add_distrib,← mul_sum] at hu
  refine hu.trans ?_
  exact (add_le_add (add_le_add (hx i) (hx j)) (mul_le_mul_of_nonneg_left
    (add_le_add (hy i) (hy j)) (sq_nonneg t))).trans_eq (by ring)

lemma mixed (ha : a 0 = 1) {t : ℝ} (ht : 0 < t)
    (hs : energy a ^ (k-1) - 1 ≤ t^2) (hb : energy a ^ (k-1) ≤ 2) :
    (∑ z ∈ univ.erase 0, ∑ i, ∑ j, mixTerm a w i j z) ≤ 6*k*t*total w := by
  rw [sum_comm]
  calc
    _ ≤ ∑ i, ∑ j, 3*t*(energy (w i) + energy (w j)) := by
      refine sum_le_sum fun i _ => ?_
      rw [sum_comm]
      exact sum_le_sum fun j _ => pair_bound w ha i j ht hs hb
    _ = _ := by
      simp only [← mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin,total]
      ring

end SCSUpdate.SharpModel.Axis
