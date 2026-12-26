module

public import Lean_Code.Update.SharpAxisDefs

@[expose] public section

/-! Exact diagonal energy and cross terms of tensor rows. The auxiliary
function on the axes includes no contribution at the origin. -/
noncomputable section
open Finset
namespace SCSUpdate.SharpModel.Axis

variable {G : Type} [Fintype G] [DecidableEq G] [Zero G] {k : ℕ}
  {a : G → ℝ} (w : Fin k → G → ℝ) (i j : Fin k)

lemma split (a : G → ℝ) : energy a = tail a + a 0 ^ 2 :=
  (sum_erase_add _ _ (mem_univ _)).symm

lemma energy_ge (ha : a 0 = 1) : 1 ≤ energy a := by
  rw [split,ha,one_pow]
  exact le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _)

omit [DecidableEq G] [Zero G] in
lemma energy_pos (a : G → ℝ) : 0 ≤ energy a := sum_nonneg fun _ _ => sq_nonneg _
lemma tail_pos (a : G → ℝ) : 0 ≤ tail a := sum_nonneg fun _ _ => sq_nonneg _
omit [DecidableEq G] [Zero G] in
lemma total_pos : 0 ≤ total w := sum_nonneg fun _ _ => energy_pos _

omit [DecidableEq G] [Zero G] in
lemma tensor_energy (a : G → ℝ) : energy (tensor (k := k) a) = energy a ^ k := by
  have he := Fintype.prod_sum (fun (_ : Fin k) (t : G) => a t ^ 2)
  simpa only [energy,tensor, prod_const,card_univ, Fintype.card_fin, prod_pow] using he.symm

lemma tensor_tail (ha : a 0 = 1) : tail (tensor (k := k) a) = energy a ^ k - 1 := by
  rw [← tensor_energy,split]
  simp [tensor,ha]

def row (a : G → ℝ) (i j : Fin k) (t : G) := if j = i then w i t else a t

omit [Fintype G] [DecidableEq G] [Zero G] in
lemma arm_prod (a : G → ℝ) (z : Fin k → G) :
    arm a w i z = ∏ j, row w a i j (z j) := by
  rw [← mul_prod_erase _ _ (mem_univ i),arm]
  simp only [row, ite_true]
  congr 1
  exact prod_congr rfl fun j hj => by rw [ite_eq_right (ne_of_mem_erase hj)]

omit [DecidableEq G] [Zero G] in
lemma arm_energy (a : G → ℝ) : energy (arm a w i) = energy (w i) * energy a ^ (k-1) := by
  have he := Fintype.prod_sum (fun (j : Fin k) (t : G) => row w a i j t ^ 2)
  unfold energy
  simp_rw [arm_prod, ← prod_pow]
  rw [← he, ← mul_prod_erase _ _ (mem_univ i)]
  simp only [row, ite_true]
  congr 1
  conv_rhs => rw [← Fintype.card_fin k, ← card_univ, ← card_erase_of_mem (mem_univ i), ← prod_const]
  exact prod_congr rfl fun j hj => by simp [ne_of_mem_erase hj]

omit [Fintype G] [DecidableEq G] in
lemma arm_zero (ha : a 0 = 1) : arm a w i 0 = w i 0 := by simp [arm, ha]

omit [Fintype G] in
lemma line_single (t : G) (ht : t ≠ 0) : line w i (Pi.single i t) = w i t := by
  have h (j : Fin k) (hj : j ≠ i) : (Pi.single i t : Fin k → G) j = 0 := Pi.single_eq_of_ne hj _
  rw [line,ite_eq_left ⟨h,by simpa using ht⟩,Pi.single_eq_same]

lemma line_energy : energy (line w i) = tail (w i) := by
  let f (t : G) : Fin k → G := Pi.single i t
  have hi : Function.Injective f := by
    intro x y he
    simpa [f] using congrFun he i
  have h (z : Fin k → G) (_ : z ∈ univ) (hz : z ∉ (univ.erase 0).image f) :
      line w i z ^ 2 = 0 := by
    rw [line,ite_eq_right]
    · simp
    · intro he
      apply hz
      refine mem_image.mpr ⟨z i, mem_erase.mpr ⟨he.2,mem_univ _⟩,?_⟩
      funext j
      by_cases hj : j = i
      · simp [f,hj]
      · simp [f,Pi.single_eq_of_ne hj,he.1 j hj]
  rw [energy, ← sum_subset (subset_univ _) h, sum_image hi.injOn]
  exact sum_congr rfl fun t ht => by rw [show f t = Pi.single i t from rfl, line_single w i t (ne_of_mem_erase ht)]

omit [Fintype G] [DecidableEq G] in
lemma on_line (ha : a 0 = 1) (z : Fin k → G) (hz : ∀ j, j ≠ i → z j = 0) :
    arm a w i z = w i (z i) := by
  rw [arm,prod_eq_one,mul_one]
  exact fun j hj => by rw [hz j (ne_of_mem_erase hj),ha]

omit [Fintype G] in
lemma off_ite (ha : a 0 = 1) (z : Fin k → G) :
    line w i z = 0 ∨ line w i z = arm a w i z := by
  unfold line
  split
  · next h => exact Or.inr (on_line w i ha z h.1).symm
  · exact Or.inl rfl

lemma diagonal (ha : a 0 = 1) :
    energy (arm a w i - line w i) =
      (energy a ^ (k-1) - 1) * energy (w i) + w i 0 ^ 2 := by
  have h : energy (arm a w i - line w i) = energy (arm a w i) - energy (line w i) := by
    rw [energy,energy,energy,← sum_sub_distrib]
    refine sum_congr rfl fun z _ => ?_
    rw [Pi.sub_apply]
    rcases off_ite w i ha z with he|he <;> simp [he]
  rw [h,arm_energy,line_energy]
  linarith [split (w i)]


def pairing (a b : G → ℝ) := ∑ t, |a t| * |b t|

omit [DecidableEq G] [Zero G] in
lemma cross (a : G → ℝ) (hij : i ≠ j) :
    pairing (arm a w i) (arm a w j) =
    pairing (w i) a * (pairing (w j) a * energy a ^ (k-2)) := by
  let f (l : Fin k) (t : G) := |row w a i l t| * |row w a j l t|
  have h : pairing (arm a w i) (arm a w j) = ∏ l, ∑ t, f l t := by
    rw [Fintype.prod_sum, pairing]
    simp only [arm_prod, abs_prod, ← prod_mul_distrib, f]
  have hj : j ∈ univ.erase i := mem_erase.mpr ⟨hij.symm,mem_univ _⟩
  rw [h, ← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ _ hj]
  congr 1
  · simp [pairing,f,row,hij]
  congr 1
  · exact sum_congr rfl fun t _ => by simp [f,row,hij.symm,mul_comm]
  have hc : ((univ.erase i).erase j).card = k-2 := by
    rw [card_erase_of_mem hj,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]; omega
  rw [← hc, ← prod_const]
  refine prod_congr rfl fun l hl => sum_congr rfl fun t _ => ?_
  simp only [f,row,ite_eq_right (ne_of_mem_erase hl), ite_eq_right (ne_of_mem_erase (mem_of_mem_erase hl)),
    ← sq,sq_abs]

lemma pairing_sq (b : G → ℝ) (ha : a 0 = 1) :
    pairing b a ^ 2 ≤ 2 * (b 0 ^ 2 + tail a * energy b) := by
  let c := ∑ t ∈ univ.erase 0, |b t| * |a t|
  have hc : c^2 ≤ tail a * energy b := by
    have hh := sum_mul_sq_le_sq_mul_sq (univ.erase 0) (fun t => |b t|) (fun t => |a t|)
    simp only [sq_abs] at hh
    refine hh.trans ?_
    change tail b * tail a ≤ _
    rw [mul_comm,split b]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (tail_pos _)
  have he : pairing b a = c + |b 0| := by
    rw [pairing,← sum_erase_add _ _ (mem_univ 0),ha,abs_one,mul_one]
  rw [he]
  nlinarith [sq_abs (b 0), sq_nonneg (c - |b 0|)]

end SCSUpdate.SharpModel.Axis
