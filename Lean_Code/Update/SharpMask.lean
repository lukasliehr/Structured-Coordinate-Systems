module

public import Lean_Code.Update.SharpOrder
public import Lean_Code.Update.SharpAxes

@[expose] public section

/-! Removal of alternating signs from the kernel by simultaneous modulation
of the columns, followed by rescaling of the input coefficients. -/
noncomputable section
namespace SCSUpdate.SharpModel.Wrap
open SCSUpdate.Lattice Finset Scalar

variable {k n r Q m : ℕ}

def parity (z : PairGrid k Q) := Axis.tensor χ z.1 * Axis.tensor χ z.2
def factor (b : Arr Q) (z : PairGrid k Q) := Axis.tensor b z.1 * Axis.tensor b z.2
def positiveKernel (b : Arr Q) (z : PairGrid k Q) := parity z * factor b z
def locations (Q : ℕ) (u : Col k n r) := (point Q u.1.1, point Q u.1.2)

lemma parity_unit (z : PairGrid k Q) : |parity z| = 1 := by
  simp [parity,Axis.tensor,abs_mul,abs_prod,χ_abs]

lemma parity_zero : parity (0 : PairGrid k Q) = 1 := by simp [parity,Axis.tensor,χ_zero]

lemma parity_add (hQ : Even Q) (z w : PairGrid k Q) :
    parity (z+w) = parity z * parity w := by
  simp only [parity,Axis.tensor,Prod.fst_add,Prod.snd_add,Pi.add_apply,χ_add hQ,prod_mul_distrib]
  ring

lemma parity_neg (hQ : Even Q) (z : PairGrid k Q) : parity (-z) = parity z := by
  have he := parity_add hQ (-z) z
  rw [neg_add_cancel,parity_zero] at he
  have hu := parity_unit z
  apply mul_right_cancel₀ (abs_pos.mp (hu.symm ▸ zero_lt_one : 0 < |parity z|))
  rw [← he,← sq,← sq_abs,hu,one_pow]

lemma mask_unit (Q : ℕ) (i : Col k n r) : |maskPair Q i| = 1 := by
  simp [maskPair,abs_mul,Scalar.mask,χ_abs]

lemma point_parity (i : Pair k n) : Axis.tensor χ (point Q i) = mask Q n i.2 := by
  rw [Axis.tensor,← mul_prod_erase _ _ (mem_univ i.1),prod_eq_one,mul_one]
  · rw [point,Pi.single_eq_same]; rfl
  · intro j hj
    rw [point,Pi.single_eq_of_ne (ne_of_mem_erase hj),χ_zero]

lemma parity_location (i : Col k n r) : parity (locations Q i) = maskPair Q i := by
  simp [parity,locations,point_parity,maskPair]

lemma shifted (hQ : Even Q) (b : Arr Q) (i : Col k n r) (z : PairGrid k Q) :
    positiveKernel b (z - locations Q i) =
      parity z * maskPair Q i * factor b (z - locations Q i) := by
  rw [positiveKernel,sub_eq_add_neg,parity_add hQ,parity_neg hQ,parity_location]


lemma point_ne (hQ : 2*n < Q) (i : Pair k n) : point Q i ≠ 0 := by
  intro hi
  apply Cycle.punctured_ne_zero hQ i.2
  simpa [point] using congrFun hi i.1

lemma point_inj (hQ : 2*n < Q) : Function.Injective (point (k := k) (n := n) Q) := by
  intro i j he
  have ht := congrFun he i.1
  rw [point,point,Pi.single_eq_same] at ht
  have hh : i.1 = j.1 := by
    by_contra hn
    rw [Pi.single_eq_of_ne hn] at ht
    exact Cycle.punctured_ne_zero hQ _ ht
  rw [hh,Pi.single_eq_same] at ht
  exact Prod.ext hh (Cycle.punctured_inj hQ ht)

variable [NeZero Q]

lemma location_fits (hn : 0 < n) (hQ : Q = 16*(2*n)) (i : Col k n r) : Fits (locations Q i) := by
  have h (u : Pair k n) (j : Fin k) : (point Q u j).valMinAbs.natAbs ≤ Q/8 := by
    by_cases hj : j = u.1
    · rw [point,hj,Pi.single_eq_same]
      exact (Cycle.punctured_radius (by omega : 2*n < Q) _).trans (by omega)
    simp [point,Pi.single_eq_of_ne hj]
  exact ⟨h _,h _⟩


lemma kernel_tail {b : Arr Q} (hb : b 0 = 1) :
    Axis.tail (positiveKernel (k := k) b) = (1 + Axis.tail (Axis.tensor (k := k) b))^2 - 1 := by
  let v := Axis.tensor (k := k) b
  have he : Axis.energy (positiveKernel (k := k) b) = Axis.energy v ^ 2 := by
    rw [Axis.energy,Fintype.sum_prod_type,Axis.energy,sq (∑ i, v i ^ 2),sum_mul]
    refine sum_congr rfl fun z _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [positiveKernel,mul_pow,← sq_abs (parity _),parity_unit,one_pow,one_mul,factor,mul_pow]
  rw [Axis.split,Axis.split v] at he
  have hu : v 0 = 1 := by simp [v,Axis.tensor,hb]
  have hk : positiveKernel (k := k) b 0 = 1 := by simp [positiveKernel,parity_zero,factor,Axis.tensor,hb]
  rw [hk,hu,one_pow] at he
  change _ = (1 + Axis.tail v)^2 - 1
  linarith

omit [NeZero Q] in
lemma kernel_pos {b : Arr Q} (hp : ∀ t, 0 ≤ χ t * b t) (z : PairGrid k Q) :
    0 ≤ positiveKernel b z := by
  have h (u : Fin k → ZMod Q) : 0 ≤ Axis.tensor χ u * Axis.tensor b u := by
    rw [Axis.tensor,Axis.tensor,← prod_mul_distrib]
    exact prod_nonneg fun _ _ => hp _
  unfold positiveKernel parity factor
  rw [mul_mul_mul_comm]
  exact mul_nonneg (h _) (h _)

lemma kernel_fits {b : Arr Q} (hp : ∀ t, b t ≠ 0 → t.valMinAbs.natAbs ≤ Q/8)
    (z : PairGrid k Q) (hz : positiveKernel b z ≠ 0) : Fits z := by
  have he : Axis.tensor b z.1 * Axis.tensor b z.2 ≠ 0 := right_ne_zero_of_mul hz
  constructor
  · intro j
    exact hp _ (fun h => left_ne_zero_of_mul he (prod_eq_zero (mem_univ j) h))
  · intro j
    exact hp _ (fun h => right_ne_zero_of_mul he (prod_eq_zero (mem_univ j) h))

end SCSUpdate.SharpModel.Wrap
