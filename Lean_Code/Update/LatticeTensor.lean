module

public import Lean_Code.Update.LatticeCycle
public import Lean_Code.ShowcaseProofs.D.TupleCountingNorm

@[expose] public section

/-!
# Counted products of finite array operators
-/

noncomputable section
namespace SCSUpdate.Lattice
open Finset ShowcaseProofs.D
open scoped ENNReal

abbrev Op (I J : Type) := (I → ℝ) →ₗ[ℝ] (J → ℝ)

section Count
variable {I J K E : Type} [Fintype I] [Fintype J] [NormedAddCommGroup E] {p C : ℝ}

@[simp] lemma countNorm_zero (hp : 0 < p) : countNorm p (0 : I → E) = 0 := by
  simp [countNorm, Real.zero_rpow hp.ne', Real.zero_rpow (inv_pos.mpr hp).ne']

lemma countNorm_neg (p : ℝ) (x : I → E) : countNorm p (-x) = countNorm p x := by
  simp [countNorm]

lemma countNorm_sub_le (hp : 1 ≤ p) (x y : I → E) :
    countNorm p (x-y) ≤ countNorm p x + countNorm p y := by
  simpa only [sub_eq_add_neg, countNorm_neg] using countNorm_add_le hp x (-y)

lemma countNorm_sum_le (hp : 1 ≤ p) (s : Finset K) (f : K → I → E) :
    countNorm p (∑ k ∈ s, f k) ≤ ∑ k ∈ s, countNorm p (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [countNorm_zero (zero_lt_one.trans_le hp)]
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (countNorm_add_le hp _ _).trans (add_le_add_right ih _)

lemma countNorm_reindex (p : ℝ) (e : I ≃ J) (x : J → E) :
    countNorm p (fun i => x (e i)) = countNorm p x := by
  unfold countNorm
  rw [e.sum_comp (fun j => ‖x j‖ ^ p)]

lemma countNorm_prod (hp : 0 < p) (x : I × J → E) :
    countNorm p x = countNorm p (fun i => countNorm p (fun j => x (i,j))) := by
  unfold countNorm
  rw [Fintype.sum_prod_type]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
    Real.rpow_inv_rpow (by positivity) hp.ne']

lemma countNorm_prod_right (hp : 0 < p) (x : I × J → E) :
    countNorm p x = countNorm p (fun j => countNorm p (fun i => x (i,j))) := by
  rw [← countNorm_reindex p (Equiv.prodComm J I) x, countNorm_prod hp]
  rfl

lemma countNorm_pure {R : Type} [NormedField R] (p : ℝ) (x : I → R) (y : J → R) :
    countNorm p (fun z : I × J => x z.1 * y z.2) = countNorm p x * countNorm p y := by
  unfold countNorm
  rw [Fintype.sum_prod_type, ← Real.mul_rpow (by positivity) (by positivity)]
  congr 1
  simp only [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _), sum_mul, mul_sum]
  rw [sum_comm]

lemma countNorm_fiber (hp : 0 < p) (x : I × J → E) (i : I) :
    countNorm p (fun j => x (i,j)) ≤ countNorm p x := by
  rw [countNorm_prod hp x]
  exact (le_abs_self _).trans
    (point_le_countNorm hp (fun i => countNorm p (fun j => x (i,j))) i)

lemma countNorm_prod_le (hp : 0 < p) (hC : 0 ≤ C) {I' : Type} [Fintype I']
    {x : I × J → E} {y : I' × J → E}
    (h : ∀ j, countNorm p (fun i => x (i,j)) ≤ C * countNorm p (fun i => y (i,j))) :
    countNorm p x ≤ C * countNorm p y := by
  rw [countNorm_prod_right hp x, countNorm_prod_right hp y, ← Real.norm_of_nonneg hC,
    ← countNorm_smul hp]
  apply countNorm_mono hp
  intro j
  rw [Pi.smul_apply, smul_eq_mul, Real.norm_of_nonneg (countNorm_nonneg _ _),
    Real.norm_of_nonneg (mul_nonneg hC (countNorm_nonneg _ _))]
  exact h j

end Count

section Tensor
variable {ι : Type} [Fintype ι] [DecidableEq ι] {I J H : ι → Type}
  [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]

def tensor (A : ∀ i, Op (I i) (J i)) : Op ((i : ι) → I i) ((i : ι) → J i) :=
  Matrix.toLin' (tupleFactorMatrix (fun i => LinearMap.toMatrix' (A i)))

lemma tensor_apply (A : ∀ i, Op (I i) (J i)) (x : ((i : ι) → I i) → ℝ)
    (j : (i : ι) → J i) :
    tensor A x j = ∑ t, (∏ i, A i (Pi.single (t i) 1) (j i)) * x t := by
  simp only [tensor, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, tupleFactorMatrix,
    Matrix.of_apply, LinearMap.toMatrix'_apply]

lemma tensor_single (A : ∀ i, Op (I i) (J i)) (t : (i : ι) → I i) (j : (i : ι) → J i) :
    tensor A (Pi.single t 1) j = ∏ i, A i (Pi.single (t i) 1) (j i) := by
  simp [tensor_apply, Pi.single_apply, mul_ite]

lemma tensor_comp [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] (A : ∀ i, Op (J i) (H i)) (B : ∀ i, Op (I i) (J i)) :
    (tensor A).comp (tensor B) = tensor (fun i => (A i).comp (B i)) := by
  simp only [tensor, LinearMap.toMatrix'_comp, tupleFactorMatrix_mul, Matrix.toLin'_mul]

lemma tensor_id :
    tensor (fun i => (LinearMap.id : Op (I i) (I i))) = LinearMap.id := by
  simp only [tensor, LinearMap.toMatrix'_id, tupleFactorMatrix_one, Matrix.toLin'_one]

lemma tensor_pure (A : ∀ i, Op (I i) (J i)) (v : ∀ i, I i → ℝ) (j : (i : ι) → J i) :
    tensor A (fun x => ∏ i, v i (x i)) j = ∏ i, A i (v i) (j i) := by
  simp only [tensor, Matrix.toLin'_apply, tupleFactorMatrix_mulVec_pure,
    ← Matrix.toLin'_apply (LinearMap.toMatrix' _), Matrix.toLin'_toMatrix']

lemma tensor_add (A B : ∀ i, Op (I i) (J i)) :
    tensor (fun i => A i + B i) =
      ∑ S : Finset ι, tensor (fun i => if i ∈ S then A i else B i) := by
  apply LinearMap.toMatrix'.injective
  ext j t
  rw [map_sum, Matrix.sum_apply]
  simp only [LinearMap.toMatrix'_apply, tensor_single, LinearMap.add_apply, Pi.add_apply]
  rw [Fintype.prod_add]
  refine sum_congr rfl fun S _ => ?_
  rw [← prod_mul_prod_compl S]
  congr 1
  · exact prod_congr rfl fun i hi => by rw [ite_eq_left hi]
  · exact prod_congr rfl fun i hi => by rw [ite_eq_right (mem_compl.mp hi)]

omit [∀ i, DecidableEq (I i)] in
lemma countNorm_tensor (p : ℝ) (v : ∀ i, I i → ℝ) :
    countNorm p (fun x : (i : ι) → I i => ∏ i, v i (x i)) = ∏ i, countNorm p (v i) := by
  unfold countNorm
  rw [Real.finsetProd_rpow _ _ (fun _ _ => by positivity), Fintype.prod_sum]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [Real.finsetProd_rpow _ _ (fun _ _ => norm_nonneg _), norm_prod]

end Tensor

section Estimate
variable {d : ℕ} {I J H : Fin d → Type}
  [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [∀ i, Fintype (J i)] [∀ i, Fintype (H i)]
  {p : ℝ}

lemma tensor_replace (hp : 0 < p) (A : ∀ i, Op (I i) (J i)) (B : ∀ i, Op (I i) (H i))
    (C : Fin d → ℝ) (hc : ∀ i, 0 ≤ C i)
    (h : ∀ i v, countNorm p (A i v) ≤ C i * countNorm p (B i v))
    (x : ((i : Fin d) → I i) → ℝ) :
    countNorm p (tensor A x) ≤ (∏ i, C i) * countNorm p (tensor B x) := by
  rw [countNorm_le_iff hp (prod_nonneg fun i _ => hc i),
    ← Real.finsetProd_rpow _ _ (fun i _ => hc i)]
  simp only [tensor, Matrix.toLin'_apply, Real.norm_eq_abs]
  apply tupleFactor_power_replace _ _ _ _ _ (fun i => Real.rpow_nonneg (hc i) _)
  intro i v
  have he := (countNorm_le_iff hp (hc i) _ _).mp (h i v)
  simpa only [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix', Real.norm_eq_abs] using he

lemma tensor_bound (hp : 0 < p) (A : ∀ i, Op (I i) (J i))
    (C : Fin d → ℝ) (hc : ∀ i, 0 ≤ C i)
    (h : ∀ i v, countNorm p (A i v) ≤ C i * countNorm p v)
    (x : ((i : Fin d) → I i) → ℝ) :
    countNorm p (tensor A x) ≤ (∏ i, C i) * countNorm p x := by
  simpa only [tensor_id, LinearMap.id_apply] using
    tensor_replace hp A (fun i => (LinearMap.id : Op (I i) (I i))) C hc h x

end Estimate

section Pair
variable {I I' J J' H H' : Type} {p C : ℝ}

def left (A : Op I J) (H : Type) : Op (I × H) (J × H) where
  toFun x j := A (fun i => x (i,j.2)) j.1
  map_add' x y := by
    funext j
    exact congrFun (A.map_add (fun i => x (i,j.2)) (fun i => y (i,j.2))) j.1
  map_smul' t x := by
    funext j
    exact congrFun (A.map_smul t (fun i => x (i,j.2))) j.1

def right (I : Type) (A : Op J H) : Op (I × J) (I × H) where
  toFun x j := A (fun i => x (j.1,i)) j.2
  map_add' x y := by
    funext j
    exact congrFun (A.map_add (fun i => x (j.1,i)) (fun i => y (j.1,i))) j.2
  map_smul' t x := by
    funext j
    exact congrFun (A.map_smul t (fun i => x (j.1,i))) j.2

def pair (A : Op I J) (B : Op I' J') : Op (I × I') (J × J') :=
  (left A J').comp (right I B)

lemma left_apply (A : Op I J) (x : I × H → ℝ) (j : J × H) :
    left A H x j = A (fun i => x (i,j.2)) j.1 := rfl
lemma right_apply (A : Op J H) (x : I × J → ℝ) (j : I × H) :
    right I A x j = A (fun i => x (j.1,i)) j.2 := rfl

lemma pure_pair (A : Op I J) (B : Op I' J') (x : I → ℝ) (y : I' → ℝ) (j : J × J') :
    pair A B (fun i => x i.1 * y i.2) j = A x j.1 * B y j.2 := by
  have he (i : I) : B (fun i' => x i * y i') j.2 = x i * B y j.2 :=
    congrFun (B.map_smul (x i) y) _
  simp only [pair, LinearMap.comp_apply, left_apply, right_apply, he]
  simp_rw [mul_comm _ (B y j.2)]
  exact congrFun (A.map_smul (B y j.2) x) _

lemma op_ext [Fintype I] [DecidableEq I] {A B : Op I J}
    (h : ∀ i, A (Pi.single i 1) = B (Pi.single i 1)) : A = B := by
  apply LinearMap.toMatrix'.injective
  ext j i
  rw [LinearMap.toMatrix'_apply, LinearMap.toMatrix'_apply, h]

lemma pair_single [DecidableEq I] [DecidableEq I'] (A : Op I J) (B : Op I' J')
    (i : I × I') (j : J × J') :
    pair A B (Pi.single i 1) j =
      A (Pi.single i.1 1) j.1 * B (Pi.single i.2 1) j.2 := by
  have he : (Pi.single i (1 : ℝ)) = fun x =>
      (Pi.single i.1 1 : I → ℝ) x.1 * (Pi.single i.2 1 : I' → ℝ) x.2 := by
    funext x
    by_cases h : x.1 = i.1 <;> simp [Pi.single_apply, Prod.ext_iff, h]
  rw [he, pure_pair]

lemma pair_comp [Fintype I] [Fintype I'] (A : Op J H) (B : Op J' H')
    (A' : Op I J) (B' : Op I' J') :
    (pair A B).comp (pair A' B') = pair (A.comp A') (B.comp B') := by
  classical
  apply op_ext
  intro i
  funext j
  rw [LinearMap.comp_apply, show pair A' B' (Pi.single i 1) = _ from funext (pair_single A' B' i),
    pure_pair, pair_single]
  rfl

lemma pair_id : pair (LinearMap.id : Op I I) (LinearMap.id : Op J J) = LinearMap.id := rfl

variable [Fintype I] [Fintype J] [Fintype H]

omit [Fintype I] in
lemma left_replace (hp : 0 < p) (hC : 0 ≤ C) (A : Op I J) (B : Op I J') [Fintype J']
    (h : ∀ x, countNorm p (A x) ≤ C * countNorm p (B x)) (x : I × H → ℝ) :
    countNorm p (left A H x) ≤ C * countNorm p (left B H x) :=
  countNorm_prod_le hp hC fun j => h (fun i => x (i,j))

lemma left_bound (hp : 0 < p) (hC : 0 ≤ C) (A : Op I J)
    (h : ∀ x, countNorm p (A x) ≤ C * countNorm p x) (x : I × H → ℝ) :
    countNorm p (left A H x) ≤ C * countNorm p x :=
  countNorm_prod_le hp hC fun j => h (fun i => x (i,j))

lemma right_bound (hp : 0 < p) (hC : 0 ≤ C) (A : Op J H)
    (h : ∀ x, countNorm p (A x) ≤ C * countNorm p x) (x : I × J → ℝ) :
    countNorm p (right I A x) ≤ C * countNorm p x := by
  rw [← countNorm_reindex p (Equiv.prodComm H I), ← countNorm_reindex p (Equiv.prodComm J I) x]
  exact countNorm_prod_le hp hC fun i => h (fun j => x (i,j))

lemma pair_bound [Fintype I'] {D : ℝ} (hp : 0 < p) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (A : Op I J) (B : Op I' H)
    (ha : ∀ x, countNorm p (A x) ≤ C * countNorm p x)
    (hb : ∀ x, countNorm p (B x) ≤ D * countNorm p x) (x : I × I' → ℝ) :
    countNorm p (pair A B x) ≤ C * D * countNorm p x := by
  rw [pair, LinearMap.comp_apply, mul_assoc]
  exact (left_bound hp hC _ ha _).trans
    (mul_le_mul_of_nonneg_left (right_bound hp hD _ hb x) hC)

end Pair

end SCSUpdate.Lattice
