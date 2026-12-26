module

public import Lean_Code.Update.LatticeReadingBasic

@[expose] public section

/-! Complex analogues of the real finite tensor estimates in
`ShowcaseProofs.D.TupleFactorEstimate` and `LatticeTensor`.
The replacement argument compares operators with different output
dimensions one coordinate at a time. -/

noncomputable section
set_option autoImplicit false
open Finset Matrix ShowcaseProofs.D
namespace SCSUpdate.Lattice.Readings.ComplexOps

private theorem sum_cons_tuples {𝕜 : Type*} [AddCommMonoid 𝕜] {n : ℕ} {K : Fin (n+1) → Type*} [∀ i, Fintype (K i)]
    (F : (∀ i, K i) → 𝕜) :
    ∑ x, F x = ∑ h : K 0, ∑ t : ∀ j : Fin n, K j.succ, F (Fin.cons h t) := by
  rw [← (Fin.consEquiv K).sum_comp F, Fintype.sum_prod_type]
  rfl

private theorem tuple_mulVec_head {n : ℕ} {K J : Fin (n+1) → Type*} [∀ i, Fintype (K i)]
    (A : ∀ i, Matrix (J i) (K i) ℂ) (b : (∀ i,K i) → ℂ) (h : J 0) (t : ∀ j : Fin n, J j.succ) :
    (tupleFactorMatrix A).mulVec b (Fin.cons h t) =
      (A 0).mulVec (fun k => (tupleFactorMatrix fun j : Fin n => A j.succ).mulVec
        (fun v => b (Fin.cons k v)) t) h := by
  change (∑ x : ∀ i,K i, (∏ i, A i (Fin.cons h t i) (x i)) * b x) = _
  rw [sum_cons_tuples]
  change _ = ∑ k : K 0, A 0 h k * ∑ v : ∀ j : Fin n, K j.succ, (∏ j, A j.succ (t j) (v j)) * b (Fin.cons k v)
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_assoc, mul_sum]

private theorem tuple_mulVec_tail {n : ℕ} {K J : Fin (n+1) → Type*} [∀ i, Fintype (K i)]
    (A : ∀ i, Matrix (J i) (K i) ℂ) (b : (∀ i,K i) → ℂ) (h : J 0) (t : ∀ j : Fin n,J j.succ) :
    (tupleFactorMatrix A).mulVec b (Fin.cons h t) =
      (tupleFactorMatrix fun j : Fin n => A j.succ).mulVec
        (fun v => (A 0).mulVec (fun k => b (Fin.cons k v)) h) t := by
  rw [tuple_mulVec_head]
  change (∑ k : K 0, A 0 h k * ∑ v : ∀ j : Fin n,K j.succ, (∏ j, A j.succ (t j) (v j)) *
    b (Fin.cons k v)) = ∑ v, (∏ j, A j.succ (t j) (v j)) * ∑ k, A 0 h k * b (Fin.cons k v)
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro k _
  ring

theorem tupleFactor_power_replace (r : ℕ) {K J H : Fin r → Type*}
    [∀ i, Fintype (K i)] [∀ i, Fintype (J i)] [∀ i, Fintype (H i)]
    (e : ℝ) (A : ∀ i, Matrix (J i) (K i) ℂ) (B : ∀ i, Matrix (H i) (K i) ℂ)
    (C : Fin r → ℝ) (hC : ∀ i, 0 ≤ C i)
    (h : ∀ i (v : K i → ℂ), ∑ j, ‖(A i).mulVec v j‖ ^ e ≤ C i * ∑ j, ‖(B i).mulVec v j‖ ^ e)
    (b : (∀ i,K i) → ℂ) :
    ∑ x, ‖(tupleFactorMatrix A).mulVec b x‖ ^ e ≤ (∏ i, C i) * ∑ x, ‖(tupleFactorMatrix B).mulVec b x‖ ^ e := by
  induction r with
  | zero =>
    simp [Matrix.mulVec, dotProduct, tupleFactorMatrix]
  | succ r ih =>
    rw [sum_cons_tuples, sum_cons_tuples, sum_comm, Fin.prod_univ_succ]
    simp_rw [tuple_mulVec_head A]
    let T (t : ∀ j : Fin r, J j.succ) (k : K 0) :=
      (tupleFactorMatrix fun j : Fin r => A j.succ).mulVec (fun v => b (Fin.cons k v)) t
    have hhead := sum_le_sum (s := (univ : Finset (∀ j : Fin r,J j.succ))) (fun t _ => h 0 (T t))
    apply hhead.trans
    rw [← mul_sum, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (hC 0)
    rw [sum_comm, mul_sum]
    apply sum_le_sum
    intro h₀ _
    let f (v : ∀ j : Fin r,K j.succ) := (B 0).mulVec (fun k => b (Fin.cons k v)) h₀
    have hswap (t : ∀ j : Fin r, J j.succ) : (B 0).mulVec (T t) h₀ =
        (tupleFactorMatrix (fun j : Fin r => A j.succ)).mulVec f t := by
      change (∑ k : K 0, B 0 h₀ k * ∑ v : ∀ j : Fin r,K j.succ, (∏ j, A j.succ (t j) (v j)) *
        b (Fin.cons k v)) = ∑ v, (∏ j, A j.succ (t j) (v j)) * ∑ k, B 0 h₀ k * b (Fin.cons k v)
      simp_rw [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..
    simp only [hswap, tuple_mulVec_tail B]
    exact ih (fun j => A j.succ) (fun j => B j.succ) (fun j => C j.succ)
      (fun j => hC j.succ) (fun j => h j.succ) f

section Tensor
variable {ι : Type} [Fintype ι] [DecidableEq ι] {I J H : ι → Type}
  [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]

def tensor (A : ∀ i, COp (I i) (J i)) : COp ((i : ι) → I i) ((i : ι) → J i) :=
  Matrix.toLin' (tupleFactorMatrix (fun i => LinearMap.toMatrix' (A i)))

lemma tensor_apply (A : ∀ i, COp (I i) (J i)) (x : ((i : ι) → I i) → ℂ)
    (j : (i : ι) → J i) :
    tensor A x j = ∑ t, (∏ i, A i (Pi.single (t i) 1) (j i)) * x t := by
  simp only [tensor, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, tupleFactorMatrix,
    Matrix.of_apply, LinearMap.toMatrix'_apply]

lemma tensor_single (A : ∀ i, COp (I i) (J i)) (t : (i : ι) → I i) (j : (i : ι) → J i) :
    tensor A (Pi.single t 1) j = ∏ i, A i (Pi.single (t i) 1) (j i) := by
  simp [tensor_apply, Pi.single_apply, mul_ite]

lemma tensor_comp [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] (A : ∀ i, COp (J i) (H i)) (B : ∀ i, COp (I i) (J i)) :
    (tensor A).comp (tensor B) = tensor (fun i => (A i).comp (B i)) := by
  simp only [tensor, LinearMap.toMatrix'_comp, tupleFactorMatrix_mul, Matrix.toLin'_mul]

lemma tensor_id :
    tensor (fun i => (LinearMap.id : COp (I i) (I i))) = LinearMap.id := by
  simp only [tensor, LinearMap.toMatrix'_id, tupleFactorMatrix_one, Matrix.toLin'_one]

lemma tensor_pure (A : ∀ i, COp (I i) (J i)) (v : ∀ i, I i → ℂ) (j : (i : ι) → J i) :
    tensor A (fun x => ∏ i, v i (x i)) j = ∏ i, A i (v i) (j i) := by
  simp only [tensor, Matrix.toLin'_apply, tupleFactorMatrix_mulVec_pure,
    ← Matrix.toLin'_apply (LinearMap.toMatrix' _), Matrix.toLin'_toMatrix']

lemma tensor_add (A B : ∀ i, COp (I i) (J i)) :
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

end Tensor

section Estimate
variable {d : ℕ} {I J H : Fin d → Type}
  [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [∀ i, Fintype (J i)] [∀ i, Fintype (H i)]
  {p : ℝ}

lemma tensor_replace (hp : 0 < p) (A : ∀ i, COp (I i) (J i)) (B : ∀ i, COp (I i) (H i))
    (C : Fin d → ℝ) (hc : ∀ i, 0 ≤ C i)
    (h : ∀ i v, countNorm p (A i v) ≤ C i * countNorm p (B i v))
    (x : ((i : Fin d) → I i) → ℂ) :
    countNorm p (tensor A x) ≤ (∏ i, C i) * countNorm p (tensor B x) := by
  rw [countNorm_le_iff hp (prod_nonneg fun i _ => hc i),
    ← Real.finsetProd_rpow _ _ (fun i _ => hc i)]
  simp only [tensor, Matrix.toLin'_apply]
  apply tupleFactor_power_replace _ _ _ _ _ (fun i => Real.rpow_nonneg (hc i) _)
  intro i v
  have he := (countNorm_le_iff hp (hc i) _ _).mp (h i v)
  simpa only [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix'] using he

lemma tensor_bound (hp : 0 < p) (A : ∀ i, COp (I i) (J i))
    (C : Fin d → ℝ) (hc : ∀ i, 0 ≤ C i)
    (h : ∀ i v, countNorm p (A i v) ≤ C i * countNorm p v)
    (x : ((i : Fin d) → I i) → ℂ) :
    countNorm p (tensor A x) ≤ (∏ i, C i) * countNorm p x := by
  simpa only [tensor_id, LinearMap.id_apply] using
    tensor_replace hp A (fun i => (LinearMap.id : COp (I i) (I i))) C hc h x

end Estimate

section Pair
variable {I I' J J' H H' : Type} {p C : ℝ}

def left (A : COp I J) (H : Type) : COp (I × H) (J × H) where
  toFun x j := A (fun i => x (i,j.2)) j.1
  map_add' x y := by
    funext j
    exact congrFun (A.map_add (fun i => x (i,j.2)) (fun i => y (i,j.2))) j.1
  map_smul' t x := by
    funext j
    exact congrFun (A.map_smul t (fun i => x (i,j.2))) j.1

def right (I : Type) (A : COp J H) : COp (I × J) (I × H) where
  toFun x j := A (fun i => x (j.1,i)) j.2
  map_add' x y := by
    funext j
    exact congrFun (A.map_add (fun i => x (j.1,i)) (fun i => y (j.1,i))) j.2
  map_smul' t x := by
    funext j
    exact congrFun (A.map_smul t (fun i => x (j.1,i))) j.2

def pair (A : COp I J) (B : COp I' J') : COp (I × I') (J × J') :=
  (left A J').comp (right I B)

lemma left_apply (A : COp I J) (x : I × H → ℂ) (j : J × H) :
    left A H x j = A (fun i => x (i,j.2)) j.1 := rfl
lemma right_apply (A : COp J H) (x : I × J → ℂ) (j : I × H) :
    right I A x j = A (fun i => x (j.1,i)) j.2 := rfl

lemma pure_pair (A : COp I J) (B : COp I' J') (x : I → ℂ) (y : I' → ℂ) (j : J × J') :
    pair A B (fun i => x i.1 * y i.2) j = A x j.1 * B y j.2 := by
  have he (i : I) : B (fun i' => x i * y i') j.2 = x i * B y j.2 :=
    congrFun (B.map_smul (x i) y) _
  simp only [pair, LinearMap.comp_apply, left_apply, right_apply, he]
  simp_rw [mul_comm _ (B y j.2)]
  exact congrFun (A.map_smul (B y j.2) x) _

lemma op_ext [Fintype I] [DecidableEq I] {A B : COp I J}
    (h : ∀ i, A (Pi.single i 1) = B (Pi.single i 1)) : A = B := by
  apply LinearMap.toMatrix'.injective
  ext j i
  rw [LinearMap.toMatrix'_apply, LinearMap.toMatrix'_apply, h]

lemma pair_single [DecidableEq I] [DecidableEq I'] (A : COp I J) (B : COp I' J')
    (i : I × I') (j : J × J') :
    pair A B (Pi.single i 1) j =
      A (Pi.single i.1 1) j.1 * B (Pi.single i.2 1) j.2 := by
  have he : (Pi.single i (1 : ℂ)) = fun x =>
      (Pi.single i.1 1 : I → ℂ) x.1 * (Pi.single i.2 1 : I' → ℂ) x.2 := by
    funext x
    by_cases h : x.1 = i.1 <;> simp [Pi.single_apply, Prod.ext_iff, h]
  rw [he, pure_pair]

lemma pair_comp [Fintype I] [Fintype I'] (A : COp J H) (B : COp J' H')
    (A' : COp I J) (B' : COp I' J') :
    (pair A B).comp (pair A' B') = pair (A.comp A') (B.comp B') := by
  classical
  apply op_ext
  intro i
  funext j
  rw [LinearMap.comp_apply, show pair A' B' (Pi.single i 1) = _ from funext (pair_single A' B' i),
    pure_pair, pair_single]
  rfl

lemma pair_id : pair (LinearMap.id : COp I I) (LinearMap.id : COp J J) = LinearMap.id := rfl

variable [Fintype I] [Fintype J] [Fintype H]

omit [Fintype I] in
lemma left_replace (hp : 0 < p) (hC : 0 ≤ C) (A : COp I J) (B : COp I J') [Fintype J']
    (h : ∀ x, countNorm p (A x) ≤ C * countNorm p (B x)) (x : I × H → ℂ) :
    countNorm p (left A H x) ≤ C * countNorm p (left B H x) :=
  countNorm_prod_le hp hC fun j => h (fun i => x (i,j))

lemma left_bound (hp : 0 < p) (hC : 0 ≤ C) (A : COp I J)
    (h : ∀ x, countNorm p (A x) ≤ C * countNorm p x) (x : I × H → ℂ) :
    countNorm p (left A H x) ≤ C * countNorm p x :=
  countNorm_prod_le hp hC fun j => h (fun i => x (i,j))

lemma right_bound (hp : 0 < p) (hC : 0 ≤ C) (A : COp J H)
    (h : ∀ x, countNorm p (A x) ≤ C * countNorm p x) (x : I × J → ℂ) :
    countNorm p (right I A x) ≤ C * countNorm p x := by
  rw [← countNorm_reindex p (Equiv.prodComm H I), ← countNorm_reindex p (Equiv.prodComm J I) x]
  exact countNorm_prod_le hp hC fun i => h (fun j => x (i,j))

lemma pair_bound [Fintype I'] {D : ℝ} (hp : 0 < p) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (A : COp I J) (B : COp I' H)
    (ha : ∀ x, countNorm p (A x) ≤ C * countNorm p x)
    (hb : ∀ x, countNorm p (B x) ≤ D * countNorm p x) (x : I × I' → ℂ) :
    countNorm p (pair A B x) ≤ C * D * countNorm p x := by
  rw [pair, LinearMap.comp_apply, mul_assoc]
  exact (left_bound hp hC _ ha _).trans
    (mul_le_mul_of_nonneg_left (right_bound hp hD _ hb x) hC)

end Pair

end SCSUpdate.Lattice.Readings.ComplexOps
