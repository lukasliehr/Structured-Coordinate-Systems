module

public import Lean_Code.Update.SharpMask

@[expose] public section

/-! Transport estimates through signed enumeration. The real envelope loses
the phase, which accounts for the second multiplication by the mask. -/
noncomputable section
namespace SCSUpdate.SharpModel.Wrap
open SCSUpdate.Lattice Finset Read
variable {k n r Q : ℕ} {S : ℝ}

def signed (Q : ℕ) (S : ℝ) :
    Coeff (size k n r) →ₗ[ℝ] (Col k n r → ℝ) where
  toFun x i := S * maskPair Q i * x (enum.symm i)
  map_add' x y := by funext i; change _ * (x _ + y _) = _; simp [mul_add]
  map_smul' t x := by funext i; change _ * (t * x _) = _; simp [mul_left_comm]

lemma signed_apply (Q : ℕ) (S : ℝ) (x : Coeff (size k n r)) (i : Col k n r) :
    signed Q S x i = S * maskPair Q i * x (enum.symm i) := rfl

lemma masked (Q : ℕ) (S : ℝ) (x : Coeff (size k n r)) (i : Col k n r) :
    maskPair Q i * signed Q S x i = S * x (enum.symm i) := by
  rw [signed_apply,mul_left_comm,mul_comm (maskPair Q i),mul_assoc]
  have h : maskPair Q i * maskPair Q i = 1 := by rw [← sq,← sq_abs,mask_unit,one_pow]
  linarith [congrArg (fun t => S*x (enum.symm i)*t) h]

lemma signed_onto (Q : ℕ) (hS : 0 < S) :
    Function.Surjective (signed (k := k) (n := n) (r := r) Q S) := by
  intro x
  refine ⟨fun i => x (enum i) / (S * maskPair Q (enum i)),?_⟩
  funext i
  have hh : maskPair Q i ≠ 0 := abs_pos.mp (by rw [mask_unit]; norm_num)
  rw [signed_apply,Equiv.apply_symm_apply,mul_div_cancel₀ _ (mul_ne_zero hS.ne' hh)]

lemma signed_take (Q : ℕ) (S : ℝ) (x : Coeff (size k n r)) (t : ℕ) :
    signed Q S (Block.trunc t x) = take t (signed Q S x) := by
  funext i
  simp only [signed_apply,Block.trunc,take,mul_ite,mul_zero]

lemma signed_sum (Q : ℕ) (hS : 0 < S) (x : Coeff (size k n r)) :
    ∑ i, |signed (k := k) (n := n) (r := r) Q S x i| = S * ∑ i, |x i| := by
  simp only [signed_apply,abs_mul,abs_of_pos hS,mask_unit,mul_one,← mul_sum]
  exact congrArg (S * ·) (enum.symm.sum_comp (fun i => |x i|))

variable (R : Readings (Col k n r))

def transfer (Q : ℕ) (hS : 0 < S) : Readings (Fin (size k n r)) :=
  scale (pull R enum (maskPair Q ∘ enum) (fun _ => mask_unit _ _)) hS.le

lemma transfer_A (Q : ℕ) (hS : 0 < S) (x : Coeff (size k n r)) :
    form (A (transfer R Q hS)) x = form (A R) (signed Q S x) := by
  unfold form
  refine Fintype.sum_equiv enum _ _ fun i => Fintype.sum_equiv enum _ _ fun j => ?_
  simp only [transfer,A_scale,A_pull,Function.comp_apply,signed_apply,Equiv.symm_apply_apply]
  ring

lemma transfer_E (Q : ℕ) (hS : 0 < S) (x : Coeff (size k n r)) :
    form (E (transfer R Q hS)) x = form (E R) (maskPair Q * signed Q S x) := by
  unfold form
  refine Fintype.sum_equiv enum _ _ fun i => Fintype.sum_equiv enum _ _ fun j => ?_
  simp only [transfer,E_scale,E_pull,Pi.mul_apply,masked,Equiv.symm_apply_apply]
  ring


lemma transfer_cost [Nonempty (Col k n r)] (Q : ℕ) (hS : 0 < S) :
    (transfer R Q hS).cost 2 = S * R.cost 2 := by
  let i := enum.symm (Classical.arbitrary (Col k n r))
  apply (sq_eq_sq₀ (Readings.cost_nonneg _ _) (mul_nonneg hS.le (R.cost_nonneg 2))).mp
  rw [← E_diag _ i,transfer,E_scale,E_pull,E_diag,mul_pow]

lemma realize [Nonempty (Col k n r)] (Q : ℕ) (hS : 0 < S) {η : ℝ} (hη : 0 < η)
    (hc : R.cost 2 ^ 2 < (η / (2*S))^2) :
    ∃ T : Readings (Fin (size k n r)), T.peak (η/4) ∧ 2 * T.cost 2 < η ∧
      ∀ x, channelEnergy T.ch x = form (A R) (signed Q S x) / 2 +
        form (E R) (maskPair Q * signed Q S x) := by
  let : Nonempty (Fin (size k n r)) :=
    ⟨enum.symm (Classical.arbitrary (Col k n r))⟩
  obtain ⟨T,ha,he,hc',hpk⟩ := lower_peak (transfer R Q hS) (by positivity : 0 < η/4)
  refine ⟨T,hpk,?_,fun x => ?_⟩
  · have hh := (sq_lt_sq₀ (R.cost_nonneg 2) (by positivity : 0 ≤ η/(2*S))).mp hc
    rw [hc',transfer_cost,← mul_assoc,mul_comm]
    exact (lt_div_iff₀ (by positivity)).mp hh
  · rw [channel_energy,ha,he,transfer_A,transfer_E]

variable [NeZero Q]

lemma output_eq (hQ : Even Q) (b : Scalar.Arr Q) (S : ℝ) (x : Coeff (size k n r))
    (l : Fin r) (z : PairGrid k Q) :
    S * (∑ i, if (enum (k := k) (n := n) (r := r) i).2 = l then
      x i * positiveKernel b (z - locations Q (enum i)) else 0) =
      parity z * obs Q b (signed Q S x) l z := by
  rw [← Equiv.sum_comp (enum (k := k) (n := n) (r := r)).symm]
  simp only [Equiv.apply_symm_apply,Fintype.sum_prod_type, sum_ite_eq',mem_univ,ite_true,
    obs, mul_sum,signed_apply,shifted hQ]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by
    simp only [factor,locations,Prod.fst_sub,Prod.snd_sub]
    ring

end SCSUpdate.SharpModel.Wrap
