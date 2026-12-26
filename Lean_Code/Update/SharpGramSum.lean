module

public import Lean_Code.Update.SharpGramMaps

@[expose] public section

/-! Sums and real tensor products of the two measurement forms. -/
noncomputable section
open Finset
open scoped ComplexConjugate
namespace SCSUpdate.SharpModel.Read
open SCSUpdate.Lattice Channels
variable {I J K : Type} [Fintype K] (T : K → Readings I) (R S : Readings I)

def stack : Readings I where
  K := Σ k, (T k).K
  ch z := (T z.1).ch z.2

@[simp] lemma A_stack (i j : I) : A (stack T) i j = ∑ k, A (T k) i j := by
  let e : (Σ k, (T k).Out) ≃ (stack T).Out :=
    ⟨fun z => ⟨⟨z.1,z.2.1⟩,z.2.2⟩,fun z => ⟨z.1.1,z.1.2,z.2⟩,fun _ => rfl,fun _ => rfl⟩
  rw [A,← Equiv.sum_comp e,Fintype.sum_sigma]
  rfl

@[simp] lemma E_stack (i j : I) : E (stack T) i j = ∑ k, E (T k) i j := by
  let e : (Σ k, (T k).Out) ≃ (stack T).Out :=
    ⟨fun z => ⟨⟨z.1,z.2.1⟩,z.2.2⟩,fun z => ⟨z.1.1,z.1.2,z.2⟩,fun _ => rfl,fun _ => rfl⟩
  rw [E,← Equiv.sum_comp e,Fintype.sum_sigma]
  rfl

def join : Readings I := stack fun b : Bool => if b then R else S

@[simp] lemma A_join (i j : I) : A (join R S) i j = A R i j + A S i j := by
  simp [join]
@[simp] lemma E_join (i j : I) : E (join R S) i j = E R i j + E S i j := by
  simp [join]

abbrev conjugate : Readings I where
  K := R.K
  ch k := {
    R.ch k with
    f g := conj ((R.ch k).f g)
    dom g := by simpa using (R.ch k).dom g
    phase i := conj ((R.ch k).phase i)
    unit i := by simp [(R.ch k).unit] }

lemma conjugate_coeff (i : I) (z : R.Out) :
    (conjugate R).coeff 2 i z = conj (R.coeff 2 i z) := by
  simp [Readings.coeff,conjugate,Complex.real_smul]

variable (U : Readings J)

def tensor : Readings (I × J) :=
  scale (join (R.pair U) (R.pair (conjugate U))) (Real.sqrt_nonneg (1/2))

lemma conj_identity (x x' y y' : ℂ) :
    ((x*y)*conj (x'*y')).re + ((x*conj y)*conj (x'*conj y')).re =
    2 * ((x*conj x').re * (y*conj y').re) := by
  simp only [Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  ring

lemma pair_A (i j : I × J) : A (R.pair U) i j = ∑ z : R.Out, ∑ u : U.Out,
    ((R.coeff 2 i.1 z * U.coeff 2 i.2 u) * conj (R.coeff 2 j.1 z * U.coeff 2 j.2 u)).re := by
  rw [A,← Equiv.sum_comp (R.pairEquiv U),Fintype.sum_prod_type]
  simp only [Readings.pair_coeff]

lemma pair_E (i j : I × J) : E (R.pair U) i j = E R i.1 j.1 * E U i.2 j.2 := by
  have he := R.pair_envelope U (fun _ => 1) (fun _ => 1) 2
  simp only [one_mul] at he
  rw [E,← Equiv.sum_comp (R.pairEquiv U),Fintype.sum_prod_type,E,E,sum_mul]
  simp only [he,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring


@[simp] lemma A_tensor (i j : I × J) :
    A (tensor R U) i j = A R i.1 j.1 * A U i.2 j.2 := by
  rw [tensor,A_scale,A_join, Real.sq_sqrt (by norm_num),pair_A,pair_A]
  simp only [conjugate_coeff,← sum_add_distrib,conj_identity,← mul_sum,← sum_mul]
  unfold A
  ring

@[simp] lemma E_tensor (i j : I × J) :
    E (tensor R U) i j = E R i.1 j.1 * E U i.2 j.2 := by
  rw [tensor,E_scale,E_join, Real.sq_sqrt (by norm_num),pair_E,pair_E]
  have h : E (conjugate U) = E U := rfl
  rw [h]
  ring

variable [Fintype I]

lemma form_add (x : I → ℝ) (F G : I → I → ℝ) :
    form (fun i j => F i j + G i j) x = form F x + form G x := by
  simp only [form,mul_add,sum_add_distrib]

lemma form_scale (x : I → ℝ) (c : ℝ) (F : I → I → ℝ) :
    form (fun i j => c * F i j) x = c * form F x := by
  simp only [form,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end SCSUpdate.SharpModel.Read
