module

public import Lean_Code.Update.LatticeReadingProduct
public import Lean_Code.Update.SharpDiscrete

@[expose] public section

/-! Quadratic forms for complex readings and positive envelopes. -/
noncomputable section
open Finset
open scoped ComplexConjugate
namespace SCSUpdate.SharpModel.Read
open SCSUpdate.Lattice Channels
variable {I J : Type} (R : Readings I)

def A (i j : I) := ∑ z : R.Out, (R.coeff 2 i z * conj (R.coeff 2 j z)).re
def E (i j : I) := ∑ z : R.Out, R.envelope (fun _ => 1) 2 i z * R.envelope (fun _ => 1) 2 j z

def form [Fintype I] (F : I → I → ℝ) (x : I → ℝ) := ∑ i, ∑ j, x i * x j * F i j

lemma E_diag (i : I) : E R i i = R.cost 2 ^ 2 := by
  have he := R.cost_rpow (by norm_num : (0:ℝ) < 2)
  simp only [Real.rpow_two] at he
  rw [E,he,Fintype.sum_sigma]
  refine sum_congr rfl fun k _ => ?_
  have h (g : (R.ch k).G) : R.envelope (fun _ => 1) 2 i ⟨k,g⟩ *
      R.envelope (fun _ => 1) 2 i ⟨k,g⟩ = (R.ch k).mass * (R.ch k).env (g - (R.ch k).a i)^2 := by
    rw [← sq,Readings.envelope,one_mul,mul_pow,← Real.rpow_two,Real.rpow_inv_rpow (R.ch k).pos.le
      (by norm_num)]
  simp_rw [h]
  rw [← mul_sum]
  exact congrArg (_ * ·) (Equiv.sum_comp (Equiv.subRight ((R.ch k).a i)) (fun g => (R.ch k).env g ^ 2))

lemma A_diag (i : I) (h : ∀ k g, ‖(R.ch k).f g‖ = (R.ch k).env g) :
    A R i i = R.cost 2 ^ 2 := by
  rw [← E_diag R i,A,E]
  refine sum_congr rfl fun z _ => ?_
  rw [Complex.mul_conj,Complex.ofReal_re,← Complex.sq_norm,Readings.coeff,norm_smul,norm_mul]
  simp only [Readings.envelope,(R.ch _).unit,one_mul,h,Real.norm_of_nonneg
    (Real.rpow_nonneg (R.ch _).pos.le _),sq]

variable [Fintype I]

lemma form_swap (x : I → ℝ) {O : Type} [Fintype O] (f : I → I → O → ℝ) :
    form (fun i j => ∑ z, f i j z) x = ∑ z, ∑ i, ∑ j, x i * x j * f i j z := by
  simp only [form,mul_sum]
  rw [sum_comm (f := fun z i => ∑ j, x i * x j * f i j z)]
  exact sum_congr rfl fun _ _ => sum_comm

lemma form_A (x : I → ℝ) :
    form (A R) x = ∑ z, ‖R.read 2 (fun i => (x i:ℂ)) z‖ ^ 2 := by
  unfold A
  rw [form_swap]
  refine sum_congr rfl fun z _ => ?_
  have h (v : ℂ) : ‖v‖^2 = (v * conj v).re := by simp [Complex.sq_norm,Complex.normSq_apply]
  rw [h]
  simp only [Readings.read,LinearMap.coe_mk,AddHom.coe_mk,map_sum,map_mul,
    Complex.conj_ofReal, sum_mul_sum,Complex.re_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    simp [Complex.mul_re,Complex.mul_im]; ring

lemma form_E (x : I → ℝ) :
    form (E R) x = ∑ z, ‖R.env (fun _ => 1) 2 x z‖ ^ 2 := by
  unfold E
  rw [form_swap]
  refine sum_congr rfl fun z _ => ?_
  rw [Real.norm_eq_abs,sq_abs]
  simp only [Readings.env,LinearMap.coe_mk,AddHom.coe_mk,sq,sum_mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring


lemma read_output (x : I → ℝ) (z : R.Out) :
    (output R.ch (fun _ => 1) 2 x z.1 z.2).1 = R.read 2 (fun i => (x i:ℂ)) z := by
  simp only [output,LinearMap.coe_mk,AddHom.coe_mk, Finset.sum_apply,Pi.smul_apply,
    Prod.fst_sum, Prod.smul_fst, column,Readings.read,Readings.coeff,Complex.real_smul]

lemma env_output (x : I → ℝ) (z : R.Out) :
    (output R.ch (fun _ => 1) 2 x z.1 z.2).2 = R.env (fun _ => 1) 2 x z := by
  simp only [output,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply,Pi.smul_apply,
    Prod.snd_sum, Prod.smul_snd, column,Readings.env,Readings.envelope,smul_eq_mul]

lemma channel_energy {n : ℕ} (T : Readings (Fin n)) (x : Coeff n) :
    channelEnergy T.ch x = form (A T) x / 2 + form (E T) x := by
  rw [form_A,form_E,sum_div,← sum_add_distrib,Fintype.sum_sigma]
  exact sum_congr rfl fun k _ => sum_congr rfl fun g _ => by
    rw [← read_output,← env_output,Real.norm_eq_abs]

end SCSUpdate.SharpModel.Read
