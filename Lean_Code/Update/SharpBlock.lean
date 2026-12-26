module

public import Lean_Code.Update.SharpGramSum
public import Lean_Code.Update.LatticeMeasureChannel
public import Lean_Code.Update.SharpModelWeights

@[expose] public section

/-! Block averages, and the difference between adjacent levels, realized by
single channels. All signs are put into the complex phase. -/
noncomputable section
open Finset
open scoped InnerProductSpace ComplexConjugate
namespace SCSUpdate.SharpModel.Read
open SCSUpdate.Lattice Channels SCSUpdate.SharpModel.Dyadic
variable {N L : ℕ}

def address (L : ℕ) (i : Fin N) : ZMod (N+1) := (i.val / L : ℕ)

lemma address_eq (i j : Fin N) :
    address L i = address L j ↔ i.val / L = j.val / L := by
  constructor
  · intro h
    have hu := congrArg ZMod.val h
    simpa [address,ZMod.val_natCast,Nat.mod_eq_of_lt
      (show i.val / L < N+1 from (Nat.div_le_self _ _).trans_lt (by omega)),
        Nat.mod_eq_of_lt (show j.val / L < N+1 from (Nat.div_le_self _ _).trans_lt (by omega))] using hu
  · exact fun he => by rw [address,address,he]

abbrev block (N L : ℕ) (hL : 0 < L) : Readings (Fin N) where
  K := Unit
  ch _ := MeasureSite.spike (show 0 < (L:ℝ)⁻¹ by positivity) (show (0:ℝ) ≤ 1 by norm_num)
    (address L) (fun _ => 1) (fun _ => norm_one)

def matrix (L : ℕ) (i j : Fin N) : ℝ :=
  if i.val / L = j.val / L then (L:ℝ)⁻¹ else 0

lemma E_block (hL : 0 < L) (i j : Fin N) :
    E (block N L hL) i j = matrix L i j := by
  have hh (i : Fin N) (z : ZMod (N+1)) :
      (block N L hL).envelope (fun _ => 1) 2 i ⟨(),z⟩ =
        if address L i = z then ((L:ℝ)⁻¹)^((2:ℝ)⁻¹) else 0 := by
    simpa [Readings.envelope,block,MeasureSite.spike,sub_eq_zero,eq_comm] using
      MeasureSite.spike_envelope (show 0 < (L:ℝ)⁻¹ by positivity) zero_le_one
        (address L) (fun _ => 1) (fun _ => norm_one) 2 (fun _ => 1) i z
  rw [E,Fintype.sum_sigma,Fintype.sum_unique]
  change (∑ z : ZMod (N+1), (block N L hL).envelope _ 2 i ⟨(),z⟩ *
    (block N L hL).envelope _ 2 j ⟨(),z⟩) = _
  rw [sum_eq_single (address L i)]
  · rw [hh,hh,ite_eq_left rfl,matrix]
    simp only [address_eq]
    by_cases h : i.val/L = j.val/L
    · rw [ite_eq_left h,ite_eq_left h.symm,← sq,← Real.rpow_two,Real.rpow_inv_rpow (by positivity)
        (by norm_num)]
    · rw [ite_eq_right h,ite_eq_right (Ne.symm h),mul_zero]
  · intro z _ hz
    rw [hh,ite_eq_right hz.symm,zero_mul]
  · simp

lemma A_block (hL : 0 < L) (i j : Fin N) : A (block N L hL) i j = matrix L i j := by
  rw [← E_block hL,A,E]
  refine sum_congr rfl fun z _ => ?_
  have h (i) : (block N L hL).coeff 2 i z =
      ((block N L hL).envelope (fun _ => 1) 2 i z : ℂ) := by
    simp [block,Readings.coeff,Readings.envelope,MeasureSite.spike,Complex.real_smul,apply_ite]
    split <;> simp_all
  rw [h,h,Complex.conj_ofReal,← Complex.ofReal_mul,Complex.ofReal_re]

lemma form_matrix (hL : 0 < L) (hd : L ∣ N) (x : Fin N → ℝ) :
    form (matrix L) x = ‖C L (WithLp.toLp 2 x)‖ ^ 2 := by
  let v : Vec N := WithLp.toLp 2 x
  have hh : ‖C L v‖ ^ 2 = ⟪v,C L v⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq,C_symm,C_nested hL hd dvd_rfl]
  rw [hh,PiLp.inner_apply,form]
  refine sum_congr rfl fun i _ => ?_
  rw [Real.inner_apply,C_apply,cell,sum_filter,mul_sum,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  by_cases he : i.val / L = j.val / L
  · simp [matrix,he,v]; ring
  · simp [matrix,he,Ne.symm he]


def side (L : ℕ) (i : Fin N) : ℝ := if (i.val / L) % 2 = 0 then 1 else -1

lemma side_unit (L : ℕ) (i : Fin N) : |side L i| = 1 := by unfold side; split <;> simp

def wave (N L : ℕ) (hL : 0 < L) :=
  pull (block N (L*2) (by positivity)) id (side L) (side_unit _)

lemma E_wave (hL : 0 < L) (i j : Fin N) : E (wave N L hL) i j = matrix (L*2) i j := E_block (by positivity) _ _

lemma A_wave (hL : 0 < L) (i j : Fin N) :
    A (wave N L hL) i j = matrix L i j - matrix (L*2) i j := by
  rw [wave,A_pull,A_block]
  simp only [id_eq,matrix,side,← Nat.div_div_eq_div_mul,Nat.cast_mul,Nat.cast_ofNat]
  have hv : ((L:ℝ)*2)⁻¹ = (L:ℝ)⁻¹ / 2 := by ring
  rw [hv]
  by_cases he : i.val / L = j.val / L
  · rw [he,ite_eq_left rfl,ite_eq_left rfl]
    split <;> ring
  rw [ite_eq_right he]
  by_cases hf : i.val/L/2 = j.val/L/2
  · rw [ite_eq_left hf]
    split_ifs <;> first | omega | ring
  · simp [hf]

lemma form_block (hL : 0 < L) (hd : L ∣ N) (x : Fin N → ℝ) :
    form (A (block N L hL)) x = ‖C L (WithLp.toLp 2 x)‖ ^ 2 := by
  rw [show A (block N L hL) = matrix L from funext fun _ => funext (A_block hL _)]
  exact form_matrix hL hd x

lemma form_wave (hL : 0 < L) (hd : L*2 ∣ N) (x : Fin N → ℝ) :
    form (A (wave N L hL)) x = ‖C L (WithLp.toLp 2 x)‖ ^ 2 - ‖C (L*2) (WithLp.toLp 2 x)‖ ^ 2 := by
  rw [← form_matrix hL ((dvd_mul_right _ _).trans hd),← form_matrix (by positivity) hd]
  simp only [form,A_wave,mul_sub,sum_sub_distrib]

end SCSUpdate.SharpModel.Read
