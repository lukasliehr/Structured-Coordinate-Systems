module

public import Lean_Code.Update.LatticeAuxRow

@[expose] public section

/-! Passing from the two scalar readouts to the channel data, and
extracting a single row from the joint output. -/

noncomputable section
namespace SCSUpdate.Lattice
open Finset Sites Density
namespace Extra
variable {F : Scale} {s ε p H C B : ℝ} (P : Setup F s ε)

section Data
variable {I : Type} (R : Readings I)

def first : Channels.Data R.ch →ₗ[ℝ] (R.Out → ℂ) where
  toFun y z := (y z.1 z.2).1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def second (y : Channels.Data R.ch) (z : R.Out) := (y z.1 z.2).2

theorem data_nonneg (p : ℝ) (y : Channels.Data R.ch) :
    0 ≤ Channels.dataNorm R.ch p y := by unfold Channels.dataNorm; positivity

theorem data_pow (hp : 0 < p) (y : Channels.Data R.ch) :
    Channels.dataNorm R.ch p y ^ p = countNorm p (first R y) ^ p + countNorm p (second R y) ^ p := by
  rw [Channels.dataNorm, Real.rpow_inv_rpow (by positivity) hp.ne',
    countNorm_rpow hp, countNorm_rpow hp,Fintype.sum_sigma,Fintype.sum_sigma]
  simp only [sum_add_distrib,Real.norm_eq_abs]
  rfl

theorem first_le (hp : 0 < p) (y : Channels.Data R.ch) :
    countNorm p (first R y) ≤ Channels.dataNorm R.ch p y := by
  rw [← Real.rpow_le_rpow_iff (countNorm_nonneg _ _) (data_nonneg _ _ _) hp,data_pow R hp]
  exact le_add_of_nonneg_right (Real.rpow_nonneg (countNorm_nonneg _ _) _)

theorem data_le (hp : 1 ≤ p) (y : Channels.Data R.ch) :
    Channels.dataNorm R.ch p y ≤ countNorm p (first R y) + countNorm p (second R y) := by
  have hp0 := zero_lt_one.trans_le hp
  rw [← Real.rpow_le_rpow_iff (data_nonneg _ _ _) (add_nonneg (countNorm_nonneg _ _)
    (countNorm_nonneg _ _)) hp0,data_pow R hp0]
  exact Real.add_rpow_le_rpow_add (countNorm_nonneg _ _) (countNorm_nonneg _ _) hp

end Data

variable {m r : ℕ}

theorem first_reading (R : Readings (Fin m × P.Input r)) (j : Fin m) (p : ℝ)
    (x : P.Input r → ℝ) :
    first R (P.reading R p j x) = (select R j).read p (Readings.lift x) := by
  funext z
  change ((∑ i, x i • Channels.column R.ch P.markerSign p (j,i)) z.1 z.2).1 =
    ∑ i, (x i : ℂ) * (select R j).coeff p i z
  simp only [Finset.sum_apply,Pi.smul_apply,Prod.fst_sum,Prod.smul_fst,Complex.real_smul]
  rfl

theorem second_reading (R : Readings (Fin m × P.Input r)) (j : Fin m) (p : ℝ)
    (x : P.Input r → ℝ) :
    second R (P.reading R p j x) = (select R j).env (arraySign P) p x := by
  funext z
  change ((∑ i, x i • Channels.column R.ch P.markerSign p (j,i)) z.1 z.2).2 =
    ∑ i, x i * (select R j).envelope (arraySign P) p i z
  simp only [Finset.sum_apply,Pi.smul_apply,Prod.snd_sum,Prod.smul_snd,smul_eq_mul]
  rfl


theorem card_estimate {I : Type} [Fintype I] (hp : 1 ≤ p) (x : I → ℝ)
    (h : ∀ i, 0 ≤ x i) (_hC : 0 ≤ C) (hx : ∀ i, x i ≤ C) :
    countNorm p x ≤ (Fintype.card I:ℝ) * C := by
  refine (countNorm_antitone zero_lt_one hp x).trans ?_
  simpa only [countNorm,inv_one,Real.rpow_one, Real.norm_of_nonneg (h _), card_univ,nsmul_eq_mul]
    using sum_le_card_nsmul univ x C (fun i _ => hx i)

def toReal (I : Type) : (I → ℂ) →ₗ[ℝ] (I → ℝ) where
  toFun y i := (y i).re
  map_add' _ _ := rfl
  map_smul' t y := by funext i; simp

theorem toReal_le {I : Type} [Fintype I] (hp : 0 < p) (x : I → ℂ) :
    countNorm p (toReal I x) ≤ countNorm p x :=
  countNorm_mono hp fun i => Complex.abs_re_le_norm (x i)

section Stacked
variable {I K : Type} [Fintype K] (R : K → Readings I)

def get (k : K) : Channels.Data (Readings.stack R).ch →ₗ[ℝ] ((R k).Out → ℂ) :=
  (LinearMap.funLeft ℝ ℂ (fun z => Readings.stackEquiv R ⟨k,z⟩)).comp (first (Readings.stack R))

theorem get_le (hp : 0 < p) (k : K) (y : Channels.Data (Readings.stack R).ch) :
    countNorm p (get R k y) ≤ Channels.dataNorm (Readings.stack R).ch p y := by
  refine le_trans ?_ (first_le _ hp y)
  conv_rhs => rw [← countNorm_reindex p (Readings.stackEquiv R),Readings.sigma_norm hp]
  exact le_trans (le_abs_self _) (point_le_countNorm hp (fun i => countNorm p (fun z => first (Readings.stack R) y (Readings.stackEquiv R ⟨i,z⟩))) k)

end Stacked

theorem get_reading {K : Type} [Fintype K] (R : K → Readings (Fin m × P.Input r))
    (p : ℝ) (j : Fin m) (k : K) (x : P.Input r → ℝ) :
    get R k (P.reading (Readings.stack R) p j x) =
      (select (R k) j).read p (Readings.lift x) := by
  rw [get,LinearMap.comp_apply,first_reading]
  rfl

end Extra
end SCSUpdate.Lattice
