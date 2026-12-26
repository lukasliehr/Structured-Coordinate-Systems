module

public import Lean_Code.Update.LatticeReadings

@[expose] public section

/-! Counting norms, averages and repeated coordinates. -/

noncomputable section
open Finset
namespace SCSUpdate.Lattice
open Channels
namespace MeasureSite

variable {I J : Type} [Fintype I] [Fintype J] {p C : ℝ}

def weight (p : ℝ) (I : Type) [Fintype I] := (Fintype.card I : ℝ) ^ p⁻¹
def av (x : I → ℂ) : ℂ := (Fintype.card I : ℂ)⁻¹ * ∑ i, x i
def rows (x : I × J → ℂ) (i : I) := av fun j => x (i,j)
def cols (x : I × J → ℂ) (j : J) := av fun i => x (i,j)
def repeatL (I : Type) (x : J → ℂ) (t : I × J) := x t.2
def repeatR (J : Type) (x : I → ℂ) (t : I × J) := x t.1

theorem av_const [Nonempty I] (c : ℂ) : av (fun _ : I => c) = c := by
  rw [av, sum_const, card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ (by exact_mod_cast
    Fintype.card_ne_zero)]

theorem av_add (x y : I → ℂ) : av (fun i => x i + y i) = av x + av y := by
  rw [av, sum_add_distrib, mul_add, av, av]

theorem av_sub (x y : I → ℂ) : av (fun i => x i - y i) = av x - av y := by
  rw [av, sum_sub_distrib, mul_sub, av, av]

theorem av_mul (c : ℂ) (x : I → ℂ) : av (fun i => c * x i) = c * av x := by
  rw [av, ← mul_sum, av, mul_left_comm]

theorem av_mul' (x : I → ℂ) (c : ℂ) : av (fun i => x i * c) = av x * c := by
  rw [av, ← sum_mul, av, mul_assoc]

theorem weight_pos (p : ℝ) (I : Type) [Fintype I] [Nonempty I] : 0 < weight p I :=
  Real.rpow_pos_of_pos (by exact_mod_cast Fintype.card_pos) _

theorem weight_pow (hp : 0 < p) (I : Type) [Fintype I] :
    weight p I ^ p = Fintype.card I :=
  Real.rpow_inv_rpow (by positivity) hp.ne'

theorem av_power [Nonempty I] (hp : 1 ≤ p) (x : I → ℂ) :
    (Fintype.card I : ℝ) * ‖av x‖ ^ p ≤ ∑ i, ‖x i‖ ^ p := by
  have hc : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  have h := (convexOn_rpow hp).map_sum_le (t := univ)
    (w := fun _ : I => (Fintype.card I : ℝ)⁻¹) (p := fun i => ‖x i‖)
    (fun _ _ => by positivity) (by rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ hc.ne'])
    (fun _ _ => norm_nonneg _)
  simp only [smul_eq_mul, ← mul_sum] at h
  rw [mul_comm, ← le_div_iff₀ hc, div_eq_inv_mul]
  refine le_trans (Real.rpow_le_rpow (norm_nonneg _) ?_ (zero_le_one.trans hp)) h
  rw [av, norm_mul, norm_inv, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)

theorem weight_rows [Nonempty J] (hp : 1 ≤ p) (x : I × J → ℂ) :
    weight p J * countNorm p (rows x) ≤ countNorm p x := by
  have hp0 := zero_lt_one.trans_le hp
  rw [← Real.rpow_le_rpow_iff (mul_nonneg (weight_pos _ _).le (countNorm_nonneg _ _))
    (countNorm_nonneg _ _) hp0, Real.mul_rpow (weight_pos _ _).le (countNorm_nonneg _ _),
    weight_pow hp0, countNorm_rpow hp0, countNorm_rpow hp0, Fintype.sum_prod_type, mul_sum]
  exact sum_le_sum fun i _ => av_power hp (fun j => x (i,j))

theorem weight_cols [Nonempty I] (hp : 1 ≤ p) (x : I × J → ℂ) :
    weight p I * countNorm p (cols x) ≤ countNorm p x := by
  rw [← countNorm_reindex p (Equiv.prodComm J I) x]
  exact weight_rows hp (fun t : J × I => x (t.2,t.1))

theorem weight_av [Nonempty I] (hp : 1 ≤ p) (x : I → ℂ) :
    weight p I * ‖av x‖ ≤ countNorm p x := by
  have hp0 := zero_lt_one.trans_le hp
  rw [← Real.rpow_le_rpow_iff (mul_nonneg (weight_pos _ _).le (norm_nonneg _))
    (countNorm_nonneg _ _) hp0, Real.mul_rpow (weight_pos _ _).le (norm_nonneg _),
    weight_pow hp0, countNorm_rpow hp0]
  exact av_power hp x

theorem norm_const (hp : 0 < p) (I : Type) [Fintype I] (z : ℂ) :
    countNorm p (fun _ : I => z) = weight p I * ‖z‖ := by
  rw [countNorm, sum_const, card_univ, nsmul_eq_mul, Real.mul_rpow (by positivity) (by positivity),
    Real.rpow_rpow_inv (norm_nonneg _) hp.ne']
  rfl

theorem repeatL_norm (_hp : 0 < p) (I : Type) [Fintype I] (x : J → ℂ) :
    countNorm p (repeatL I x) = weight p I * countNorm p x := by
  simp only [countNorm, repeatL, Fintype.sum_prod_type, sum_const, card_univ, nsmul_eq_mul]
  rw [Real.mul_rpow (by positivity) (by positivity)]
  rfl

theorem repeatR_norm (hp : 0 < p) (J : Type) [Fintype J] (x : I → ℂ) :
    countNorm p (repeatR J x) = weight p J * countNorm p x := by
  rw [← countNorm_reindex p (Equiv.prodComm J I) (repeatR J x)]
  exact repeatL_norm hp J x

theorem countNorm_dom {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] (hp : 0 < p)
    (hc : 0 ≤ C) {x : I → E} {y : I → F} (h : ∀ i, ‖x i‖ ≤ C * ‖y i‖) :
    countNorm p x ≤ C * countNorm p y := by
  rw [countNorm_le_iff hp hc]
  simp only [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← Real.mul_rpow hc (norm_nonneg _)]
  exact Real.rpow_le_rpow (norm_nonneg _) (h i) hp.le

theorem norm_rows_le {E : Type} [NormedAddCommGroup E] (hp : 1 ≤ p) (x : I × J → E)
    (hC : 0 ≤ C) (h : ∀ i, countNorm p (fun j => x (i,j)) ≤ C) :
    countNorm p x ≤ Fintype.card I * C := by
  have hp0 := zero_lt_one.trans_le hp
  rw [countNorm_prod hp0 x]
  calc
    _ ≤ countNorm p (fun _ : I => (C : ℂ)) :=
      countNorm_mono hp0 (fun i => by
        rw [Real.norm_of_nonneg (countNorm_nonneg _ _), Complex.norm_real,
          Real.norm_of_nonneg hC]
        exact h i)
    _ = weight p I * C := by rw [norm_const hp0, Complex.norm_real,Real.norm_of_nonneg hC]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hC
      cases isEmpty_or_nonempty I with
      | inl he => simp [weight, Real.zero_rpow (inv_pos.mpr hp0).ne']
      | inr hn =>
        have hi : (1:ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos
        exact (Real.rpow_le_rpow_of_exponent_le hi (inv_le_one_of_one_le₀ hp)).trans_eq
          (Real.rpow_one _)

end MeasureSite
end SCSUpdate.Lattice
