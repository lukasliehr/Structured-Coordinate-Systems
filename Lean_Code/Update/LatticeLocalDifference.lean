module

public import Lean_Code.Update.LatticeLocalParity

@[expose] public section

/-! A channel for the cyclic difference, with envelope enlarged by one
translate. The envelope costs at most four, uniformly in the parameters. -/

noncomputable section
namespace SCSUpdate.Lattice
open Finset Sites ShowcaseProofs.D
namespace Local
variable {F : Scale} {s ε p : ℝ} (P : Setup F s ε)

def ker (z : P.Z) := diffK (size P.n P.a) F.α z
def cover (z : P.Z) := |ker P z| + |ker P (z-1)|

theorem cover_dom (z : P.Z) : |ker P z| ≤ cover P z :=
  le_add_of_nonneg_right (abs_nonneg _)

theorem cover_pos (z : P.Z) : 0 ≤ cover P z := (abs_nonneg _).trans (cover_dom P z)

theorem ker_total : ∑ z, |ker P z| ≤ 2 := sum_diffK F.ha (alpha_lt F)

theorem cover_total : ∑ z, cover P z ≤ 4 := by
  unfold cover
  rw [sum_add_distrib]
  have h := Equiv.sum_comp (Equiv.subRight (1 : P.Z)) (fun z => |ker P z|)
  change (∑ z, |ker P (z-1)|) = _ at h
  rw [h]
  linarith [ker_total P]

def extend (f : P.Z → ℝ) (q : P.Grid) : ℝ := if q.1 = 0 then f q.2 else 0

def difference : Sensor P.Col P.Grid where
  m := 1
  pos := one_pos
  f := extend P (ker P)
  env := extend P (cover P)
  dom q := by unfold extend; split; exact cover_dom _ _; simp
  key i := (i.1,position i.2)

theorem difference_mass : ∑ q, (difference P).env q ≤ 4 := by
  change (∑ q : P.Grid, extend P (cover P) q) ≤ 4
  rw [Fintype.sum_prod_type, sum_comm]
  simpa only [extend, sum_ite_eq', mem_univ, ite_true] using! cover_total P

theorem group_sum (x : P.Col → ℝ) (f : P.Z → ℝ) (j : P.K) (z : P.Z) :
    (∑ i : P.Col, x i * extend P f ((j,z) - (i.1,position i.2))) =
      ∑ t, x (j,t) * f (z-position t) := by
  rw [Fintype.sum_prod_type, sum_comm]
  simp only [extend, Prod.fst_sub, Prod.snd_sub, sub_eq_zero, mul_ite, mul_zero,
    sum_ite_eq, mem_univ, ite_true]

theorem D_eval (p : ℝ) (x : P.Col → ℝ) :
    (difference P).main p x = P.D x := by
  funext ⟨j,z⟩
  change (1:ℝ) ^ p⁻¹ * (∑ i : P.Col, x i * extend P (ker P) ((j,z) - (i.1,position i.2))) =
    diff (size P.n P.a) F.α (put (fun i => x (j,i))) z
  have he : (fun i => x (j,i)) = ∑ t : P.X, x (j,t) • Pi.single t (1:ℝ) := by
    funext u
    simp [Finset.sum_apply,Pi.single_apply,mul_ite]
  rw [Real.one_rpow,one_mul,group_sum,he, put, map_sum,map_sum,Finset.sum_apply]
  refine sum_congr rfl fun t _ => ?_
  rw [map_smul,map_smul, push_single,Pi.smul_apply,smul_eq_mul,diff_single F.ha (alpha_lt F)]
  rfl

theorem cover_roll (x : P.Z → ℝ) :
    roll (cover P) x = roll (fun z => |ker P z|) (nextSum x) := by
  funext z
  simp only [roll,cover,nextSum,mul_add,add_mul,sum_add_distrib]
  congr 1
  rw [← Equiv.sum_comp (Equiv.addRight (1:P.Z)) (fun t => x (t-1) * |ker P (z-t)|)]
  change _ = ∑ t : P.Z, x (t+1-1) * |ker P (z-(t+1))|
  simp only [add_sub_cancel_right,sub_add_eq_sub_sub]

theorem roll_put (x : P.X → ℝ) (z : P.Z) :
    roll (cover P) (put x) z = ∑ t, x t * cover P (z-position t) := by
  change (∑ u : P.Z, (∑ i, if position i = u then x i else 0) * cover P (z-u)) = _
  simp only [sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp only [sum_ite_eq,mem_univ,ite_true]

theorem D_env (p : ℝ) (x : P.Col → ℝ) (j : P.K) :
    (fun z => (difference P).side P.signs p x (j,z)) =
      roll (cover P) (put (fun i => flip P x (j,i))) := by
  funext z
  change (1:ℝ) ^ p⁻¹ * (∑ i : P.Col,
    flip P x i * extend P (cover P) ((j,z) - (i.1,position i.2))) = _
  rw [Real.one_rpow,one_mul,group_sum,roll_put]

theorem D_env_norm (hp : Setup.Valid F s p) (x : P.Col → ℝ) :
    countNorm p ((difference P).bank.env P.signs p x) ≤ 12 * countNorm p x := by
  have hp1 := P.hs.trans_le hp.lower
  have hp0 := F.W.pos hp.covers
  rw [Sensor.env_norm, ← flip_norm P p x]
  rw [countNorm_prod hp0, countNorm_prod hp0 (flip P x)]
  have he := countNorm_smul hp0 (12:ℝ)
    (fun j => countNorm p (fun i => flip P x (j,i)))
  rw [Real.norm_of_nonneg (by norm_num)] at he
  rw [← he]
  refine countNorm_mono hp0 fun j => ?_
  rw [D_env,Real.norm_of_nonneg (countNorm_nonneg _ _),Pi.smul_apply,smul_eq_mul,
    Real.norm_of_nonneg (mul_nonneg (by norm_num) (countNorm_nonneg _ _))]
  refine (roll_bound hp1.le _ _).trans ?_
  simp only [abs_of_nonneg (cover_pos P _), put_norm hp0]
  exact mul_le_mul_of_nonneg_right ((cover_total P).trans (by norm_num)) (countNorm_nonneg _ _)

theorem D_fill (hp : Setup.Valid F s p) (c : P.K → ℝ) :
    countNorm p ((difference P).bank.env P.signs p (P.fill c)) ≤ 12 * countNorm p c := by
  have hp1 := P.hs.trans_le hp.lower
  have hp0 := F.W.pos hp.covers
  let v : P.X → ℝ := fun i => profile i * parity i
  have hv : countNorm p (roll (cover P) (put v)) ≤ 6 := by
    rw [cover_roll]
    refine (roll_bound hp1.le _ _).trans ?_
    simp only [abs_abs]
    exact (mul_le_mul (ker_total P) (pair_profile P hp)
      (countNorm_nonneg _ _) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by norm_num)
  rw [Sensor.env_norm, countNorm_prod hp0]
  have h12 := countNorm_smul hp0 (12:ℝ) c
  rw [Real.norm_of_nonneg (by norm_num)] at h12
  rw [← h12]
  refine countNorm_mono hp0 fun j => ?_
  have h : (fun i => flip P (P.fill c) (j,i)) = c j • v := by
    funext i
    change c j * profile i * parity i = c j * (profile i * parity i)
    ring
  have hs : roll (cover P) (c j • put v) = c j • roll (cover P) (put v) := by
    funext z; simp [roll,mul_assoc,mul_sum]
  rw [D_env,h,map_smul,hs,Real.norm_of_nonneg (countNorm_nonneg _ _),countNorm_smul hp0,
    Pi.smul_apply,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 12),mul_comm]
  exact mul_le_mul_of_nonneg_right (hv.trans (by norm_num)) (norm_nonneg _)

theorem diff_sensor : P.Captures (difference P).bank (fun _ => P.D) 12 12 12 := by
  have hm := (difference_mass P).trans (by norm_num : (4:ℝ) ≤ 12)
  refine ⟨?_,Sensor.peak_le _ hm,fun p _ => Sensor.observe _ (by norm_num) (D_eval P p),
    fun _ => D_env_norm P,fun _ => D_fill P⟩
  refine (Sensor.cost_le _ P.hs.le).trans ?_
  change (1:ℝ) ^ s⁻¹ * _ ≤ _
  rw [Real.one_rpow,one_mul]
  exact hm

end Local
end SCSUpdate.Lattice
