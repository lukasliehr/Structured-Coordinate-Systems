module

public import Lean_Code.Update.SharpScalarBounds

@[expose] public section

/-! Repeated interval smoothing produces a plateau with high order cancellation. -/
noncomputable section
namespace SCSUpdate.SharpModel.Scalar
open SCSUpdate.Lattice
open SCSUpdate.Lattice.Kernel
open Finset
variable {Q H a n w A : ℕ} [NeZero Q]

theorem radius_int (t : ℤ) : (t:ZMod Q).valMinAbs.natAbs ≤ t.natAbs := by
  by_cases h : t.natAbs < Q / 2
  · have hh := (ZMod.valMinAbs_spec (t:ZMod Q) t).mpr ⟨rfl, by rw [Set.mem_Ioc]; omega⟩
    rw [hh]
  exact (ZMod.natAbs_valMinAbs_le _).trans (not_lt.mp h)

theorem radius_off (w : ℕ) {i : ℕ} (hi : i ∈ range (2*w)) :
    (offset Q w i).valMinAbs.natAbs ≤ w := by
  rw [mem_range] at hi
  exact (radius_int _).trans (by omega)

omit [NeZero Q] in
theorem mean_apply (x : Arr Q) (w : ℕ) (t : ZMod Q) :
    avg 1 w x t = (2 * (w:ℝ))⁻¹ * ∑ i ∈ range (2*w), x (t-offset Q w i) := by
  simp only [avg_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,move_apply,one_zpow,
    one_mul,offset]

omit [NeZero Q] in
private theorem mean_good (x : Arr Q) (hw : 0 < w) (hx : ∀ t, x t ∈ Set.Icc (0:ℝ) 1) (t) :
    avg 1 w x t ∈ Set.Icc (0:ℝ) 1 := by
  rw [mean_apply]
  refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => (hx _).1),?_⟩
  have hh := sum_le_card_nsmul (range (2*w)) (fun i => x (t-offset Q w i)) 1
    (fun _ _ => (hx _).2)
  rw [card_range,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat,mul_one] at hh
  rw [inv_mul_le_iff₀ (by positivity),mul_one]
  exact hh

private theorem mean_const (x : Arr Q) (hw : 0 < w) (t : ZMod Q) (c : ℝ)
    (hx : ∀ z : ZMod Q, z.valMinAbs.natAbs ≤ w → x (t-z) = c) : avg 1 w x t = c := by
  rw [mean_apply,sum_congr rfl (fun i hi => hx _ (radius_off w hi)),sum_const,card_range,
    nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat,inv_mul_cancel_left₀ (by positivity)]

omit [NeZero Q] in
private theorem mean_step (x : Arr Q) (hw : 0 < w) (hx : ∀ t, x t ∈ Set.Icc (0:ℝ) 1) (t) :
    |avg 1 w x (t+1) - avg 1 w x t| ≤ (w:ℝ)⁻¹ := by
  let f (i : ℕ) := x (t+1-offset Q w i)
  have he (i) : x (t-offset Q w i) = f (i+1) := by
    unfold f
    congr 1
    simp only [offset,Int.cast_add,Int.cast_one,Int.cast_sub,Int.cast_natCast,Nat.cast_add,Nat.cast_one]
    abel
  rw [abs_sub_comm,mean_apply,mean_apply,← mul_sub,← sum_sub_distrib]
  simp only [he]
  change |(2 * (w:ℝ))⁻¹ * ∑ i ∈ range (2*w), (f (i+1)-f i)| ≤ _
  rw [sum_range_sub,abs_mul,abs_of_pos (by positivity : 0 < (2*(w:ℝ))⁻¹)]
  apply le_trans (b := (2*(w:ℝ))⁻¹ * 2)
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h₁ : f (2*w) ∈ Set.Icc (0:ℝ) 1 := hx _
    have h₂ : f 0 ∈ Set.Icc (0:ℝ) 1 := hx _
    exact abs_le.mpr ⟨by linarith [h₁.1,h₂.2],by linarith [h₁.2,h₂.1]⟩
  exact le_of_eq (by field_simp)

def bar (Q n : ℕ) : Arr Q := fun t => if t.valMinAbs.natAbs ≤ n then 1 else 0

omit [NeZero Q] in
theorem smooth_good (hw : 0 < w) (a n : ℕ) (t : ZMod Q) :
    (avg 1 w ^ a) (bar Q n) t ∈ Set.Icc (0:ℝ) 1 := by
  induction a generalizing t with
  | zero => simp [bar]; split <;> simp
  | succ a ih =>
    rw [pow_succ',Module.End.mul_apply]
    exact mean_good _ hw ih _

theorem smooth_inner (hw : 0 < w) (a n : ℕ) (t : ZMod Q)
    (h : t.valMinAbs.natAbs + a*w ≤ n) : (avg 1 w ^ a) (bar Q n) t = 1 := by
  induction a generalizing t with
  | zero =>
    simp only [pow_zero,Module.End.one_apply,bar,ite_eq_left (show t.valMinAbs.natAbs ≤ n by omega)]
  | succ a ih =>
    rw [pow_succ',Module.End.mul_apply]
    apply mean_const _ hw
    intro z hz
    apply ih
    rw [sub_eq_add_neg]
    have hh := radius_add t (-z)
    rw [ZMod.natAbs_valMinAbs_neg] at hh
    rw [Nat.succ_mul] at h
    omega

theorem smooth_outer (hw : 0 < w) (a n : ℕ) (t : ZMod Q)
    (h : n+a*w < t.valMinAbs.natAbs) : (avg 1 w ^ a) (bar Q n) t = 0 := by
  induction a generalizing t with
  | zero =>
    simp only [pow_zero,Module.End.one_apply,bar,ite_eq_right (show ¬ t.valMinAbs.natAbs ≤ n by omega)]
  | succ a ih =>
    rw [pow_succ',Module.End.mul_apply]
    apply mean_const _ hw
    intro z hz
    apply ih
    have hh := radius_add z (t-z)
    rw [add_sub_cancel] at hh
    rw [Nat.succ_mul] at h
    omega

theorem profile_bounds (ha : 0 < a) (hw : 0 < w) (hn : 2*(a*w) ≤ n) :
    ProfileBounds Q n a w (profile Q n a w) := by
  change ProfileBounds Q n a w ((avg 1 w ^ a) (bar Q (n-a*w)))
  refine ⟨smooth_good hw _ _,?_,?_,?_,?_⟩
  · intro t h
    exact smooth_inner hw _ _ _ (by omega)
  · intro t h
    exact smooth_outer hw _ _ _ (by omega)
  · exact smooth_inner hw _ _ _ (by rw [ZMod.valMinAbs_zero]; simp; omega)
  · intro t
    obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    rw [hb,pow_succ',Module.End.mul_apply]
    exact mean_step _ hw (smooth_good hw _ _) _

theorem conv_mean_bound (hH : 0 < H) (hw : 0 < w) (x : Arr Q) :
    countNorm 2 (conv (2*H) (avg 1 w x)) ≤ (4*(H:ℝ)/w) * countNorm 2 x := by
  refine le_trans (conv_flat (by norm_num) (by omega) _
    (C := (2*(H:ℝ)) * (w:ℝ)⁻¹ * countNorm 2 x) ?_) ?_
  · intro i hi
    push_cast at hi
    apply (avg_move (by norm_num : (1:ℝ) ≤ 2) (by simp : |(1:ℝ)| = 1) hw x i).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hi (by positivity)) (countNorm_nonneg _ _)
  · exact le_of_eq (by ring)

theorem smooth_bound (hH : 0 < H) (hw : 0 < w) (a : ℕ) (x : Arr Q) :
    countNorm 2 ((conv (2*H)^a) ((avg 1 w ^ a) x)) ≤ (4*(H:ℝ)/w)^a * countNorm 2 x := by
  have he : Commute (conv (N := Q) (2*H)) (avg 1 w) := by
    apply LinearMap.ext
    intro f
    exact conv_avg_comm _ _ _ f
  rw [← Module.End.mul_apply, ← he.mul_pow]
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ',Module.End.mul_apply,Module.End.mul_apply,pow_succ',mul_assoc]
    exact (conv_mean_bound hH hw _).trans (mul_le_mul_of_nonneg_left ih (by positivity))

theorem profile_error (hE : Even Q) (hH : 0 < H) (hQ : 4*H < Q) (hw : 0 < w) :
    countNorm 2 (convolve (κ Q H a) (profile Q n a w)) ≤
      (4*(H:ℝ)/w)^a * Real.sqrt Q := by
  have ha := raw_anchor (a := a) hE hH hQ
  rw [κ_convolve,countNorm_smul (by norm_num),
    Real.norm_of_nonneg (inv_nonneg.mpr (zero_le_one.trans ha))]
  apply (mul_le_of_le_one_left (countNorm_nonneg _ _) (inv_le_one_of_one_le₀ ha)).trans
  apply (smooth_bound hH hw a (bar Q (n-a*w))).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have ht (z) : ‖bar Q (n-a*w) z‖ ^ (2:ℝ) ≤ 1 := by
    unfold bar
    split <;> norm_num
  have hh := Finset.sum_le_card_nsmul Finset.univ _ _ (fun z _ => ht z)
  rw [card_univ,ZMod.card,nsmul_eq_mul,mul_one] at hh
  rw [countNorm,← one_div,← Real.sqrt_eq_rpow]
  exact Real.sqrt_le_sqrt hh

end SCSUpdate.SharpModel.Scalar
