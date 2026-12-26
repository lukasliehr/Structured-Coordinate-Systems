module

public import Lean_Code.Update.LatticeAxis

@[expose] public section

/-! # The recorded punctured axes -/

noncomputable section
namespace SCSUpdate.Lattice
open Finset Sites

namespace Setup
variable {F : Scale} {s ε p : ℝ} (P : Setup F s ε)

abbrev Tip := {z : P.Z // z ≠ 0}

def arm (x : P.K × P.Tip) : P.Arms := Pi.single x.1 x.2.val

lemma arm_inj : Function.Injective P.arm := by
  intro x y he
  have hh := congrFun he x.1
  rw [arm, arm, Pi.single_eq_same] at hh
  have hi : x.1 = y.1 := by
    by_contra hn
    rw [Pi.single_eq_of_ne hn] at hh
    exact x.2.property hh
  rw [hi, Pi.single_eq_same] at hh
  exact Prod.ext hi (Subtype.ext hh)

lemma arm_ne_zero (x : P.K × P.Tip) : P.arm x ≠ 0 := by
  intro h
  have he := congrFun h x.1
  rw [arm, Pi.single_eq_same] at he
  exact x.2.property he

def inclusion (j : P.K) : P.Z → P.Arms := fun t => Pi.single j t

lemma inclusion_inj (j : P.K) : Function.Injective (P.inclusion j) := by
  intro x y h
  simpa only [inclusion, Pi.single_eq_same] using congrFun h j

lemma inclusion_eq (z : P.Arms) (j : P.K) (u : P.Z) :
    P.inclusion j u = z ↔ P.avoid j z = 0 ∧ u = z j := by
  constructor
  · rintro rfl
    refine ⟨?_, by simp [inclusion]⟩
    funext i
    simp [inclusion, avoid, Pi.single_eq_of_ne i.property]
  rintro ⟨he, rfl⟩
  funext i
  by_cases hi : i = j
  · simp [inclusion, hi]
  · rw [inclusion, Pi.single_eq_of_ne hi]
    exact (congrFun he ⟨i,hi⟩).symm

lemma branch_diff (hp : s ≤ p) (j : P.K) (x : P.Z → ℝ) :
    countNorm p (P.branch j x - push (P.inclusion j) x) ≤
      countNorm p x * (2 * P.k * P.τ) := by
  let v (y : P.Other j → P.Z) := if y = 0 then 0 else P.side j y
  let e := Equiv.piSplitAt j (fun _ => P.Z)
  have he : P.branch j x - push (P.inclusion j) x = fun z => x (e z).1 * v (e z).2 := by
    funext z
    change x (z j) * P.side j (P.avoid j z) - push (P.inclusion j) x z =
      x (z j) * v (P.avoid j z)
    by_cases hz : P.avoid j z = 0
    · have h₀ : push (P.inclusion j) x z = x (z j) := by
        have h₁ := push_apply (P.inclusion_inj j) x (z j)
        rwa [(P.inclusion_eq z j (z j)).mpr ⟨hz,rfl⟩] at h₁
      simp [v, hz, h₀, side_zero]
    · have h₀ : push (P.inclusion j) x z = 0 :=
        push_zero (fun ⟨u, hu⟩ => hz ((P.inclusion_eq _ _ _).mp hu).1) _
      simp [v,hz,h₀]
  rw [he, countNorm_reindex p e (fun z => x z.1 * v z.2), countNorm_pure]
  exact mul_le_mul_of_nonneg_left (P.side_small hp _) (countNorm_nonneg _ _)

def puncture (i : P.K × P.Tip) : P.Grid := (i.1,i.2.val)

lemma puncture_inj : Function.Injective P.puncture :=
  fun _ _ h => Prod.ext (congrArg (fun z : P.Grid => z.1) h) (Subtype.ext (congrArg Prod.snd h))

def arrows : Op P.Grid P.Arms :=
  (push P.arm).comp (LinearMap.funLeft ℝ ℝ P.puncture)

def extract : Op P.Arms P.Grid :=
  (push P.puncture).comp (LinearMap.funLeft ℝ ℝ P.arm)

lemma arrows_norm (hp : 0 < p) (x : P.Grid → ℝ) :
    countNorm p (P.arrows x) ≤ countNorm p x := by
  rw [arrows, LinearMap.comp_apply, push_norm hp P.arm_inj]
  exact pull_norm hp P.puncture_inj x

lemma extract_norm (hp : 0 < p) (x : P.Arms → ℝ) :
    countNorm p (P.extract x) ≤ countNorm p x := by
  rw [extract, LinearMap.comp_apply, push_norm hp P.puncture_inj]
  exact pull_norm hp P.arm_inj x

lemma extract_zero (x : P.Arms → ℝ) (i : P.K) : P.extract x (i,0) = 0 :=
  push_zero (fun ⟨j,hj⟩ => j.2.property (congrArg Prod.snd hj)) _

lemma arrows_zero (x : P.Grid → ℝ) : P.arrows x 0 = 0 :=
  push_zero (fun ⟨_j,hj⟩ => P.arm_ne_zero _ hj) _

lemma extract_arrows (x : P.Grid → ℝ) (i : P.K) (t : P.Z) :
    P.extract (P.arrows x) (i,t) = if t = 0 then 0 else x (i,t) := by
  by_cases ht : t = 0
  · rw [ht, extract_zero, ite_eq_left rfl]
  let j : P.K × P.Tip := (i,⟨t,ht⟩)
  rw [ite_eq_right ht]
  change push P.puncture (fun v => P.arrows x (P.arm v)) (P.puncture j) = _
  rw [push_apply P.puncture_inj]
  exact push_apply P.arm_inj _ j

lemma arrows_sum (x : P.Grid → ℝ) :
    ∑ i : P.K, push (P.inclusion i) (fun u => x (i,u)) =
      P.arrows x + (∑ i, x (i,0)) • Pi.single 0 1 := by
  funext z
  rw [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_mul]
  change (∑ i, ∑ u, if P.inclusion i u = z then x (i,u) else 0) =
    (∑ j : P.K × P.Tip, if P.arm j = z then x (P.puncture j) else 0) + _
  rw [Fintype.sum_prod_type, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← Equiv.sum_comp (Equiv.optionSubtypeNe (0 : P.Z)), Fintype.sum_option, add_comm]
  congr 1
  simp [inclusion, Pi.single_apply, eq_comm]

def singleAxis : Op P.X P.Z := (Kernel.conv P.H).comp put

lemma singleAxis_norm (hp : Valid F s p) (x : P.X → ℝ) :
    countNorm p (P.singleAxis x) ≤ 3 * countNorm p x := by
  have he := Kernel.conv_bound (F.W.one_lt hp.covers).le P.bounds.H_pos (put x)
  rw [put_norm (F.W.pos hp.covers)] at he
  exact he

lemma singleAxis_zero (hp : Valid F s p) (x : P.X → ℝ) :
    |P.singleAxis x 0| ≤ P.τ * countNorm p x := by
  have hpq := Real.HolderConjugate.conjExponent (F.W.one_lt hp.covers)
  let v (z : P.Z) := |(P.κ - Pi.single 0 1 : P.Z → ℝ) (-z)|
  have hv : countNorm (Real.conjExponent p) v ≤ P.τ := by
    have hu := P.κ_small hp.dual
    rw [← countNorm_reindex _ (Equiv.neg P.Z)] at hu
    simpa [v, countNorm] using hu
  have hx : put x = ∑ z : P.Z, put x z • Pi.single z 1 := by
    funext u
    simp [Finset.sum_apply, Pi.single_apply, mul_ite]
  have he : P.singleAxis x 0 = ∑ z : P.Z, put x z * P.κ (-z) := by
    change Kernel.conv P.H (put x) 0 = _
    conv_lhs => rw [hx, map_sum, Finset.sum_apply]
    exact sum_congr rfl fun z _ => by
      rw [map_smul, Pi.smul_apply, smul_eq_mul, Kernel.conv_single, zero_sub]
      rfl

  have hw : countNorm p (fun z => |put x z|) = countNorm p x := by
    simpa [countNorm] using put_norm hpq.pos x
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ = ∑ z, v z * |put x z| := by
      apply sum_congr rfl
      intro z _
      by_cases hz : z = 0
      · simp [hz, put_zero]
      · simp [v, hz, abs_mul, mul_comm]
    _ ≤ _ := (holder hpq.symm _ _).trans
      (mul_le_mul hv hw.le (countNorm_nonneg _ _) P.τ_pos.le)

def rows : Op P.Col P.Grid := right P.K P.singleAxis

lemma rows_bound (hp : Valid F s p) (x : P.Col → ℝ) :
    countNorm p (P.rows x) ≤ 3 * countNorm p x :=
  right_bound (F.W.pos hp.covers) (by norm_num) _ (P.singleAxis_norm hp) x

lemma rows_zero (hp : Valid F s p) (x : P.Col → ℝ) :
    (∑ i, |P.rows x (i,0)|) ≤ ε * countNorm p x := by
  calc
    _ ≤ ∑ _i : P.K, P.τ * countNorm p x := by
      exact sum_le_sum fun i _ =>
        (P.singleAxis_zero hp (fun t => x (i,t))).trans
          (mul_le_mul_of_nonneg_left (countNorm_fiber (F.W.pos hp.covers) x i) P.τ_pos.le)
    _ ≤ _ := by
      rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right P.kτ (countNorm_nonneg _ _)

lemma Q_approx (hp : Valid F s p) (x : P.Col → ℝ) :
    countNorm p (P.Q x - P.arrows (P.rows x)) ≤ 7 * ε * countNorm p x := by
  have hp0 := F.W.pos hp.covers
  have hp1 := (F.W.one_lt hp.covers).le
  let v (i : P.K) (t : P.Z) := P.rows x (i,t)
  have he : P.Q x - P.arrows (P.rows x) =
      (∑ i : P.K, (P.branch i (v i) - push (P.inclusion i) (v i))) +
        (∑ i, P.rows x (i,0)) • Pi.single 0 1 := by
    rw [sum_sub_distrib]
    unfold v
    rw [arrows_sum]
    change P.Q x - _ = P.Q x - _ + _
    abel
  have h₁ (i : P.K) : countNorm p (P.branch i (v i) - push (P.inclusion i) (v i)) ≤
      3 * countNorm p x * (2 * P.k * P.τ) := by
    have := P.τ_pos
    exact (P.branch_diff hp.lower i _).trans (mul_le_mul_of_nonneg_right
      ((countNorm_fiber hp0 (P.rows x) i).trans (P.rows_bound hp x)) (by positivity))
  rw [he]
  refine (countNorm_add_le hp1 _ _).trans ?_
  rw [countNorm_smul hp0, Real.norm_eq_abs, countNorm_unit hp0, mul_one]
  refine (add_le_add ((countNorm_sum_le hp1 _ _).trans (sum_le_card_nsmul _ _ _ (fun i _ => h₁ i)))
    ((abs_sum_le_sum_abs _ _).trans (P.rows_zero hp x))).trans ?_
  rw [card_univ, ZMod.card, nsmul_eq_mul]
  have hk : (P.k : ℝ)^2 * P.τ ≤ ε := P.bounds.kernel
  linarith only [mul_le_mul_of_nonneg_right hk (countNorm_nonneg p x)]

lemma Q_norm (hp : Valid F s p) (x : P.Col → ℝ) :
    countNorm p (P.Q x) ≤ 4 * countNorm p x := by
  have he := (congrArg (countNorm p)
    (sub_add_cancel (P.Q x) (P.arrows (P.rows x)))).ge.trans
    (countNorm_add_le (F.W.one_lt hp.covers).le _ _)
  have hm := he.trans (add_le_add (P.Q_approx hp x)
    ((P.arrows_norm (F.W.pos hp.covers) _).trans (P.rows_bound hp x)))
  linarith only [hm, mul_le_mul_of_nonneg_right P.small (countNorm_nonneg p x),
    countNorm_nonneg p x]

lemma Q_zero (hp : Valid F s p) (x : P.Col → ℝ) :
    |P.Q x 0| ≤ 7 * ε * countNorm p x := by
  have he := (point_le_countNorm (F.W.pos hp.covers) _ 0).trans (P.Q_approx hp x)
  rw [Pi.sub_apply, arrows_zero, sub_zero, Real.norm_eq_abs] at he
  exact he

lemma extract_rows (hp : Valid F s p) (x : P.Col → ℝ) :
    countNorm p (P.extract (P.arrows (P.rows x)) - P.rows x) ≤ ε * countNorm p x := by
  let v (i : P.K) := P.rows x (i,0)
  have he : P.extract (P.arrows (P.rows x)) - P.rows x =
      fun z => -v z.1 * (Pi.single 0 1 : P.Z → ℝ) z.2 := by
    ext1 x
    obtain ⟨i,z⟩ := x
    rw [Pi.sub_apply, extract_arrows]
    by_cases hz : z = 0 <;> simp [hz, v]
  have hp0 := F.W.pos hp.covers
  rw [he, countNorm_pure p (fun i => -v i) _, countNorm_unit hp0, mul_one]
  change countNorm p (-v) ≤ _
  rw [countNorm_neg]
  refine (countNorm_antitone zero_lt_one (F.W.one_lt hp.covers).le v).trans ?_
  simpa [countNorm, v] using P.rows_zero hp x

lemma extract_Q (hp : Valid F s p) (x : P.Col → ℝ) :
    countNorm p (P.extract (P.Q x) - P.rows x) ≤ 8 * ε * countNorm p x := by
  have he := (P.extract_norm (F.W.pos hp.covers) _).trans (P.Q_approx hp x)
  rw [map_sub] at he
  rw [← sub_add_sub_cancel _ (P.extract (P.arrows (P.rows x))) _]
  exact ((countNorm_add_le (F.W.one_lt hp.covers).le _ _).trans
    (add_le_add he (P.extract_rows hp x))).trans_eq (by ring)

end Setup
end SCSUpdate.Lattice
