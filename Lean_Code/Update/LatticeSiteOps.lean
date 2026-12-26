module

public import Lean_Code.Update.LatticeSites

@[expose] public section

/-! # The site maps, with zero padding to a full period -/

noncomputable section
namespace SCSUpdate.Lattice
open Finset ShowcaseProofs.D

section Embedding
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J] {e : I → J} {p : ℝ}

def push (e : I → J) : Op I J where
  toFun x j := ∑ i, if e i = j then x i else 0
  map_add' x y := by funext j; simp [ite_add_ite, ← sum_add_distrib]
  map_smul' t x := by funext j; simp [mul_sum, mul_ite]

omit [Fintype J] in
lemma push_apply (he : Function.Injective e) (x : I → ℝ) (i : I) :
    push e x (e i) = x i := by
  change (∑ t, if e t = e i then x t else 0) = _
  rw [sum_eq_single i, ite_eq_left rfl]
  · exact fun j _ hj => ite_eq_right (fun hh => hj (he hh))
  · simp

omit [Fintype J] in
lemma push_zero {i : J} (hi : ¬ ∃ j, e j = i) (x : I → ℝ) : push e x i = 0 := by
  exact sum_eq_zero fun j _ => ite_eq_right (fun h => hi ⟨j,h⟩)

omit [Fintype J] in
lemma push_single [DecidableEq I] (e : I → J) (i : I) :
    push e (Pi.single i 1) = Pi.single (e i) 1 := by
  funext j
  change (∑ t, if e t = j then (Pi.single i 1 : I → ℝ) t else 0) = _
  rw [sum_eq_single i, Pi.single_eq_same, Pi.single_apply]
  · by_cases hj : j = e i <;> simp [eq_comm, hj]
  · exact fun t _ ht => by rw [Pi.single_eq_of_ne ht]; simp
  · simp

lemma push_norm (hp : 0 < p) (he : Function.Injective e) (x : I → ℝ) :
    countNorm p (push e x) = countNorm p x := by
  unfold countNorm
  rw [← sum_subset (subset_univ (univ.image e)) (fun j _ hj => by
    rw [push_zero (e := e) (by simpa using hj), norm_zero, Real.zero_rpow hp.ne']),
    sum_image he.injOn]
  simp only [push_apply he]

omit [DecidableEq J] in
lemma pull_norm (hp : 0 < p) (he : Function.Injective e) (x : J → ℝ) :
    countNorm p (fun i => x (e i)) ≤ countNorm p x := by
  classical
  unfold countNorm
  refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
  have he' := sum_le_sum_of_subset_of_nonneg (f := fun j => ‖x j‖ ^ p)
    (subset_univ (univ.image e)) (fun _ _ _ => by positivity)
  rwa [sum_image he.injOn] at he'

end Embedding

namespace Sites
variable {n a : ℕ} [NeZero n] [NeZero a] {p θ : ℝ}

def put : Op (Site n a) (Line n a) := push position

def get : Op (Line n a) (Site n a) := LinearMap.funLeft ℝ ℝ position

lemma get_put (x : Site n a → ℝ) : get (put x) = x := funext (push_apply position_inj x)

lemma put_norm (hp : 0 < p) (x : Site n a → ℝ) : countNorm p (put x) = countNorm p x :=
  push_norm hp position_inj x

lemma get_norm (hp : 0 < p) (x : Line n a → ℝ) : countNorm p (get x) ≤ countNorm p x :=
  pull_norm hp position_inj x

lemma put_zero (x : Site n a → ℝ) : put x 0 = 0 :=
  push_zero (fun ⟨i,hi⟩ => position_ne_zero i hi) x

lemma put_profile : put (profile (n := n) (a := a)) = bar - Pi.single 0 1 := by
  funext z
  by_cases hz : z = 0
  · simp [hz, put_zero, bar_zero]
  rw [Pi.sub_apply, Pi.single_eq_of_ne hz, sub_zero]
  by_cases h : ∃ t, position t = z
  · obtain ⟨t, rfl⟩ := h
    exact (push_apply position_inj _ t).trans (bar_position t).symm
  · rw [position_range] at h
    exact (push_zero (mt (position_range z).mp h) _).trans (bar_vanish
      (lt_of_not_ge (fun he => h ⟨hz,he⟩))).symm

def total (n a : ℕ) [NeZero n] [NeZero a] : ℝ := ∑ x : Site n a, profile x

lemma size_le_total (n a : ℕ) [NeZero n] [NeZero a] :
    (size n a : ℝ) ≤ 12 * total n a := by
  let U := (ZMod 2 × ZMod n) × Within a
  let ι (u : U) : Site n a := ((0,u.1),u.2)
  have he : Function.Injective ι := by
    intro x y h
    exact Prod.ext (congrArg (fun z => z.1.2) h) (congrArg (fun z : Site n a => z.2) h)
  have hs : (Fintype.card U : ℝ) ≤ total n a := by
    have hg := sum_le_sum_of_subset_of_nonneg (f := profile)
      (subset_univ (univ.image ι)) (fun i _ _ => (profile_range i).1)
    rw [sum_image he.injOn] at hg
    have hf (u : U) : profile (ι u) = 1 := by simp [profile, plateau, ι]
    simpa only [total, hf, sum_const, card_univ, nsmul_eq_mul, mul_one] using hg
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 12))
  simp only [U, size, radius, width, Within, Fintype.card_prod, ZMod.card]
  push_cast
  exact le_of_eq (by ring)

lemma total_pos (n a : ℕ) [NeZero n] [NeZero a] : 0 < total n a := by
  have hn : (0:ℝ) < size n a := by exact_mod_cast NeZero.pos (size n a)
  linarith [size_le_total n a]

def mean : (Site n a → ℝ) →ₗ[ℝ] ℝ where
  toFun x := (∑ i, x i) / total n a
  map_add' x y := by simp [sum_add_distrib, add_div]
  map_smul' t x := by simp [← mul_sum, mul_div_assoc]

def rest : Op (Site n a) (Site n a) := LinearMap.id - mean.smulRight profile

lemma rest_apply (x : Site n a → ℝ) : rest x = x - mean x • profile := rfl

lemma mean_profile : mean (profile (n := n) (a := a)) = 1 := div_self (total_pos n a).ne'

lemma mean_rest (x : Site n a → ℝ) : mean (rest x) = 0 := by
  rw [rest_apply, map_sub, map_smul, mean_profile, smul_eq_mul, mul_one, sub_self]

lemma rest_profile : rest (profile (n := n) (a := a)) = 0 := by
  rw [rest_apply, mean_profile, one_smul, sub_self]

lemma rest_add_mean (x : Site n a → ℝ) : rest x + mean x • profile = x :=
  sub_add_cancel _ _

lemma profile_norm (hp : 0 < p) :
    countNorm p (profile (n := n) (a := a)) ≤ (size n a : ℝ) ^ p⁻¹ := by
  rw [← put_norm hp, put_profile]
  have h : (size n a : ℝ) = Fintype.card (Line n a) := by rw [ZMod.card]
  rw [h, ← countNorm_one]
  refine countNorm_mono hp fun z => ?_
  rw [norm_one, Pi.sub_apply]
  by_cases hz : z = 0
  · simp [hz, bar_zero]
  · have hn := NeZero.pos n
    rw [Pi.single_eq_of_ne hz, sub_zero, bar, Real.norm_of_nonneg (by positivity)]
    apply (div_le_one (by positivity)).mpr
    exact_mod_cast (card_filter_le _ _).trans (card_range _).le

lemma mean_bound (hp : 1 < p) (x : Site n a → ℝ) :
    (size n a : ℝ) ^ p⁻¹ * |mean x| ≤ 12 * countNorm p x := by
  have hpq := Real.HolderConjugate.conjExponent hp
  have ht := total_pos n a
  have hn : (0:ℝ) < size n a := by exact_mod_cast NeZero.pos (size n a)
  have hc : (Fintype.card (Site n a) : ℝ) ≤ (size n a : ℝ) := by
    rw [card_site]
    exact_mod_cast (show 2 * radius n a ≤ size n a by unfold size; omega)
  change _ * |(∑ i, x i) / total n a| ≤ _
  rw [abs_div, abs_of_pos ht, ← mul_div_assoc, div_le_iff₀ ht]
  calc
    _ ≤ (size n a : ℝ) ^ p⁻¹ * ((size n a : ℝ) ^ (Real.conjExponent p)⁻¹ * countNorm p x) :=
      mul_le_mul_of_nonneg_left ((abs_sum_le_countNorm hpq x).trans
        (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) hc hpq.symm.inv_pos.le)
          (countNorm_nonneg _ _))) (by positivity)
    _ = (size n a : ℝ) * countNorm p x := by
      rw [← mul_assoc, ← Real.rpow_add hn, hpq.inv_add_inv_eq_one, Real.rpow_one]
    _ ≤ _ := (mul_le_mul_of_nonneg_right (size_le_total n a)
      (countNorm_nonneg _ _)).trans_eq (by ring)

lemma rest_bound (hp : 1 < p) (x : Site n a → ℝ) :
    countNorm p (rest x) ≤ 13 * countNorm p x := by
  have hp0 := zero_lt_one.trans hp
  have hm := mean_bound hp x
  rw [rest_apply]
  refine (countNorm_sub_le hp.le _ _).trans ?_
  rw [countNorm_smul hp0, Real.norm_eq_abs]
  exact (add_le_add_right ((mul_le_mul_of_nonneg_left (profile_norm hp0)
    (abs_nonneg (mean x))).trans ((mul_comm _ _).le.trans hm)) _).trans_eq (by ring)

lemma sum_profile (x : Site n a → ℝ) : ∑ i, rest x i = 0 := by
  have h := mean_rest x
  exact (div_eq_zero_iff.mp h).resolve_right (total_pos n a).ne'

def centered (N R : ℕ) [NeZero N] : Finset (ZMod N) :=
  univ.filter (fun z => z.valMinAbs.natAbs ≤ R)

lemma centered_cut {R : ℕ} (hR : R ≤ radius n a) : Cut (centered (size n a) R) := by
  have hn := radius_pos n a
  refine ⟨R+1, (size n a : ℤ)-R, by omega, by unfold size; omega, by omega, Or.inr ?_⟩
  ext z
  simp only [centered, cycleWindow, mem_compl, mem_filter, mem_univ, true_and,
    ZMod.valMinAbs_natAbs_eq_min]
  omega

lemma put_get (x : Line n a → ℝ) :
    put (get x) = mask (centered (size n a) (radius n a)) x - x 0 • Pi.single 0 1 := by
  funext z
  by_cases hz : z = 0
  · simp [hz, put_zero, mask_apply, centered]
  rw [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_of_ne hz, smul_zero, sub_zero, mask_apply]
  by_cases h : z.valMinAbs.natAbs ≤ radius n a
  · obtain ⟨i, rfl⟩ := (position_range z).mpr ⟨hz,h⟩
    rw [put, push_apply position_inj, ite_eq_left (by simpa [centered])]
    rfl
  · rw [ite_eq_right (by simpa [centered] using h)]
    exact push_zero (fun he => h ((position_range z).mp he).2) _

lemma bar_masks : (bar : Line n a → ℝ) =
    (n:ℝ)⁻¹ • ∑ i ∈ range n, mask (centered (size n a) (reach a n i)) (fun _ => 1) := by
  funext z
  simp only [bar, score, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, mask_apply, centered,
    mem_filter, mem_univ, true_and, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rw [div_eq_mul_inv, mul_comm]

lemma profile_diff_bound {C : ℝ} (hp : 1 < p) (hθ : 0 < θ) (ht : θ < 1 / p)
    (hc : 0 ≤ C)
    (hcut : ∀ {I : Finset (Line n a)}, Cut I → ∀ x : Line n a → ℝ,
      countNorm p (diff (size n a) θ (mask I x)) ≤ C * countNorm p (diff (size n a) θ x)) :
    countNorm p (diff (size n a) θ (put (profile (n:=n) (a:=a)))) ≤
      (C + 2) * (size n a : ℝ) ^ (p⁻¹ - θ) := by
  have hp0 := zero_lt_one.trans hp
  have hn := NeZero.pos n
  have hN : (1:ℝ) ≤ size n a := by exact_mod_cast NeZero.pos (size n a)
  have hN0 : (0:ℝ) < size n a := zero_lt_one.trans_le hN
  have ht' := ht.trans ((div_lt_one hp0).mpr hp)
  have he : countNorm p (diff (size n a) θ (fun _ => 1)) ≤
      (size n a : ℝ) ^ (p⁻¹ - θ) := by
    have hu := (sub_pos.mpr (cycleDamping_lt_one (size n a))).le
    rw [diff_one hθ ht', countNorm_smul hp0, countNorm_one, ZMod.card,
      Real.norm_of_nonneg (Real.rpow_nonneg hu _)]
    refine (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hu (one_sub_cycleDamping_bounds _).2 hθ.le) (by positivity)).trans_eq ?_
    rw [one_div, Real.inv_rpow hN0.le, Real.rpow_sub hN0, div_eq_mul_inv, mul_comm]
  have hb : countNorm p (diff (size n a) θ bar) ≤ C * (size n a : ℝ) ^ (p⁻¹ - θ) := by
    rw [bar_masks, map_smul, map_sum, countNorm_smul hp0, Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left (countNorm_sum_le hp.le _ _) (by positivity)).trans ?_
    apply (inv_mul_le_iff₀ (by positivity)).mpr
    rw [← nsmul_eq_mul]
    refine (sum_le_card_nsmul _ _ _ (fun i hi =>
      (hcut (centered_cut (reach_bound (mem_range.mp hi))) _).trans
      (mul_le_mul_of_nonneg_left he hc))).trans_eq ?_
    rw [card_range]
  rw [put_profile, map_sub, add_mul]
  refine (countNorm_sub_le hp.le _ _).trans (add_le_add hb ((diff_bound hp.le hθ ht' _).trans ?_))
  rw [countNorm_unit hp0]
  exact mul_le_mul_of_nonneg_left (Real.one_le_rpow hN
    (by rw [one_div] at ht; exact sub_nonneg.mpr ht.le)) (by norm_num)

lemma mean_get_diff (hp : 1 < p) (hθ : 0 < θ) (ht : θ < 1) (x : Line n a → ℝ) :
    (size n a : ℝ) ^ (p⁻¹ - θ) * |mean (get x)| ≤
      24 * countNorm p (diff (size n a) θ x) := by
  have hp0 := zero_lt_one.trans hp
  have hN : (0:ℝ) < size n a := by exact_mod_cast NeZero.pos (size n a)
  have he := anti_bound hp.le hθ ht (diff (size n a) θ x)
  rw [anti_diff hθ ht, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hN.le] at he
  rw [Real.rpow_sub hN, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have he' : (2:ℝ) ^ θ ≤ 2 := Real.rpow_le_self_of_one_le (by norm_num) ht.le
  refine (mean_bound hp (get x)).trans ?_
  refine (mul_le_mul_of_nonneg_left ((get_norm hp0 x).trans he) (by norm_num : (0:ℝ) ≤ 12)).trans ?_
  have he'' := mul_le_mul_of_nonneg_right he' (mul_nonneg
    (Real.rpow_nonneg hN.le θ) (countNorm_nonneg p (diff (size n a) θ x)))
  linarith only [he'']

def project : Op (Line n a) (Line n a) := put.comp (rest.comp get)

lemma project_bound (hp : 1 < p) (x : Line n a → ℝ) :
    countNorm p (project x) ≤ 13 * countNorm p x := by
  have hp0 := zero_lt_one.trans hp
  rw [project, LinearMap.comp_apply, LinearMap.comp_apply, put_norm hp0]
  exact (rest_bound hp _).trans (mul_le_mul_of_nonneg_left (get_norm hp0 x) (by norm_num))

lemma project_diff {C : ℝ} (hp : 1 < p) (hθ : 0 < θ) (ht : θ < 1 / p) (hc : 0 ≤ C)
    (hcut : ∀ {I : Finset (Line n a)}, Cut I → ∀ x : Line n a → ℝ,
      countNorm p (diff (size n a) θ (mask I x)) ≤ C * countNorm p (diff (size n a) θ x))
    (hpt : ∀ x : Line n a → ℝ, |x 0| ≤ C * countNorm p (diff (size n a) θ x))
    (x : Line n a → ℝ) :
    countNorm p (diff (size n a) θ (project x)) ≤
      (27 * C + 48) * countNorm p (diff (size n a) θ x) := by
  have hp0 := zero_lt_one.trans hp
  have ht' := ht.trans ((div_lt_one hp0).mpr hp)
  have he := profile_diff_bound hp hθ ht hc hcut
  have hu := mul_le_mul_of_nonneg_left he (abs_nonneg (mean (get x)))
  have hv := mul_le_mul_of_nonneg_left (mean_get_diff hp hθ ht' x)
    (show 0 ≤ C+2 by positivity)
  have hd := diff_bound (N := size n a) hp.le hθ ht' (Pi.single 0 1)
  rw [countNorm_unit hp0, mul_one] at hd
  rw [project, LinearMap.comp_apply, LinearMap.comp_apply, rest_apply, map_sub,
    map_smul, put_get, map_sub, map_sub, map_smul, map_smul]
  refine (countNorm_sub_le hp.le _ _).trans ((add_le_add_left (countNorm_sub_le hp.le _ _) _).trans ?_)
  rw [countNorm_smul hp0, countNorm_smul hp0, Real.norm_eq_abs, Real.norm_eq_abs]
  linarith only [hu, hv, hpt x, mul_le_mul_of_nonneg_left hd (abs_nonneg (x 0)),
    hcut (centered_cut le_rfl) x]

end Sites
end SCSUpdate.Lattice
