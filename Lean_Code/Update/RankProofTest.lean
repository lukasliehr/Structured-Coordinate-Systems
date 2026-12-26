module

public import Lean_Code.Update.Rank

@[expose] public section

/-!
A finite two-point law for the rank estimate. The three equiprobable outcomes
give the centered values 2, −1, −1. Averaging over cyclic shifts of all but
one coordinate gives the diagonal lower bound directly by convexity.
-/
noncomputable section
open MeasureTheory Filter ShowcaseProofs
open SchauderTranslates.LpConstruction (SupportedOn norm_finset_sum_rpow)
open scoped ENNReal Topology Function
namespace SCSUpdate
namespace RankProof

private def law (k : Fin 3) : ℝ := if k = 0 then 2 else -1

private theorem law_sum : ∑ k, law k = 0 := by norm_num [Fin.sum_univ_three, law, show (2:Fin 3) ≠ 0 by decide]

private def mass (r t : ℝ) : ℝ := ∑ k, |law k + t| ^ r

private theorem mass_eq (r t : ℝ) :
    mass r t = |2+t|^r + 2 * |1-t|^r := by
  simp only [mass, Fin.sum_univ_three, law, show (2:Fin 3) ≠ 0 by decide]
  norm_num
  rw [show -1 + t = -(1-t) by ring, abs_neg]
  ring

private theorem law_gap {r : ℝ} (hr : 1 < r) (hne : r ≠ 2) :
    ∃ t, 0 < mass r t ∧ mass r t < mass r 0 := by
  have hd : HasDerivAt (fun t : ℝ => (2+t)^r + 2 * (1-t)^r)
      (r * (2 ^ (r-1) - 2)) 0 := by
    have d := (((hasDerivAt_id' (0:ℝ)).const_add 2).rpow_const (Or.inr hr.le)).add
      ((((hasDerivAt_id' (0:ℝ)).const_sub 1).rpow_const (Or.inr hr.le)).const_mul 2)
    convert d using 1
    norm_num
    ring
  have hd' : HasDerivAt (mass r) (r * (2 ^ (r-1) - 2)) 0 := by
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (show (-1:ℝ) < 0 by norm_num) (show (0:ℝ) < 1 by norm_num)]
      with t ht
    rw [mass_eq, abs_of_pos (show 0 < 2+t by linarith [ht.1]),
      abs_of_pos (show 0 < 1-t by linarith [ht.2])]
  have hpos : 0 < mass r 0 := by rw [mass_eq]; norm_num; positivity
  by_contra! h
  have hm : IsLocalMin (mass r) 0 := by
    filter_upwards [hd'.continuousAt.eventually (lt_mem_nhds hpos)] with t ht
    exact h t ht
  have he := (mul_eq_zero.mp (hm.hasDerivAt_eq_zero hd')).resolve_left (by linarith)
  have he' : (2:ℝ) ^ (r-1) = (2:ℝ) ^ (1:ℝ) := by
    rw [Real.rpow_one]; exact sub_eq_zero.mp he
  exact hne (by linarith [(Real.rpow_right_inj (by norm_num : (0:ℝ) < 2) (by norm_num)).mp he'])

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem coord_sum (i : ι) (f : Fin 3 → ℝ) :
    ∑ e : ι → Fin 3, f (e i) = (Fintype.card (ι → Fin 3) : ℝ) / 3 * ∑ k, f k := by
  let h (k : Fin 3) := Equiv.addRight (fun _ : ι => k)
  have hu (e : ι → Fin 3) : ∑ k, f (h k e i) = ∑ k, f k :=
    Equiv.sum_comp (Equiv.addLeft (e i)) f
  have he (k : Fin 3) : ∑ e, f (h k e i) = ∑ e : ι → Fin 3, f (e i) :=
    Equiv.sum_comp (h k) (fun e => f (e i))
  have hs := Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun e k => f (h k e i))
  simp only [hu, he, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
    Nat.cast_ofNat] at hs
  linarith only [hs]

variable {𝕜 : Type} [RCLike 𝕜] {X : Type} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private def trial (𝕜 : Type) [RCLike 𝕜] [NormedSpace 𝕜 X]
    (v : ι → X) (t : ℝ) (e : ι → Fin 3) : X :=
  ∑ j, ((law (e j) + t : ℝ) : 𝕜) • v j

private theorem coord_lower (𝕜 : Type) [RCLike 𝕜] [NormedSpace 𝕜 X]
    {r : ℝ} (hr : 1 ≤ r) (i : ι) (v : ι → X) :
    (Fintype.card (ι → Fin 3) : ℝ) / 3 * mass r 0 * ‖v i‖ ^ r ≤
      ∑ e, ‖trial 𝕜 v 0 e‖ ^ r := by
  let h (k : Fin 3) := Equiv.addRight (fun j : ι => if j = i then 0 else k)
  let S := trial 𝕜 v 0
  have hsum (e : ι → Fin 3) :
      ∑ k, S (h k e) = ((3 * law (e i) : ℝ) : 𝕜) • v i := by
    unfold S trial
    rw [Finset.sum_comm, Finset.sum_eq_single i]
    · rw [← Finset.sum_smul]
      have ht (k : Fin 3) : h k e i = e i := by simp [h]
      simp only [ht, add_zero, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat, RCLike.ofReal_mul, RCLike.ofReal_ofNat]
    · intro j _ hj
      have hh (k : Fin 3) : h k e j = e j + k := by simp [h, hj]
      have ht : ∑ k : Fin 3, law (e j + k) = 0 :=
        (Equiv.sum_comp (Equiv.addLeft (e j)) law).trans law_sum
      simp only [hh, add_zero, ← Finset.sum_smul, ← RCLike.ofReal_sum, ht,
        RCLike.ofReal_zero, zero_smul]
    · simp
  have hpoint (e : ι → Fin 3) :
      |law (e i) + 0| ^ r * ‖v i‖ ^ r ≤ (1/3:ℝ) * ∑ k, ‖S (h k e)‖ ^ r := by
    have hn := norm_sum_le Finset.univ (fun k => S (h k e))
    rw [hsum e, norm_smul, RCLike.norm_ofReal, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3)] at hn
    have hj := (convexOn_rpow hr).map_sum_le
      (p := fun k => ‖S (h k e)‖) (w := fun _ => (1/3:ℝ)) (t := Finset.univ)
      (by intros; norm_num) (by norm_num) (fun k _ => norm_nonneg _)
    simp only [smul_eq_mul, ← Finset.mul_sum] at hj
    rw [add_zero, ← Real.mul_rpow (abs_nonneg _) (norm_nonneg _)]
    refine (Real.rpow_le_rpow (by positivity) ?_ (by linarith : 0 ≤ r)).trans hj
    linarith only [hn]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun e _ => hpoint e)
  rw [← Finset.sum_mul, coord_sum i (fun k => |law k + 0| ^ r), ← Finset.mul_sum,
    Finset.sum_comm] at hs
  have he (k : Fin 3) : ∑ e, ‖S (h k e)‖ ^ r = ∑ e, ‖S e‖ ^ r :=
    Equiv.sum_comp (h k) (fun e => ‖S e‖ ^ r)
  simp only [he, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
    Nat.cast_ofNat] at hs
  change _ ≤ ∑ e, ‖S e‖ ^ r
  unfold mass
  linarith only [hs]

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [DecidableEq ι] [Fact (1 ≤ p)] in
private theorem choose_sets (z : ι → L 𝕜 p)
    (hd : ∀ i j, i ≠ j → ∀ᵐ x, z i x = 0 ∨ z j x = 0) :
    ∃ I : ι → Set ℝ, (∀ i, MeasurableSet (I i)) ∧ Pairwise (Disjoint on I) ∧
      ∀ i, SupportedOn (z i) (I i) := by
  let I (i : ι) := {x | z i x ≠ 0 ∧ ∀ j, i ≠ j → z j x = 0}
  refine ⟨I, ?_, ?_, ?_⟩
  · have hm (i : ι) : MeasurableSet {x | z i x = 0} :=
      (Lp.stronglyMeasurable (z i)).measurable (measurableSet_singleton 0)
    intro i
    refine (hm i).compl.inter ?_
    change MeasurableSet {x | ∀ j, i ≠ j → z j x = 0}
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => hm j
  · intro i j hij
    exact Set.disjoint_left.mpr fun _ hi hj => hj.1 (hi.2 j hij)
  · intro i
    have h : ∀ᵐ x, ∀ j, i ≠ j → z i x = 0 ∨ z j x = 0 :=
      ae_all_iff.mpr fun j => ae_all_iff.mpr (hd i j)
    filter_upwards [h] with x hx hnot
    by_contra hn
    exact hnot ⟨hn, fun j hij => (hx j hij).resolve_left hn⟩

private theorem trial_mass (hp : p ≠ 0) (hf : p ≠ ∞)
    (I : ι → Set ℝ) (hd : Pairwise (Disjoint on I))
    (v : ι → L 𝕜 p) (hs : ∀ i, SupportedOn (v i) (I i)) (t : ℝ) :
    ∑ e, ‖trial 𝕜 v t e‖ ^ p.toReal =
      (Fintype.card (ι → Fin 3) : ℝ) / 3 * mass p.toReal t * ∑ i, ‖v i‖ ^ p.toReal := by
  have ha (e : ι → Fin 3) (i : ι) :
      SupportedOn (((law (e i) + t : ℝ) : 𝕜) • v i) (I i) := by
    filter_upwards [hs i, Lp.coeFn_smul ((law (e i) + t : ℝ) : 𝕜) (v i)] with x hx he h
    rw [he, Pi.smul_apply, hx h, smul_zero]
  have hb (e : ι → Fin 3) : ‖trial 𝕜 v t e‖ ^ p.toReal =
      ∑ i, |law (e i)+t| ^ p.toReal * ‖v i‖ ^ p.toReal := by
    unfold trial
    rw [norm_finset_sum_rpow _ _ hp hf (fun i _ j _ hij => (ha e i).ae_disjoint (ha e j) (hd hij))]
    exact Finset.sum_congr rfl fun i _ => by
      rw [norm_smul, RCLike.norm_ofReal, Real.mul_rpow (abs_nonneg _) (norm_nonneg _)]
  simp only [hb]
  rw [Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [← Finset.sum_mul, coord_sum i (fun k => |law k + t| ^ p.toReal)]
    rfl

private theorem rank_ineq (hp : p ≠ 0) (hf : p ≠ ∞)
    (I : ι → Set ℝ) (hI : ∀ i, MeasurableSet (I i)) (hd : Pairwise (Disjoint on I))
    (T : L 𝕜 p →L[𝕜] L 𝕜 p) (v : ι → L 𝕜 p) (hs : ∀ i, SupportedOn (v i) (I i))
    (hk : ∑ i, T (v i) = 0) (t : ℝ) :
    mass p.toReal 0 * (∑ i, ‖restrictLp (I i) (T (v i))‖ ^ p.toReal) ≤
      ‖T‖ ^ p.toReal * mass p.toReal t * ∑ i, ‖v i‖ ^ p.toReal := by
  let C := (Fintype.card (ι → Fin 3) : ℝ) / 3
  have hC : 0 < C := div_pos (by exact_mod_cast Fintype.card_pos) (by norm_num)
  have hr : 1 ≤ p.toReal := by
    simpa using ENNReal.toReal_mono hf (Fact.out : 1 ≤ p)
  have he (e : ι → Fin 3) (i : ι) :
      trial 𝕜 (fun j => restrictLp (I i) (T (v j))) 0 e =
      restrictLp (I i) (T (trial 𝕜 v t e)) := by
    have ht : T (trial 𝕜 v t e) = ∑ j, (law (e j) : 𝕜) • T (v j) := by
      unfold trial
      rw [map_sum]
      simp only [map_add, T.map_smul, add_smul,
        Finset.sum_add_distrib, ← Finset.smul_sum, hk, smul_zero, add_zero]
    rw [ht]
    simp only [trial, map_sum, map_smul, add_zero]
  let W (i : ι) (e : ι → Fin 3) := ‖restrictLp (I i) (T (trial 𝕜 v t e))‖ ^ p.toReal
  apply le_of_mul_le_mul_left _ hC
  rw [← mul_assoc, Finset.mul_sum]
  calc
    _ ≤ ∑ i, ∑ e, W i e := Finset.sum_le_sum fun i _ => by
      simpa only [W, C, he] using coord_lower 𝕜 hr i (fun j => restrictLp (I i) (T (v j)))
    _ ≤ ∑ e, ‖T‖ ^ p.toReal * ‖trial 𝕜 v t e‖ ^ p.toReal := by
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro e _
      rw [← Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
      exact (sum_restrictLp_rpow_le I hI hd hp hf _).trans
        (Real.rpow_le_rpow (norm_nonneg _) (T.le_opNorm _) ENNReal.toReal_nonneg)
    _ = _ := by
      rw [← Finset.mul_sum, trial_mass hp hf I hd v hs t]
      unfold C
      ring

private theorem get_relation {N : ℕ} (hn : 0 < N) (T : L 𝕜 p →L[𝕜] L 𝕜 p)
    (ht : Module.finrank 𝕜 T.toLinearMap.range = N) (z : Fin (N+1) → L 𝕜 p) :
    ∃ c : Fin (N+1) → 𝕜, ∑ i, T (c i • z i) = 0 ∧ ∃ i, c i ≠ 0 := by
  let y (i : Fin (N+1)) : T.toLinearMap.range := ⟨T (z i), z i, rfl⟩
  let : FiniteDimensional 𝕜 T.toLinearMap.range := FiniteDimensional.of_finrank_pos (ht ▸ hn)
  have hl : ¬ LinearIndependent 𝕜 y := by
    intro hi
    have := hi.fintype_card_le_finrank
    rw [ht, Fintype.card_fin] at this
    omega
  obtain ⟨c, hc, hc'⟩ := Fintype.not_linearIndependent_iff.mp hl
  refine ⟨c, ?_, hc'⟩
  have ha := congrArg T.toLinearMap.range.subtype hc
  rw [map_sum, map_zero] at ha
  simpa only [map_smul, y, Submodule.subtype_apply] using ha

/-- The obstruction uses the same law at every dimension and in both scalar fields. -/
theorem rankTest (𝕜 : Type) [RCLike 𝕜] (hp : 1 < p) (hf : p < ∞) (h2 : p ≠ 2) :
    RankTest 𝕜 p := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hr : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hf.ne).mpr hp
  have hn : p.toReal ≠ 2 := by
    simpa using mt (ENNReal.toReal_eq_toReal_iff' hf.ne (by norm_num : (2:ℝ≥0∞) ≠ ∞)).mp h2
  obtain ⟨t, ht, hgap⟩ := law_gap hr hn
  let D := (mass p.toReal 0 / mass p.toReal t) ^ p.toReal⁻¹
  have hr' : 0 < p.toReal := zero_lt_one.trans hr
  have hD : 1 < D := Real.one_lt_rpow ((one_lt_div ht).mpr hgap) (inv_pos.mpr hr')
  refine ⟨D, hD, ?_⟩
  rintro N hN T hT e _ ⟨z, hz, hd, he⟩
  by_cases h : 0 < 1-e
  · obtain ⟨I, hI, hdis, hsup⟩ := choose_sets z hd
    obtain ⟨c, hc, k, hk⟩ := get_relation hN T hT z
    let v := fun i => c i • z i
    have hs (i) : SupportedOn (v i) (I i) := by
      filter_upwards [hsup i, Lp.coeFn_smul (c i) (z i)] with x hx hxe hm
      simp only [v, hxe, Pi.smul_apply, hx hm, smul_zero]
    have hv (i) : ‖v i‖ = ‖c i‖ := by rw [show v i = _ from rfl, norm_smul, hz, mul_one]
    have hl (i) : (1-e) * ‖v i‖ ≤ ‖restrictLp (I i) (T (v i))‖ := by
      have ha := (norm_restrictLp_le (I i) (T (z i) - z i)).trans (he i)
      rw [map_sub] at ha
      have hb := norm_sub_norm_le (restrictLp (I i) (z i)) (restrictLp (I i) (T (z i)))
      rw [norm_restrictLp_of_supported (hI i) (hsup i), norm_sub_rev] at hb
      rw [hv, mul_comm, show v i = c i • z i from rfl, map_smul, map_smul, norm_smul]
      exact mul_le_mul_of_nonneg_left (by linarith [hz i]) (norm_nonneg _)
    have hpos : 0 < ∑ i, ‖v i‖ ^ p.toReal :=
      Finset.sum_pos' (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
        ⟨k, Finset.mem_univ _, Real.rpow_pos_of_pos (by rw [hv]; exact norm_pos_iff.mpr hk) _⟩
    have hmass := rank_ineq hp0 hf.ne I hI hdis T v hs hc t
    have hm : mass p.toReal 0 * (1-e) ^ p.toReal ≤ ‖T‖ ^ p.toReal * mass p.toReal t := by
      apply le_of_mul_le_mul_right _ hpos
      rw [mul_assoc, Finset.mul_sum]
      refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) (ht.trans hgap).le) hmass
      intro i _
      rw [← Real.mul_rpow h.le (norm_nonneg _)]
      exact Real.rpow_le_rpow (by positivity) (hl i) hr'.le
    apply (Real.rpow_le_rpow_iff (mul_pos (zero_lt_one.trans hD) h).le (norm_nonneg _) hr').mp
    unfold D
    rw [Real.mul_rpow (by exact (zero_lt_one.trans hD).le) h.le,
      Real.rpow_inv_rpow (div_pos (ht.trans hgap) ht).le hr'.ne', div_mul_eq_mul_div]
    exact (div_le_iff₀ ht).mpr hm
  · exact (mul_nonpos_of_nonneg_of_nonpos (zero_lt_one.trans hD).le (not_lt.mp h)).trans
      (norm_nonneg _)

end RankProof
end SCSUpdate
