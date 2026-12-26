module

public import Lean_Code.ShowcaseProofs.C.Transport
public import Lean_Code.Basis.Perturbation

@[expose] public section

/-! # The limiting generator and assembly of the two scalar-field witnesses -/

noncomputable section

open Filter MeasureTheory StructuredBases
open scoped BigOperators ENNReal Topology

namespace ShowcaseProofs

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- With `η t` bounding the edit from `V t` to `V (t + 1)`, the
limiting generator and each translated column satisfy the corresponding tail bound. -/
theorem exists_limit_of_summable_edits
    (V : ℕ → LebesgueLp ℝ p) (η : ℕ → ℝ)
    (hs : Summable η) (hedit : ∀ t, ‖V (t + 1) - V t‖ ≤ η t)
    (birth : ℕ → ℕ) (lam : ℕ → ℝ) (b : ℕ → LebesgueLp ℂ p)
    (hb : ∀ n, b n = complexifyLp p volume (translate (lam n) (V (birth n)))) :
    ∃ G : LebesgueLp ℝ p, Tendsto V atTop (𝓝 G) ∧
      (∀ t, ‖G - V t‖ ≤ ∑' j, η (t + j)) ∧
      (∀ n, ‖complexifyLp p volume (translate (lam n) G) - b n‖ ≤
        ∑' j, η (birth n + j)) := by
  have hdist (t : ℕ) : dist (V t) (V (t + 1)) ≤ η t := by
    rw [dist_comm, dist_eq_norm]
    exact hedit t
  obtain ⟨G, hG⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_dist_le_of_summable η hdist hs)
  have htail (t : ℕ) : ‖G - V t‖ ≤ ∑' j, η (t + j) := by
    rw [← dist_eq_norm, dist_comm]
    exact dist_le_tsum_of_dist_le_of_tendsto η hdist hs hG t
  refine ⟨G, hG, htail, fun n => ?_⟩
  rw [hb n, ← map_sub, ← translate_sub, norm_complexifyLp, norm_translate]
  exact htail (birth n)

/-- Each edit contributes its size once for every index born before the edit.
Here `earlier t` consists of the indices born by the time of `V t`. -/
theorem summable_birth_errors
    (birth : ℕ → ℕ) (earlier : ℕ → Finset ℕ)
    (hearlier : ∀ t n, n ∈ earlier t ↔ birth n ≤ t)
    (η error : ℕ → ℝ) (hη : ∀ t, 0 ≤ η t)
    (hcount : Summable fun t => (earlier t).card * η t)
    (herr0 : ∀ n, 0 ≤ error n) (herr : ∀ n, error n ≤ ∑' j, η (birth n + j)) :
    Summable error ∧ (∑' n, error n) ≤ ∑' t, (earlier t).card * η t := by
  let contribution (t n : ℕ) : ℝ := if birth n ≤ t then η t else 0
  have hnonneg (t n : ℕ) : 0 ≤ contribution t n := by
    by_cases h : birth n ≤ t <;> simp [contribution, h, hη]
  have hsupport (t n : ℕ) (hn : n ∉ earlier t) : contribution t n = 0 := by
    exact ite_eq_right (fun h => hn ((hearlier t n).mpr h))
  have hrow (t : ℕ) : (∑' n, contribution t n) = (earlier t).card * η t := by
    rw [tsum_eq_sum (hsupport t)]
    calc
      (∑ n ∈ earlier t, contribution t n) = ∑ _n ∈ earlier t, η t :=
        Finset.sum_congr rfl fun n hn => ite_eq_left ((hearlier t n).mp hn)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hprod : Summable (Function.uncurry contribution) := by
    refine (summable_prod_of_nonneg (fun t => hnonneg t.1 t.2)).2 ⟨?_, ?_⟩
    · exact fun t => summable_of_ne_finset_zero (hsupport t)
    · simpa only [Function.uncurry_apply_pair, hrow] using hcount
  have htail (n : ℕ) : (∑' t, contribution t n) = ∑' j, η (birth n + j) := by
    have hcol : Summable fun t => contribution t n := hprod.prod_symm.prod_factor n
    have hzero : ∑ i ∈ Finset.range (birth n), contribution i n = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      exact ite_eq_right (Nat.not_le_of_lt (Finset.mem_range.mp hi))
    have hshift (j : ℕ) : contribution (j + birth n) n = η (birth n + j) := by
      simp [contribution, Nat.add_comm]
    simpa only [hzero, zero_add, hshift] using (hcol.sum_add_tsum_nat_add (birth n)).symm
  have hcolsum : Summable fun n => ∑' t, contribution t n := hprod.prod_symm.prod
  have hdom (n : ℕ) : error n ≤ ∑' t, contribution t n := (herr n).trans_eq (htail n).symm
  have hs := hcolsum.of_nonneg_of_le herr0 hdom
  refine ⟨hs, (hs.tsum_le_tsum hdom hcolsum).trans_eq ?_⟩
  rw [hprod.tsum_comm]
  simp only [hrow]

/-- A bound on the total vector error yields a coordinate-weighted bound when the
reference vectors have norm at least one half and the prefix projections have norm at most `K`. -/
theorem weighted_birth_errors {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (b : SchauderBasis 𝕜 X) (v : ℕ → X)
    {K κ : ℝ} (hK : ∀ N, ‖b.proj N‖ ≤ K) (hlower : ∀ n, 1 / 2 ≤ ‖b n‖)
    (hs : Summable fun n => ‖v n - b n‖) (hκ : (∑' n, ‖v n - b n‖) ≤ κ) :
    Summable (fun n => ‖b.coord n‖ * ‖v n - b n‖) ∧
      (∑' n, ‖b.coord n‖ * ‖v n - b n‖) ≤ 4 * K * κ := by
  have hcoord (n : ℕ) : ‖b.coord n‖ ≤ 4 * K :=
    (norm_coord_le b (by norm_num) hlower hK n).trans_eq (by ring)
  have hbound (n : ℕ) : ‖b.coord n‖ * ‖v n - b n‖ ≤ (4 * K) * ‖v n - b n‖ :=
    mul_le_mul_of_nonneg_right (hcoord n) (norm_nonneg _)
  have hmajor := hs.mul_left (4 * K)
  have hweighted := hmajor.of_nonneg_of_le (fun _ => by positivity) hbound
  refine ⟨hweighted, (hweighted.tsum_le_tsum hbound hmajor).trans ?_⟩
  have hK0 := (norm_nonneg _).trans (hK 0)
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hκ (by positivity)

/-- A quasi-greedy reference basis with a sufficiently small coordinate-weighted
distance to the final translates gives both scalar-field witnesses. -/
theorem quasiGreedy_translate_basis_of_perturbation
    (G : LebesgueLp ℝ p) (lam : ℕ → ℝ)
    (b : SchauderBasis ℂ (LebesgueLp ℂ p)) (hb : IsQuasiGreedy b)
    (hs : Summable fun n =>
      ‖b.coord n‖ * ‖complexifyLp p volume (translate (lam n) G) - b n‖)
    (hlt : (∑' n, ‖b.coord n‖ * ‖complexifyLp p volume (translate (lam n) G) - b n‖) < 1) :
    ∃ (g : ℝ → ℝ) (lam : ℕ → ℝ), MemLp g p ∧
      (∃ r : SchauderBasis ℝ (LebesgueLp ℝ p), IsTranslateBasis r g lam ∧ IsQuasiGreedy r) ∧
      (∃ c : SchauderBasis ℂ (LebesgueLp ℂ p),
        IsTranslateBasis c (fun x => (g x : ℂ)) lam ∧ IsQuasiGreedy c) := by
  let w := fun n => translate (lam n) G
  obtain ⟨U, hU, _, _⟩ :=
    exists_automorphism_of_summable_perturbation b (fun n => complexifyLp p volume (w n)) hs hlt
  let c := transport b U
  have hw : ∀ n, complexifyLp p volume (w n) = c n := fun n => (hU n).symm
  have hc : IsQuasiGreedy c := isQuasiGreedy_transport b U hb
  obtain ⟨g, _, hg, htranslate⟩ := exists_common_translate_representative G
  refine ⟨g, lam, hg, ⟨realBasis c w hw, fun n => (htranslate (lam n)).1,
    isQuasiGreedy_realBasis c w hw hc⟩, ⟨c, fun n => ?_, hc⟩⟩
  rw [← hw n]
  exact (htranslate (lam n)).2

/-- A geometric budget for the edits gives the final translate bases once the one
chronological reference basis satisfies the prefix, lower norm and greedy bounds. -/
theorem quasiGreedy_translate_basis_of_summable_edits
    (V : ℕ → LebesgueLp ℝ p) (η : ℕ → ℝ)
    (hedit : ∀ t, ‖V (t + 1) - V t‖ ≤ η t)
    (birth : ℕ → ℕ) (earlier : ℕ → Finset ℕ)
    (hstart : birth 0 = 0) (hearlier : ∀ t n, n ∈ earlier t ↔ birth n ≤ t)
    (lam : ℕ → ℝ) (b : SchauderBasis ℂ (LebesgueLp ℂ p)) (hb : IsQuasiGreedy b)
    (hborn : ∀ n, b n = complexifyLp p volume (translate (lam n) (V (birth n))))
    {K κ : ℝ} (hK : ∀ N, ‖b.proj N‖ ≤ K) (hlower : ∀ n, 1 / 2 ≤ ‖b n‖)
    (hbudget : ∀ t, (earlier t).card * η t ≤ κ * (1 / 2 : ℝ) ^ (t + 1))
    (hκ : 4 * K * κ < 1) :
    ∃ (g : ℝ → ℝ) (lam : ℕ → ℝ), MemLp g p ∧
      (∃ r : SchauderBasis ℝ (LebesgueLp ℝ p), IsTranslateBasis r g lam ∧ IsQuasiGreedy r) ∧
      (∃ c : SchauderBasis ℂ (LebesgueLp ℂ p),
        IsTranslateBasis c (fun x => (g x : ℂ)) lam ∧ IsQuasiGreedy c) := by
  have hη (t : ℕ) : 0 ≤ η t := (norm_nonneg _).trans (hedit t)
  have hcard (t : ℕ) : (1 : ℝ) ≤ (earlier t).card := by
    have hzero : 0 ∈ earlier t := (hearlier t 0).mpr (by simp [hstart])
    exact_mod_cast Finset.card_pos.mpr ⟨0, hzero⟩
  have hgeom (t : ℕ) : κ * (1 / 2 : ℝ) ^ (t + 1) = (κ / 2) * (1 / 2) ^ t := by
    rw [pow_succ]
    ring
  have hgeosum : Summable (fun t : ℕ => κ * (1 / 2 : ℝ) ^ (t + 1)) := by
    simpa only [hgeom] using summable_geometric_two.mul_left (κ / 2)
  have hcounts : Summable fun t => (earlier t).card * η t :=
    hgeosum.of_nonneg_of_le (fun t => mul_nonneg (Nat.cast_nonneg _) (hη t)) hbudget
  have hs : Summable η := hcounts.of_nonneg_of_le hη fun t => by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hcard t) (hη t)
  have htot : (∑' t, (earlier t).card * η t) ≤ κ := by
    calc
      (∑' t, (earlier t).card * η t) ≤ ∑' t, κ * (1 / 2 : ℝ) ^ (t + 1) :=
        hcounts.tsum_le_tsum hbudget hgeosum
      _ = κ := by
        simp only [hgeom, tsum_mul_left, tsum_geometric_two]
        ring
  obtain ⟨G, _, _, htail⟩ := exists_limit_of_summable_edits V η hs hedit birth lam b hborn
  let v := fun n => complexifyLp p volume (translate (lam n) G)
  obtain ⟨herrsum, herrtot⟩ := summable_birth_errors birth earlier hearlier η
    (fun n => ‖v n - b n‖) hη hcounts (fun _ => norm_nonneg _) htail
  obtain ⟨hweighted, hweightbound⟩ :=
    weighted_birth_errors b v hK hlower herrsum (herrtot.trans htot)
  exact quasiGreedy_translate_basis_of_perturbation G lam b hb hweighted (hweightbound.trans_lt hκ)

end ShowcaseProofs
