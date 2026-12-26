module

public import Lean_Code.Update.FixedBump

@[expose] public section

/-! A necessary balanced test for finite orders. A small positive perturbation
defeats every ordering at once. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
open SchauderTranslates.LpConstruction (norm_finset_sum_rpow)
namespace SCSUpdate.Fixed
variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

lemma balanced {Λ : Set ℝ} {K n : ℕ} {v : L ℝ p} (h : FiniteOrder v Λ K)
    (s : Finset ℝ) (hs : (s : Set ℝ) ⊆ Λ) (hn : s.card = 2*n) :
    ∃ A B : Finset ℝ, A ⊆ s ∧ B ⊆ s ∧ A.card = n ∧ B.card = n ∧
      ‖∑ x ∈ A, shift x v‖ ≤ (K:ℝ) * ‖(∑ x ∈ A, shift x v) - ∑ x ∈ B, shift x v‖ := by
  obtain ⟨σ, hσ⟩ := h s hs
  let e : Fin s.card ↪ ℝ := σ.toEmbedding.trans (Function.Embedding.subtype _)
  let A := Finset.univ.filter (fun i : Fin s.card => i.val < n)
  let B := Finset.univ.filter (fun i : Fin s.card => ¬ i.val < n)
  have hc : A.card = n := by unfold A; rw [Fin.card_filter_val_lt]; omega
  have hc' : B.card = n := by
    have hab : A.card + B.card = s.card := by
      unfold A B
      rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
    omega
  have sub (T : Finset (Fin s.card)) : T.map e ⊆ s := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hx
    exact (σ i).property
  refine ⟨A.map e, B.map e, sub _, sub _, by rwa [Finset.card_map], by rwa [Finset.card_map], ?_⟩
  let c := fun i : Fin s.card => if i.val < n then (1:ℝ) else -1
  have hpre : (∑ i, if i.val < n then c i • translateClass (σ i).val v else 0) =
      ∑ i ∈ A, shift (e i) v := by
    unfold A
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : i.val < n <;> simp only [c, h, ite_true, ite_false, one_smul]; rfl
  have hfull : (∑ i, c i • translateClass (σ i).val v) =
      (∑ i ∈ A, shift (e i) v) - ∑ i ∈ B, shift (e i) v := by
    unfold A B
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    rw [← Finset.sum_ite]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : i.val < n <;> simp only [c, h, ite_true, ite_false, one_smul, neg_smul] <;> rfl
  rw [Finset.sum_map, Finset.sum_map, ← hfull, ← hpre]
  exact hσ c n

lemma near_pair {X : Type} [PseudoMetricSpace X] {Λ : Set ℝ}
    (hi : Λ.Infinite) (f : ℝ → X) (h : TotallyBounded (f '' Λ)) {e : ℝ} (he : 0 < e) :
    ∃ s : Finset ℝ, (s : Set ℝ) ⊆ Λ ∧ s.card = 2 ∧ ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) < e := by
  classical
  obtain ⟨C, hC, hc⟩ := Metric.totallyBounded_iff.mp h (e/2) (half_pos he)
  have ht (x : ℝ) (hx : x ∈ Λ) : ∃ c ∈ C, dist (f x) c < e/2 := by
    obtain ⟨i, hi, hh⟩ := mem_iUnion₂.mp (hc ⟨x, hx, rfl⟩)
    exact ⟨i, hi, hh⟩
  let : Nonempty X := ⟨f 0⟩
  choose! g hg hd using ht
  obtain ⟨x, hx, y, hy, hxy, heq⟩ := hi.exists_ne_map_eq_of_mapsTo (f := g) (fun u hu => hg u hu) hC
  refine ⟨{x,y}, by simp [Set.insert_subset_iff, hx,hy], Finset.card_pair hxy, ?_⟩
  have d : dist (f x) (f y) < e := by
    have dx := hd x hx
    rw [heq] at dx
    exact (dist_triangle_right _ _ (g y)).trans_lt (by linarith [hd y hy])
  simp only [Finset.mem_insert, Finset.mem_singleton]
  intro a ha b hb
  rcases ha with ha|ha <;> rcases hb with hb|hb <;> subst a <;> subst b
  · simpa only [dist_self] using he
  · exact d
  · rwa [dist_comm]
  · simpa only [dist_self] using he

lemma zero_of_bounded {Λ : Set ℝ} (hi : Λ.Infinite) (hb : Bornology.IsBounded Λ)
    (hf : p < ∞) {v : L ℝ p} {K : ℕ} (h : FiniteOrder v Λ K) : v = 0 := by
  by_contra hv
  have hv' := norm_pos_iff.mpr hv
  let f := fun a : ℝ => shift a v
  have hcont : Continuous f := ShowcaseProofs.continuous_translate hf.ne v
  have htb : TotallyBounded (f '' Λ) :=
    (hb.isCompact_closure.image hcont).totallyBounded.subset (Set.image_mono subset_closure)
  obtain ⟨s, hs, hc, hsmall⟩ := near_pair hi f htb (show 0 < ‖v‖ / ((K:ℝ)+1) by positivity)
  obtain ⟨A,B,hA,hB,ha,hb,hc'⟩ := balanced h s hs (n := 1) hc
  obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp ha
  obtain ⟨y,rfl⟩ := Finset.card_eq_one.mp hb
  simp only [Finset.sum_singleton, shift_norm] at hc'
  have hu := hsmall x (hA (by simp)) y (hB (by simp))
  rw [dist_eq_norm, lt_div_iff₀ (by positivity)] at hu
  change ‖shift x v - shift y v‖ * _ < _ at hu
  nlinarith [norm_nonneg (shift x v - shift y v)]

end SCSUpdate.Fixed
