module

public import Lean_Code.Update.FixedEstimate

@[expose] public section

/-! Any unbounded family contains long separated finite subsets. An almost
invariant perturbation forces balanced sums outside the closed tests. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
open SchauderTranslates.LpConstruction (norm_finset_sum_rpow)
namespace SCSUpdate.Fixed
variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

lemma separated_set {Λ : Set ℝ} (hb : ¬ Bornology.IsBounded Λ) {R : ℝ} (hR : 0 ≤ R) (n : ℕ) :
    ∃ s : Finset ℝ, (s : Set ℝ) ⊆ Λ ∧ s.card = n ∧
      ∀ a ∈ s, ∀ b ∈ s, a ≠ b → 2*R < |a-b| := by
  classical
  induction n with
  | zero => exact ⟨∅, by simp⟩
  | succ n ih =>
    obtain ⟨s, hs, hc, h⟩ := ih
    obtain ⟨M, hM⟩ := s.finite_toSet.isBounded.exists_norm_le
    rw [isBounded_iff_forall_norm_le] at hb
    push Not at hb
    obtain ⟨a, ha, hag⟩ := hb (M + 2*R)
    have hsep (x : ℝ) (hx : x ∈ s) : 2*R < |a-x| := by
      have hh := norm_sub_norm_le a x
      rw [Real.norm_eq_abs (a-x)] at hh
      linarith [hM x hx]
    have hn : a ∉ s := by
      intro hx
      linarith [hM a hx]
    refine ⟨insert a s, ?_, by rw [Finset.card_insert_of_notMem hn, hc], ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ha
      · exact hs hx
    · intro x hx y hy hne
      rcases Finset.mem_insert.mp hx with hxa | hx <;>
        rcases Finset.mem_insert.mp hy with hya | hy
      · exact (hne (hxa.trans hya.symm)).elim
      · rw [hxa]; exact hsep _ hy
      · rw [hya, abs_sub_comm]; exact hsep _ hx
      · exact h x hx y hy hne

lemma sum_disjoint {R : ℝ} {u : L ℝ p} (hf : p < ∞) (hu : ∀ᵐ x, R < |x| → u x = 0)
    (s : Finset ℝ) (hs : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → 2*R < |a-b|) :
    ‖∑ x ∈ s, shift x u‖ = (s.card : ℝ) ^ (1 / p.toReal) * ‖u‖ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hr := ENNReal.toReal_pos hp0 hf.ne
  have dis (a : ℝ) (ha : a ∈ s) (b : ℝ) (hb : b ∈ s) (hne : a ≠ b) :
      ∀ᵐ x, shift a u x = 0 ∨ shift b u x = 0 := by
    filter_upwards [shift_ae a u, shift_ae b u,
      (measurePreserving_sub_right volume a).quasiMeasurePreserving.ae hu,
      (measurePreserving_sub_right volume b).quasiMeasurePreserving.ae hu] with x hx hy h₁ h₂
    rw [hx, hy]
    by_cases h : R < |x-a|
    · exact Or.inl (h₁ h)
    · apply Or.inr
      apply h₂
      change R < |x-b|
      apply lt_of_not_ge
      intro h'
      have htri := abs_sub_le a x b
      rw [abs_sub_comm a x] at htri
      linarith [hs a ha b hb hne]
  have h := norm_finset_sum_rpow s (fun a => shift a u) hp0 hf.ne dis
  simp only [shift_norm, Finset.sum_const, nsmul_eq_mul] at h
  rw [← Real.rpow_rpow_inv (norm_nonneg (∑ x ∈ s, shift x u)) hr.ne', h,
    Real.mul_rpow (by positivity) (by positivity), Real.rpow_rpow_inv (norm_nonneg _) hr.ne',
    one_div]

omit [Fact (1 ≤ p)] in
lemma large_card (hp : 1 < p) (hf : p < ∞) (M : ℝ) {η : ℝ} (he : 0 < η) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) ^ (1/p.toReal) * M ≤ n*η := by
  have hr : 1 < p.toReal := by simpa using (ENNReal.toReal_lt_toReal (by simp) hf.ne).mpr hp
  have hx : 0 < 1 - 1/p.toReal := sub_pos.mpr
    (by simpa using one_div_lt_one_div_of_lt zero_lt_one hr)
  obtain ⟨n, hn, hn'⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (((tendsto_rpow_atTop hx).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (M / η)))).exists
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
  change M / η ≤ (n : ℝ) ^ (1 - 1/p.toReal) at hn'
  rw [Real.rpow_sub hnr, Real.rpow_one, div_le_div_iff₀ he (by positivity)] at hn'
  exact ⟨n, hn, by rwa [mul_comm _ M]⟩

lemma defeats {Λ : Set ℝ} (hb : ¬ Bornology.IsBounded Λ)
    (hp : 1 < p) (hf : p < ∞) (v : L ℝ p) {δ : ℝ} (hd : 0 < δ) (K : ℕ) :
    ∃ w : L ℝ p, ‖w‖ = δ ∧ (∀ᵐ x, 0 ≤ w x) ∧ ¬ FiniteOrder (v+w) Λ K := by
  let η := δ / (8 * ((K : ℝ) + 1))
  have he : 0 < η := by unfold η; positivity
  have hη : η * (8 * ((K : ℝ) + 1)) = δ := div_mul_cancel₀ _ (by positivity)
  obtain ⟨R,u,hR,hu,hclose,hbound⟩ := compact_approx hf v (half_pos he)
  obtain ⟨n,hn,hsum⟩ := large_card hp hf ‖v‖ he
  obtain ⟨s,hs,hc,hsep⟩ := separated_set hb hR (2*n)
  obtain ⟨w, hw, hwpos, edit⟩ := bump hf hd (half_pos he) s
  refine ⟨w, hw, hwpos, ?_⟩
  intro ht
  obtain ⟨A,B,hA,hB,hac,hbc,hAB⟩ := balanced ht s hs hc
  let X (T : Finset ℝ) := ∑ x ∈ T, shift x (v+w)
  have approx (T : Finset ℝ) (hT : T ⊆ s) (hcT : T.card = n) :
      ‖X T - (n : ℝ) • w‖ ≤ 2 * n * η := by
    have hu' : ‖∑ x ∈ T, shift x u‖ ≤ n * η := by
      rw [sum_disjoint hf hu T (fun x hx y hy => hsep x (hT hx) y (hT hy)), hcT]
      exact (mul_le_mul_of_nonneg_left hbound (by positivity)).trans hsum
    let d (a : ℝ) := shift a (v+w) - w - shift a u
    have hd' (a) (ha : a ∈ T) : ‖d a‖ ≤ η := by
      have eq : d a = shift a (v-u) + (shift a w - w) := by
        unfold d
        rw [map_add, map_sub]; abel
      rw [eq]
      exact (norm_add_le _ _).trans (by rw [shift_norm]; linarith [edit a (hT ha)])
    have ed : ‖∑ x ∈ T, d x‖ ≤ n * η := by
      simpa only [Finset.sum_const, hcT, nsmul_eq_mul] using
        norm_sum_le_of_le T (n := fun _ => η) hd'
    have eq : X T - (n:ℝ) • w = (∑ x ∈ T, d x) + ∑ x ∈ T, shift x u := by
      simp only [X,d,Finset.sum_sub_distrib, Finset.sum_const, hcT, Nat.cast_smul_eq_nsmul]
      abel
    rw [eq]
    exact (norm_add_le _ _).trans (by linarith)
  have ea := approx A hA hac
  have eb := approx B hB hbc
  have pre : n*δ ≤ ‖X A‖ + 2*n*η := by
    have hu := norm_le_norm_add_norm_sub (X A) ((n:ℝ) • w)
    rw [norm_smul, Real.norm_of_nonneg (by positivity), hw] at hu
    linarith
  have full : ‖X A - X B‖ ≤ 4*n*η :=
    (norm_sub_le_norm_sub_add_norm_sub _ ((n:ℝ) • w) _).trans
      (by rw [norm_sub_rev _ (X B)]; linarith)
  have less : ‖X A‖ ≤ (K:ℝ) * (4*n*η) := hAB.trans (mul_le_mul_of_nonneg_left full (by positivity))
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hkn : 0 ≤ (K:ℝ)*n*η := by positivity
  rw [← hη] at pre
  nlinarith [mul_pos hn' he]

end SCSUpdate.Fixed
