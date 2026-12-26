module

public import Lean_Code.ShowcaseProofs.A.LocalMass

@[expose] public section

/-! Estimates for finite greedy coefficients of a uniformly separated translate basis. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal Function

namespace ShowcaseProofs

section Maximum

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

theorem maxCoeff_bound (b : SchauderBasis 𝕜 X) (Q c : ℝ) (hc : 0 < c)
    (hgreedy : ∀ x A, IsGreedySet b x A → ‖GeneralSchauderBasis.proj b A x‖ ≤ Q * ‖x‖)
    (hnorm : ∀ n, ‖b n‖ = c) (s : Finset ℕ) (a : ℕ → 𝕜) (j : ℕ) (hj : j ∈ s) :
    ‖a j‖ ≤ (Q / c) * ‖∑ i ∈ s, a i • b i‖ := by
  let x := ∑ i ∈ s, a i • b i
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image s (fun i => ‖a i‖) ⟨j, hj⟩
  have hs : IsGreedySet b x {k} := by
    intro i hi l _
    have hik : i = k := Finset.mem_singleton.mp hi
    subst i
    simp only [x, coord_finset_sum, ite_eq_left hk]
    split_ifs with hl
    · exact hmax _ hl
    · simp
  have hb := hgreedy x {k} hs
  rw [GeneralSchauderBasis.proj_apply, Finset.sum_singleton, norm_smul, hnorm,
    show b.coord k x = a k by simp only [x, coord_finset_sum, ite_eq_left hk]] at hb
  exact (hmax _ hj).trans (by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    exact hb)

end Maximum

section Signs

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

def signed (a : Bool) (v : X) : X := if a then v else -v

private theorem signed_not (a : Bool) (v : X) : signed (!a) v = -signed a v := by
  cases a <;> simp [signed]

private theorem norm_signed (a : Bool) (v : X) : ‖signed a v‖ = ‖v‖ := by
  cases a <;> simp [signed]

private def flipExcept (i : ι) (e : ι → Bool) (j : ι) : Bool :=
  if j = i then e j else !(e j)

omit [Fintype ι] in
private theorem flipExcept_involutive (i : ι) :
    Function.Involutive (flipExcept i) := by
  intro e
  funext j
  by_cases h : j = i <;> simp [flipExcept, h]

/-- Pair each sign pattern with the pattern that keeps one sign and reverses all the others. -/
private theorem rpow_le_sign_sum (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 X] {r : ℝ} (hr : 1 ≤ r) (v : ι → X) (i : ι) :
    (Fintype.card (ι → Bool) : ℝ) * ‖v i‖ ^ r ≤
      ∑ e : ι → Bool, ‖∑ j, signed (e j) (v j)‖ ^ r := by
  classical
  let S (e : ι → Bool) := ∑ j, signed (e j) (v j)
  let flip := (flipExcept_involutive i).toPerm (flipExcept i)
  have hpair (e : ι → Bool) : S e + S (flip e) = (2 : ℕ) • signed (e i) (v i) := by
    rw [← Finset.sum_add_distrib]
    rw [Finset.sum_eq_single i]
    · simp [flip, flipExcept, two_nsmul]
    · intro j _ hj
      change signed (e j) (v j) + signed (flipExcept i e j) (v j) = 0
      simp [flipExcept, hj, signed_not]
    · simp
  have hpoint (e : ι → Bool) :
      ‖v i‖ ^ r ≤ (‖S e‖ ^ r + ‖S (flip e)‖ ^ r) / 2 := by
    have hn := norm_add_le (S e) (S (flip e))
    rw [hpair e, RCLike.norm_nsmul 𝕜, norm_signed] at hn
    norm_num at hn
    have hv : ‖v i‖ ≤ (1 / 2 : ℝ) * ‖S e‖ + (1 / 2 : ℝ) * ‖S (flip e)‖ := by
      linarith
    have hconv := (convexOn_rpow hr).2
      (show ‖S e‖ ∈ Ici 0 from norm_nonneg _)
      (show ‖S (flip e)‖ ∈ Ici 0 from norm_nonneg _)
      (show 0 ≤ (1 / 2 : ℝ) by norm_num) (show 0 ≤ (1 / 2 : ℝ) by norm_num)
      (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
    change ((1 / 2 : ℝ) * ‖S e‖ + (1 / 2 : ℝ) * ‖S (flip e)‖) ^ r ≤
      (1 / 2 : ℝ) * ‖S e‖ ^ r + (1 / 2 : ℝ) * ‖S (flip e)‖ ^ r at hconv
    have := (Real.rpow_le_rpow (norm_nonneg _) hv (by linarith)).trans hconv
    linarith
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (ι → Bool)))
    (fun e _ => hpoint e)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.sum_div, Finset.sum_add_distrib, Equiv.sum_comp flip (fun e => ‖S e‖ ^ r)] at hsum
  change _ ≤ ∑ e, ‖S e‖ ^ r
  linarith only [hsum]

end Signs

section Mass

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem disjointMass_le_sign_sum (hp0 : p ≠ 0) (hpf : p ≠ ∞)
    (I : ι → Set ℝ) (hI : ∀ i, MeasurableSet (I i)) (hdis : Pairwise (Disjoint on I))
    (v : ι → LebesgueLp 𝕜 p) :
    (Fintype.card (ι → Bool) : ℝ) * (∑ i, ‖restrictLp (I i) (v i)‖ ^ p.toReal) ≤
      ∑ e : ι → Bool, ‖∑ j, signed (e j) (v j)‖ ^ p.toReal := by
  have hp : 1 ≤ p.toReal := by
    simpa using ENNReal.toReal_mono hpf (Fact.out : 1 ≤ p)
  rw [Finset.mul_sum]
  apply le_trans (Finset.sum_le_sum fun i _ => rpow_le_sign_sum 𝕜 hp
    (fun j => restrictLp (I i) (v j)) i)
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro e _
  have he (i : ι) :
      (∑ j, signed (e j) (restrictLp (I i) (v j))) =
      restrictLp (I i) (∑ j, signed (e j) (v j)) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    cases e j <;> simp [signed]
  simpa only [he] using sum_restrictLp_rpow_le I hI hdis hp0 hpf (∑ j, signed (e j) (v j))

end Mass


section Phases

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Uniform lower estimate for finite sums whose coefficient magnitudes are one. -/
theorem constantModulus_lower (hp0 : p ≠ 0) (hpf : p ≠ ∞)
    (g : LebesgueLp 𝕜 p) (lam : ℕ → ℝ) (b : SchauderBasis 𝕜 (LebesgueLp 𝕜 p))
    (ht : IsTranslateBasis b g lam) (Q : ℝ)
    (hgreedy : ∀ x A, IsGreedySet b x A → ‖GeneralSchauderBasis.proj b A x‖ ≤ Q * ‖x‖)
    {δ : ℝ} (hsep : ∀ i j, i ≠ j → δ ≤ |lam i - lam j|) (a : ℝ)
    (s : Finset ℕ) (θ : ℕ → 𝕜) (hθ : ∀ i ∈ s, ‖θ i‖ = 1) :
    (s.card : ℝ) * ‖restrictLp (Ico a (a + δ / 2)) g‖ ^ p.toReal ≤
      ((2 * Q + 1) * ‖∑ i ∈ s, θ i • b i‖) ^ p.toReal := by
  classical
  let J := Ico a (a + δ / 2)
  let I (i : s) : Set ℝ := (fun x : ℝ => x - lam i) ⁻¹' J
  let v (i : ℕ) := θ i • b i
  let z := ∑ i ∈ s, v i
  have hdis : Pairwise (Disjoint on I) := by
    intro i j hij
    have hij' : (i : ℕ) ≠ j := fun h => hij (Subtype.ext h)
    exact (by
      simpa only [I, J, preimage_sub_Ico, add_right_comm] using
        (disjoint_shifted_intervals lam hsep a hij' : Disjoint
          (Ico (a + lam i) (a + lam i + δ / 2))
          (Ico (a + lam j) (a + lam j + δ / 2))))
  have hmass (i : s) : ‖restrictLp (I i) (v i)‖ = ‖restrictLp J g‖ := by
    change ‖restrictLp (I i) (θ i • b i)‖ = _
    rw [map_smul, norm_smul, hθ i i.property, one_mul, isTranslateBasis_iff.mp ht i]
    exact norm_restrictLp_translate _ _ measurableSet_Ico _
  have hlocal := disjointMass_le_sign_sum hp0 hpf I
    (fun i => (measurable_id.sub_const (lam i)) measurableSet_Ico) hdis (fun i => v i)
  simp only [hmass, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_coe] at hlocal
  have hsign (e : s → Bool) : ‖∑ i : s, signed (e i) (v i)‖ ≤ (2 * Q + 1) * ‖z‖ := by
    let mask (i : ℕ) := if h : i ∈ s then e ⟨i, h⟩ else false
    let B := s.filter (fun i => mask i = true)
    have hB : B ⊆ s := Finset.filter_subset _ _
    have hzg : IsGreedySet b z B := by
      intro i hi j _
      simp only [z, v, coord_finset_sum, ite_eq_left (hB hi), hθ i (hB hi)]
      split_ifs with hj
      · rw [hθ j hj]
      · simp
    have hproj : GeneralSchauderBasis.proj b B z = ∑ i ∈ B, v i := by
      rw [GeneralSchauderBasis.proj_apply]
      apply Finset.sum_congr rfl
      intro i hi
      simp only [z, v, coord_finset_sum, ite_eq_left (hB hi)]
    have hrepr : (∑ i : s, signed (e i) (v i)) =
        (2 : 𝕜) • GeneralSchauderBasis.proj b B z - z := by
      calc
        _ = ∑ i ∈ s, signed (mask i) (v i) := by
          rw [Finset.univ_eq_attach, ← Finset.sum_attach s (fun i => signed (mask i) (v i))]
          apply Finset.sum_congr rfl
          intro i _
          simp [mask, i.property]
        _ = ∑ i ∈ s, ((if mask i = true then (2 : 𝕜) • v i else 0) - v i) := by
          apply Finset.sum_congr rfl
          intro i _
          cases mask i <;> simp [signed, two_smul]
        _ = _ := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_filter, hproj, Finset.smul_sum]
    rw [hrepr]
    calc
      _ ≤ ‖(2 : 𝕜) • GeneralSchauderBasis.proj b B z‖ + ‖z‖ := norm_sub_le _ _
      _ ≤ (2 * Q + 1) * ‖z‖ := by
        rw [norm_smul, RCLike.norm_two, add_mul, one_mul, mul_assoc]
        exact add_le_add (mul_le_mul_of_nonneg_left (hgreedy z B hzg) (by norm_num)) le_rfl
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (s → Bool)))
    (fun e _ => Real.rpow_le_rpow (norm_nonneg _) (hsign e) (show 0 ≤ p.toReal from ENNReal.toReal_nonneg))
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hcard : 0 < (Fintype.card (s → Bool) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := s → Bool)
  exact (mul_le_mul_iff_of_pos_left hcard).mp (hlocal.trans hsum)

end Phases


section Threshold

open Finset

private theorem norm_weighted_sum_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (y : ℕ → X) (w : ℕ → ℝ) (n : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hprev : ∀ m ≤ n + 1, ‖∑ i ∈ range m, y i‖ ≤ B)
    (hstep : ∀ i < n, w i ≤ w (i + 1)) (hw0 : 0 ≤ w 0) (hwn : w n = 1) :
    ‖∑ i ∈ range (n + 1), w i • y i‖ ≤ 2 * B := by
  rw [sum_range_by_parts, Nat.add_sub_cancel, hwn, one_smul]
  apply (norm_sub_le _ _).trans
  have hd : ‖∑ i ∈ range n, (w (i + 1) - w i) • ∑ j ∈ range (i + 1), y j‖ ≤ B := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ i ∈ range n, (w (i + 1) - w i) * B := by
        apply sum_le_sum
        intro i hi
        have h := mem_range.mp hi
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hstep i h))]
        exact mul_le_mul_of_nonneg_left (hprev _ (by omega)) (sub_nonneg.mpr (hstep i h))
      _ = (w n - w 0) * B := by rw [← sum_mul, sum_range_sub]
      _ ≤ B := by
        calc
          _ ≤ 1 * B := mul_le_mul_of_nonneg_right (by linarith) hB
          _ = B := one_mul B
  linarith [hprev (n + 1) le_rfl]

private theorem exists_antitone_coeffOrder {𝕜 : Type*} [Norm 𝕜] (s : Finset ℕ) (a : ℕ → 𝕜) :
    ∃ idx : ℕ → ℕ, (range s.card).image idx = s ∧
      InjOn idx (↑(range s.card) : Set ℕ) ∧
      ∀ k l, k ≤ l → l < s.card → ‖a (idx l)‖ ≤ ‖a (idx k)‖ := by
  classical
  let enum := s.equivFin.symm
  let f : Fin s.card → ℝᵒᵈ := fun i => OrderDual.toDual ‖a (enum i)‖
  let e := (Tuple.sort f).trans enum
  let idx (k : ℕ) : ℕ := if h : k < s.card then (e ⟨k, h⟩ : ℕ) else 0
  refine ⟨idx, ?_, ?_, ?_⟩
  · ext i
    constructor
    · rintro hi
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hi
      simpa only [idx, dite_eq_left (mem_range.mp hk)] using (e ⟨k, mem_range.mp hk⟩).property
    · intro hi
      let k := e.symm ⟨i, hi⟩
      exact mem_image.mpr ⟨k, mem_range.mpr k.isLt, by simp [idx, k.isLt, k]⟩
  · intro k hk l hl he
    have hk' := mem_range.mp hk
    have hl' := mem_range.mp hl
    simp only [idx, dite_eq_left hk', dite_eq_left hl'] at he
    exact congrArg Fin.val (e.injective (Subtype.ext he))
  · intro k l hkl hl
    have hk := lt_of_le_of_lt hkl hl
    simp only [idx, dite_eq_left hk, dite_eq_left hl]
    exact Tuple.monotone_sort f (show (⟨k, hk⟩ : Fin s.card) ≤ ⟨l, hl⟩ from hkl)

variable {𝕜 : Type*} [RCLike 𝕜]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X]

/-- The decreasing rearrangement of finitely supported coefficients has a weak ℓᵣ bound. -/
private theorem threshold_bound (b : SchauderBasis 𝕜 X) {r Q D γ : ℝ}
    (hr : 0 < r) (hQ : 0 ≤ Q) (hD : 0 ≤ D) (hγ : 0 < γ)
    (hgreedy : ∀ x A, IsGreedySet b x A → ‖GeneralSchauderBasis.proj b A x‖ ≤ Q * ‖x‖)
    (hphase : ∀ (S : Finset ℕ) (θ : ℕ → 𝕜), (∀ i ∈ S, ‖θ i‖ = 1) →
      (S.card : ℝ) * γ ^ r ≤ (D * ‖∑ i ∈ S, θ i • b i‖) ^ r)
    (s : Finset ℕ) (a : ℕ → 𝕜) (ha : ∀ i ∈ s, a i ≠ 0) (idx : ℕ → ℕ)
    (hidx : (range s.card).image idx = s) (hinj : InjOn idx (↑(range s.card) : Set ℕ))
    (horder : ∀ k l, k ≤ l → l < s.card → ‖a (idx l)‖ ≤ ‖a (idx k)‖)
    (n : ℕ) (hn : n < s.card) :
    ‖a (idx n)‖ ≤ (2 * Q * D / γ) * ‖∑ i ∈ s, a i • b i‖ / ((n : ℝ) + 1) ^ (1 / r) := by
  let x := ∑ i ∈ s, a i • b i
  let P (m : ℕ) := (range m).image idx
  let y (i : ℕ) := a (idx i) • b (idx i)
  have hsub (m : ℕ) (hm : m ≤ s.card) : P m ⊆ s := by
    rw [← hidx]
    exact image_subset_image (range_mono hm)
  have hcoord (j : ℕ) : b.coord j x = if j ∈ s then a j else 0 :=
    coord_finset_sum _ _ _ _
  have hprefix (m : ℕ) (hm : m ≤ s.card) :
      ‖∑ i ∈ range m, y i‖ ≤ Q * ‖x‖ := by
    have hG : IsGreedySet b x (P m) := by
      intro i hi j hj
      rw [hcoord, hcoord, ite_eq_left (hsub m hm hi)]
      by_cases hjs : j ∈ s
      · rw [ite_eq_left hjs]
        obtain ⟨k, hk, rfl⟩ := mem_image.mp hi
        have hjfull : j ∈ (range s.card).image idx := by rwa [hidx]
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hjfull
        have hml : m ≤ l := le_of_not_gt fun h => hj (mem_image_of_mem _ (mem_range.mpr h))
        exact horder k l (by have := mem_range.mp hk; omega) (mem_range.mp hl)
      · simp [hjs]
    have hform : GeneralSchauderBasis.proj b (P m) x = ∑ i ∈ range m, y i := by
      rw [GeneralSchauderBasis.proj_apply]
      calc
        _ = ∑ i ∈ P m, a i • b i := by
          apply sum_congr rfl
          intro i hi
          rw [hcoord, ite_eq_left (hsub m hm hi)]
        _ = _ := sum_image (fun i hi j hj h =>
          hinj (mem_range.mpr ((mem_range.mp hi).trans_le hm))
            (mem_range.mpr ((mem_range.mp hj).trans_le hm)) h)
    rw [← hform]
    exact hgreedy _ _ hG
  let t := ‖a (idx n)‖
  have hmem {i : ℕ} (hi : i < s.card) : idx i ∈ s := hidx ▸ mem_image_of_mem idx (mem_range.mpr hi)
  have ht : 0 < t := norm_pos_iff.mpr (ha _ (hmem hn))
  let θ (i : ℕ) := ((‖a i‖ : ℝ) : 𝕜)⁻¹ * a i
  have hθ (i : ℕ) (hi : i ∈ s) : ‖θ i‖ = 1 := by
    have hpos := norm_pos_iff.mpr (ha i hi)
    dsimp [θ]
    rw [norm_mul, norm_inv, RCLike.norm_coe_norm, inv_mul_cancel₀ hpos.ne']
  let w (i : ℕ) := t / ‖a (idx i)‖
  have hwn : w n = 1 := div_self ht.ne'
  have hw0 : 0 ≤ w 0 := div_nonneg ht.le (norm_nonneg _)
  have hwstep (i : ℕ) (hi : i < n) : w i ≤ w (i + 1) := by
    have hnext : i + 1 < s.card := by omega
    exact div_le_div_of_nonneg_left ht.le (norm_pos_iff.mpr (ha _ (hmem hnext)))
      (horder i (i + 1) (by omega) hnext)
  have hrepr : (∑ i ∈ range (n + 1), w i • y i) = t • ∑ i ∈ P (n + 1), θ i • b i := by
    rw [smul_sum, sum_image (fun i hi j hj h =>
      hinj (mem_range.mpr ((mem_range.mp hi).trans_le hn))
        (mem_range.mpr ((mem_range.mp hj).trans_le hn)) h)]
    apply sum_congr rfl
    intro i _
    dsimp only [w, y, θ]
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), RCLike.real_smul_eq_coe_smul (K := 𝕜),
      RCLike.ofReal_div, smul_smul, smul_smul, div_eq_mul_inv, mul_assoc]
  have hweighted := norm_weighted_sum_le y w n (Q * ‖x‖) (mul_nonneg hQ (norm_nonneg _))
    (fun m hm => hprefix m (hm.trans hn)) hwstep hw0 hwn
  rw [hrepr, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.le] at hweighted
  have hpc : (P (n + 1)).card = n + 1 := by
    unfold P
    rw [card_image_of_injOn (fun i hi j hj h =>
      hinj (mem_range.mpr ((mem_range.mp hi).trans_le hn))
        (mem_range.mpr ((mem_range.mp hj).trans_le hn)) h), card_range]
  have hph := hphase (P (n + 1)) θ (fun i hi => hθ i (hsub _ hn hi))
  rw [hpc, Nat.cast_add, Nat.cast_one] at hph
  have hph' : ((n : ℝ) + 1) ^ (1 / r) * γ ≤ D * ‖∑ i ∈ P (n + 1), θ i • b i‖ := by
    have hnR : 0 ≤ (n : ℝ) + 1 := by positivity
    apply (Real.rpow_le_rpow_iff (by positivity) (by positivity) hr).mp
    rw [Real.mul_rpow (by positivity) hγ.le, ← Real.rpow_mul hnR,
      one_div_mul_cancel hr.ne', Real.rpow_one]
    exact hph
  have hnR : 0 < ((n : ℝ) + 1) ^ (1 / r) := by positivity
  apply (le_div_iff₀ hnR).mpr
  change t * ((n : ℝ) + 1) ^ (1 / r) ≤ (2 * Q * D / γ) * ‖x‖
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hγ).mpr
  calc
    _ = t * (((n : ℝ) + 1) ^ (1 / r) * γ) := by ring
    _ ≤ t * (D * ‖∑ i ∈ P (n + 1), θ i • b i‖) := mul_le_mul_of_nonneg_left hph' ht.le
    _ = D * (t * ‖∑ i ∈ P (n + 1), θ i • b i‖) := by ring
    _ ≤ D * (2 * (Q * ‖x‖)) := mul_le_mul_of_nonneg_left hweighted hD
    _ = _ := by dsimp [x]; ring

end Threshold


section Holder

open Finset

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X]

theorem exists_lqCoeffBound (b : SchauderBasis 𝕜 X) {r q Q D γ : ℝ}
    (hr : 0 < r) (hrq : 1 < q / r) (hQ : 0 ≤ Q) (hD : 0 ≤ D) (hγ : 0 < γ)
    (hgreedy : ∀ x A, IsGreedySet b x A → ‖GeneralSchauderBasis.proj b A x‖ ≤ Q * ‖x‖)
    (hphase : ∀ (S : Finset ℕ) (θ : ℕ → 𝕜), (∀ i ∈ S, ‖θ i‖ = 1) →
      (S.card : ℝ) * γ ^ r ≤ (D * ‖∑ i ∈ S, θ i • b i‖) ^ r) :
    ∃ H ≥ 0, ∀ (s : Finset ℕ) (a : ℕ → 𝕜),
      (∑ i ∈ s, ‖a i‖ ^ q) ^ (1 / q) ≤ H * ‖∑ i ∈ s, a i • b i‖ := by
  classical
  have hqr : r < q := by simpa using (lt_div_iff₀ hr).mp hrq
  have hq : 0 < q := hr.trans hqr
  let C := 2 * Q * D / γ
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let f (i : ℕ) := 1 / ((i : ℝ) + 1) ^ (q / r)
  have hf : Summable f := by
    simpa only [f, Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr hrq)
  have hf0 (i : ℕ) : 0 ≤ f i := by dsimp [f]; positivity
  let Z := ∑' i, f i
  have hZ : 0 ≤ Z := tsum_nonneg hf0
  refine ⟨C * Z ^ (1 / q), by positivity, ?_⟩
  intro s a
  let S := s.filter (fun i => a i ≠ 0)
  let x := ∑ i ∈ S, a i • b i
  have hSsub : S ⊆ s := filter_subset _ _
  have ha (i : ℕ) (hi : i ∈ S) : a i ≠ 0 := (mem_filter.mp hi).2
  have hx : ∑ i ∈ s, a i • b i = x := by
    symm
    apply sum_subset hSsub
    intro i hi hnot
    have hzero : a i = 0 := by simpa [S, hi] using hnot
    rw [hzero, zero_smul]
  have hcoef : ∑ i ∈ s, ‖a i‖ ^ q = ∑ i ∈ S, ‖a i‖ ^ q := by
    symm
    apply sum_subset hSsub
    intro i hi hnot
    have hzero : a i = 0 := by simpa [S, hi] using hnot
    rw [hzero, norm_zero, Real.zero_rpow hq.ne']
  obtain ⟨idx, hidx, hinj, horder⟩ := exists_antitone_coeffOrder S a
  have hsum : ∑ i ∈ S, ‖a i‖ ^ q ≤ (C * ‖x‖) ^ q * Z := by
    rw [← hidx, sum_image hinj]
    calc
      _ ≤ ∑ i ∈ range (card S), (C * ‖x‖) ^ q * f i := by
        apply sum_le_sum
        intro i hi
        have ht := threshold_bound b hr hQ hD hγ hgreedy hphase S a ha idx hidx hinj horder
          i (mem_range.mp hi)
        have hb := Real.rpow_le_rpow (norm_nonneg _) ht hq.le
        have hn : 0 < (i : ℝ) + 1 := by positivity
        rw [Real.div_rpow (mul_nonneg hC (norm_nonneg _)) (Real.rpow_nonneg hn.le _),
          ← Real.rpow_mul hn.le, show (1 / r) * q = q / r by ring] at hb
        simpa only [C, x, f, div_eq_mul_inv, one_mul] using hb
      _ = (C * ‖x‖) ^ q * ∑ i ∈ range S.card, f i := (mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (hf.sum_le_tsum _ (fun i _ => hf0 i)) (by positivity)
  rw [hx, hcoef]
  have hx0 : 0 ≤ C * ‖x‖ := mul_nonneg hC (norm_nonneg _)
  have hsum0 : 0 ≤ ∑ i ∈ S, ‖a i‖ ^ q := sum_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
  calc
    _ ≤ ((C * ‖x‖) ^ q * Z) ^ (1 / q) := Real.rpow_le_rpow hsum0 hsum (by positivity)
    _ = _ := by
      rw [Real.mul_rpow (Real.rpow_nonneg hx0 _) hZ, ← Real.rpow_mul hx0,
        mul_one_div_cancel hq.ne', Real.rpow_one]
      ring

end Holder

end ShowcaseProofs
