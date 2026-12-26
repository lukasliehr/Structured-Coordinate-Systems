module

public import Lean_Code.ShowcaseProofs.D.CyclicBoundaryRegroup

@[expose] public section

/-! The uniform cyclic interval cutoff and its application to the
constant vector (Showcase-D, prop:D, D5–D6). -/

noncomputable section

open Finset
open scoped ENNReal

namespace ShowcaseProofs.D

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {N : ℕ} [NeZero N]

theorem fractionalDifference_cutoff_eq_boundary {q θ : ℝ} (hpq : p.toReal.HolderConjugate q)
    (hθ : 0 < θ) (hθp : θ < 1 / p.toReal)
    {a b : ℤ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ (N : ℤ))
    (v : FiniteLp (ZMod N) ℝ p) :
    fractionalDifference N hpq.pos θ
      (cycleCutoff (cycleWindow N a b) (inverseFractionalDifference N hpq.pos θ v)) =
      cycleCutoff (cycleWindow N a b) v +
        ((∑' m, ∑ t ∈ range (m + 1), cyclicBoundaryApply θ b m t v) -
          (∑' m, ∑ t ∈ range (m + 1), cyclicBoundaryApply θ a m t v)) := by
  have hθ' : θ < 1 := hθp.trans (by simpa using one_div_lt_one_div_of_lt zero_lt_one hpq.lt)
  let ρ := cycleDamping N
  have hfd : Summable (fun n => ‖diffCoeff θ n * ρ ^ n‖) := by
    apply (hasSum_abs_diffCoeff hθ hθ').summable.of_nonneg_of_le (fun n => norm_nonneg _)
    intro n
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg (cycleDamping_pos N).le n)]
    exact mul_le_of_le_one_right (abs_nonneg _)
      (pow_le_one₀ (cycleDamping_pos N).le (cycleDamping_lt_one N).le)
  apply lp.ext
  funext x
  change (fractionalDifference N hpq.pos θ
    (cycleCutoff (cycleWindow N a b) (inverseFractionalDifference N hpq.pos θ v))) x = _
  rw [fractionalDifference, inverseFractionalDifference, cycleConvolution_cutoff_apply
    hpq.pos _ _ _ hfd (inverseDamping_norm_summable N hθ hθ')]
  simp only [lp.coeFn_add, lp.coeFn_sub, Pi.add_apply, Pi.sub_apply]
  have hB := hasSum_cyclicBoundary_byShift hpq hθ hθp b v x
  have hA := hasSum_cyclicBoundary_byShift hpq hθ hθp a v x
  have hdiag := hasSum_ite_eq 0 (cycleCutoff (cycleWindow N a b) v x)
  rw [← (hdiag.add (hB.sub hA)).tsum_eq]
  apply tsum_congr
  intro n
  let ym := (cycleShiftIndex x).symm n
  have hn : cycleShiftIndex x ym = n := (cycleShiftIndex x).apply_symm_apply n
  have hy : x - (n : ZMod N) = ym.val.1 := by simpa only [hn] using cycleShiftIndex_column ym
  have hc := cyclic_coefficient_eq_boundary ha hab hb θ x ym
  dsimp only at hc
  rw [hn] at hc
  have he :
      (∑ j ∈ range (n + 1), if x - (j : ZMod N) ∈ cycleWindow N a b then
        (diffCoeff θ j * ρ ^ j) * (inverseDiffCoeff θ (n - j) * ρ ^ (n - j)) else 0) =
      ρ ^ n * ∑ j ∈ range (n + 1), if x - (j : ZMod N) ∈ cycleWindow N a b then
        diffCoeff θ j * inverseDiffCoeff θ (n - j) else 0 := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    have hpow : ρ ^ j * ρ ^ (n - j) = ρ ^ n := by
      rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hj))]
    by_cases h : x - (j : ZMod N) ∈ cycleWindow N a b
    · simp only [ite_eq_left h]
      calc
        _ = ρ ^ j * ρ ^ (n - j) * (diffCoeff θ j * inverseDiffCoeff θ (n - j)) := by ring
        _ = _ := by rw [hpow]
    · simp only [ite_eq_right h, mul_zero]
  change (∑ j ∈ range (n + 1), _) * v (x - (n : ZMod N)) =
    (if n = 0 then cycleCutoff (cycleWindow N a b) v x else 0) +
      ((∑ t ∈ range (ym.val.2 + 1), cyclicBoundaryEntry θ b ym.val.2 t x ym.val.1 * v ym.val.1) -
        (∑ t ∈ range (ym.val.2 + 1), cyclicBoundaryEntry θ a ym.val.2 t x ym.val.1 * v ym.val.1))
  rw [he]
  dsimp only [ρ]
  rw [hc, add_mul]
  congr 1
  · by_cases h0 : n = 0
    · rw [h0]
      simp [cycleCutoff_apply]
    · simp [h0]
  · rw [hy, sum_mul]
    simp_rw [sub_mul]
    rw [sum_sub_distrib]

/-- The D5 bound holds uniformly in the number of points and the length
and location of the interval. -/
theorem fractionalDifference_cutoff_bound {q θ : ℝ} (hpq : p.toReal.HolderConjugate q)
    (hθ : 0 < θ) (hθp : θ < 1 / p.toReal) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (N : ℕ) [NeZero N] (I : Finset (ZMod N)),
      (∃ a b : ℤ, 0 ≤ a ∧ a ≤ b ∧ b ≤ (N : ℤ) ∧
        (I = cycleWindow N a b ∨ I = (cycleWindow N a b)ᶜ)) →
      ∀ v : FiniteLp (ZMod N) ℝ p,
        ‖fractionalDifference N hpq.pos θ
          (cycleCutoff I (inverseFractionalDifference N hpq.pos θ v))‖ ≤ C * ‖v‖ := by
  obtain ⟨K, hK, hseries⟩ := cyclicBoundarySeries_bound hpq hθ hθp
  have hθ' : θ < 1 := hθp.trans (by simpa using one_div_lt_one_div_of_lt zero_lt_one hpq.lt)
  refine ⟨2 + 2 * K, by linarith, ?_⟩
  intro N _ I hI v
  obtain ⟨a, b, ha, hab, hb, hI⟩ := hI
  let J := cycleWindow N a b
  let T := fractionalDifference N hpq.pos θ
  let U := inverseFractionalDifference N hpq.pos θ
  have hJ : ‖T (cycleCutoff J (U v))‖ ≤ (1 + 2 * K) * ‖v‖ := by
    have hcut : ‖cycleCutoff J v‖ ≤ ‖v‖ := by
      have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
      apply lp.norm_mono hp0
      intro x
      rw [cycleCutoff_apply]
      split <;> simp
    change ‖fractionalDifference N hpq.pos θ (cycleCutoff J
      (inverseFractionalDifference N hpq.pos θ v))‖ ≤ _
    rw [fractionalDifference_cutoff_eq_boundary hpq hθ hθp ha hab hb v]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add hcut ((norm_sub_le _ _).trans
      (add_le_add (hseries N b v).2 (hseries N a v).2))).trans_eq ?_
    ring
  change ‖T (cycleCutoff I (U v))‖ ≤ _
  rcases hI with hI | hI
  · rw [hI]
    exact hJ.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  · rw [hI]
    have hcut : cycleCutoff Jᶜ (U v) = U v - cycleCutoff J (U v) := by
      apply lp.ext
      funext x
      change cycleCutoff Jᶜ (U v) x = (U v - cycleCutoff J (U v)) x
      simp only [lp.coeFn_sub, Pi.sub_apply, cycleCutoff_apply, mem_compl]
      by_cases hx : x ∈ J <;> simp [hx]
    have huv : T (U v) = v := by
      have he := congrArg (fun f : FiniteLp (ZMod N) ℝ p →L[ℝ] FiniteLp (ZMod N) ℝ p => f v)
        (fractionalDifference_mul_inverse N hpq.pos hθ hθ')
      exact he
    rw [hcut, map_sub, huv]
    exact (norm_sub_le _ _).trans ((add_le_add le_rfl hJ).trans_eq (by ring))

/-- The vector of ones in the counting-measure coefficient space. -/
def cycleOnes (N : ℕ) [NeZero N] (p : ℝ≥0∞) : FiniteLp (ZMod N) ℝ p :=
  ⟨fun _ => 1, Memℓp.all _⟩

theorem norm_cycleOnes (hp : 0 < p.toReal) :
    ‖cycleOnes N p‖ = (N : ℝ) ^ (1 / p.toReal) := by
  rw [lp.norm_eq_tsum_rpow hp, tsum_fintype]
  simp [cycleOnes, ZMod.card]

theorem fractionalDifference_cycleOnes (hp : 0 < p.toReal) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1) :
    fractionalDifference N hp θ (cycleOnes N p) = (1 - cycleDamping N) ^ θ • cycleOnes N p := by
  have ha : Summable fun n => ‖diffCoeff θ n * cycleDamping N ^ n‖ := by
    apply (hasSum_abs_diffCoeff hθ hθ').summable.of_nonneg_of_le (fun n => norm_nonneg _)
    intro n
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg (cycleDamping_pos N).le n)]
    exact mul_le_of_le_one_right (abs_nonneg _)
      (pow_le_one₀ (cycleDamping_pos N).le (cycleDamping_lt_one N).le)
  apply lp.ext
  funext x
  have hb := hasSum_cycleConvolution_apply hp (fun n => (n : ZMod N))
    (fun n => diffCoeff θ n * cycleDamping N ^ n) ha (cycleOnes N p)
  have hc : HasSum (fun n => diffCoeff θ n * cycleDamping N ^ n)
      (fractionalDifference N hp θ (cycleOnes N p) x) := by
    have he := (lp.evalCLM ℝ (fun _ : ZMod N => ℝ) p x).hasSum hb
    change HasSum (fun n => (diffCoeff θ n * cycleDamping N ^ n) * 1)
      (fractionalDifference N hp θ (cycleOnes N p) x) at he
    simpa only [mul_one] using he
  change fractionalDifference N hp θ (cycleOnes N p) x = (1 - cycleDamping N) ^ θ * 1
  rw [mul_one]
  exact hc.unique (hasSum_dampedDiffCoeff N)

/-- The D6 estimate for the fractional difference of a cyclic interval indicator. -/
theorem norm_fractionalDifference_cycleIndicator {q θ : ℝ} (hpq : p.toReal.HolderConjugate q)
    (hθ : 0 < θ) (hθp : θ < 1 / p.toReal) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (N : ℕ) [NeZero N] (I : Finset (ZMod N)),
      (∃ a b : ℤ, 0 ≤ a ∧ a ≤ b ∧ b ≤ (N : ℤ) ∧
        (I = cycleWindow N a b ∨ I = (cycleWindow N a b)ᶜ)) →
      ‖fractionalDifference N hpq.pos θ (cycleCutoff I (cycleOnes N p))‖ ≤
        C * (N : ℝ) ^ (1 / p.toReal - θ) := by
  have hθ' : θ < 1 := hθp.trans (by simpa using one_div_lt_one_div_of_lt zero_lt_one hpq.lt)
  obtain ⟨C, hC, hbound⟩ := fractionalDifference_cutoff_bound hpq hθ hθp
  refine ⟨C, hC, ?_⟩
  intro N _ I hI
  let T := fractionalDifference N hpq.pos θ
  let U := inverseFractionalDifference N hpq.pos θ
  have hUT : U (T (cycleOnes N p)) = cycleOnes N p := by
    have hw := inverse_mul_fractionalDifference N hpq.pos hθ hθ'
    exact congrArg (fun f : FiniteLp (ZMod N) ℝ p →L[ℝ] FiniteLp (ZMod N) ℝ p =>
      f (cycleOnes N p)) hw
  have hN : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hρ : 0 ≤ 1 - cycleDamping N := sub_nonneg.mpr (cycleDamping_lt_one N).le
  calc
    _ = ‖T (cycleCutoff I (U (T (cycleOnes N p))))‖ := by rw [hUT]
    _ ≤ C * ‖T (cycleOnes N p)‖ := hbound N I hI (T (cycleOnes N p))
    _ = C * ((1 - cycleDamping N) ^ θ * (N : ℝ) ^ (1 / p.toReal)) := by
      change C * ‖fractionalDifference N hpq.pos θ (cycleOnes N p)‖ = _
      rw [fractionalDifference_cycleOnes hpq.pos hθ hθ', norm_smul, Real.norm_of_nonneg
        (Real.rpow_nonneg hρ _), norm_cycleOnes hpq.pos]
    _ ≤ C * ((1 / (N : ℝ)) ^ θ * (N : ℝ) ^ (1 / p.toReal)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hρ (one_sub_cycleDamping_bounds N).2 hθ.le)
        (Real.rpow_nonneg hN.le _)) hC₀
    _ = _ := by
      rw [one_div, Real.inv_rpow hN.le, ← Real.rpow_neg hN.le, ← Real.rpow_add hN]
      congr 2
      ring

end ShowcaseProofs.D
