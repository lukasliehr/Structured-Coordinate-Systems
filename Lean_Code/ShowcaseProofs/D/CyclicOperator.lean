import Lean_Code.ShowcaseProofs.D.FractionalCycle

/-! Counting-measure ℓᵖ on finite groups and convolution by an absolutely
summable sequence of shifts. -/

noncomputable section

open scoped ENNReal Topology

namespace ShowcaseProofs.D

abbrev FiniteLp (G 𝕜 : Type*) [NormedAddCommGroup 𝕜] (p : ℝ≥0∞) :=
  lp (fun _ : G => 𝕜) p

variable {G 𝕜 : Type*} [AddGroup G] [NontriviallyNormedField 𝕜]
  [CompleteSpace 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Translation is isometric for the counting-measure norm. -/
def cycleShift (hp : 0 < p.toReal) (j : G) :
    FiniteLp G 𝕜 p →ₗᵢ[𝕜] FiniteLp G 𝕜 p where
  toFun f := ⟨fun i => f (i - j), (memℓp_gen_iff hp).mpr
    ((Equiv.summable_iff (f := fun i => ‖f i‖ ^ p.toReal) (Equiv.subRight j)).mpr
      ((lp.memℓp f).summable hp))⟩
  map_add' f g := lp.ext (by funext i; rfl)
  map_smul' a f := lp.ext (by funext i; rfl)
  norm_map' f := by
    rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp f]
    congr 1
    exact (Equiv.subRight j).tsum_eq (fun i => ‖f i‖ ^ p.toReal)

omit [CompleteSpace 𝕜] in
@[simp] theorem cycleShift_apply (hp : 0 < p.toReal) (j i : G) (f : FiniteLp G 𝕜 p) :
    cycleShift hp j f i = f (i - j) := rfl

/-- A shift series, interpreted as an operator-norm sum. -/
def cycleConvolution (hp : 0 < p.toReal) (σ : ℕ → G) (a : ℕ → 𝕜) :
    FiniteLp G 𝕜 p →L[𝕜] FiniteLp G 𝕜 p :=
  ∑' n, a n • (cycleShift hp (σ n)).toContinuousLinearMap

omit [CompleteSpace 𝕜] in
private theorem norm_shiftTerm_le {ι : Type*} (hp : 0 < p.toReal) (σ : ι → G) (a : ι → 𝕜) (n : ι) :
    ‖a n • (cycleShift (𝕜 := 𝕜) hp (σ n)).toContinuousLinearMap‖ ≤ ‖a n‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f => ?_
  change ‖a n • cycleShift hp (σ n) f‖ ≤ _
  rw [norm_smul, LinearIsometry.norm_map]

omit [CompleteSpace 𝕜] in
theorem norm_cycleConvolution_le (hp : 0 < p.toReal) (σ : ℕ → G) (a : ℕ → 𝕜)
    (ha : Summable fun n => ‖a n‖) :
    ‖cycleConvolution hp σ a‖ ≤ ∑' n, ‖a n‖ := by
  have hb := ha.of_nonneg_of_le (fun n => norm_nonneg
    (a n • (cycleShift hp (σ n)).toContinuousLinearMap)) (norm_shiftTerm_le hp σ a)
  exact (norm_tsum_le_tsum_norm hb).trans (hb.tsum_le_tsum (norm_shiftTerm_le hp σ a) ha)


/-- The Cauchy product of two shift series which use the same shift powers. -/
theorem cycleConvolution_mul (hp : 0 < p.toReal) (σ : ℕ → G)
    (hσ : ∀ m n, σ (m + n) = σ n + σ m)
    (a b : ℕ → 𝕜) (ha : Summable fun n => ‖a n‖) (hb : Summable fun n => ‖b n‖) :
    cycleConvolution hp σ a * cycleConvolution hp σ b =
      cycleConvolution hp σ (fun n => ∑ i ∈ Finset.range (n + 1), a i * b (n - i)) := by
  let T (n : ℕ) := (cycleShift (𝕜 := 𝕜) hp (σ n)).toContinuousLinearMap
  have hT (m n : ℕ) : T m * T n = T (m + n) := by
    ext f i
    change f ((i - σ m) - σ n) = f (i - σ (m + n))
    simp [sub_eq_add_neg, hσ, neg_add_rev, add_assoc]
  have hsa := ha.of_nonneg_of_le (fun n => norm_nonneg (a n • T n)) (norm_shiftTerm_le hp σ a)
  have hsb := hb.of_nonneg_of_le (fun n => norm_nonneg (b n • T n)) (norm_shiftTerm_le hp σ b)
  change (∑' n, a n • T n) * (∑' n, b n • T n) = _
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hsa hsb]
  apply tsum_congr
  intro n
  change ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, (a ij.1 • T ij.1) * (b ij.2 • T ij.2) =
    (∑ i ∈ Finset.range (n + 1), a i * b (n - i)) • T n
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (a i • T i) * (b j • T j)),
    Finset.sum_smul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hin : i + (n - i) = n := Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, hT, hin]

omit [CompleteSpace 𝕜] in
/-- A kernel with just its central unit coefficient gives the identity. -/
theorem cycleConvolution_unit (hp : 0 < p.toReal) (σ : ℕ → G) (hσ : σ 0 = 0) :
    cycleConvolution (𝕜 := 𝕜) hp σ (fun n => if n = 0 then 1 else 0) = 1 := by
  unfold cycleConvolution
  rw [tsum_eq_single 0 (fun n hn => by simp [hn])]
  simp only [ite_true, one_smul, hσ]
  ext f i
  change f (i - 0) = f i
  rw [sub_zero]

/-- A shift series, interpreted as an operator-norm sum. -/
def indexedCycleConvolution {ι : Type*} (hp : 0 < p.toReal) (σ : ι → G) (a : ι → 𝕜) :
    FiniteLp G 𝕜 p →L[𝕜] FiniteLp G 𝕜 p :=
  ∑' n, a n • (cycleShift hp (σ n)).toContinuousLinearMap

/-- Apply an absolutely summable shift series term by term. -/
theorem hasSum_indexedCycleConvolution_apply {ι : Type*} (hp : 0 < p.toReal) (σ : ι → G) (a : ι → 𝕜)
    (ha : Summable fun n => ‖a n‖) (f : FiniteLp G 𝕜 p) :
    HasSum (fun n => a n • cycleShift hp (σ n) f) (indexedCycleConvolution hp σ a f) := by
  let T (n : ι) : FiniteLp G 𝕜 p →L[𝕜] FiniteLp G 𝕜 p :=
    a n • (cycleShift hp (σ n)).toContinuousLinearMap
  have hsum : Summable T :=
    Summable.of_norm_bounded ha (norm_shiftTerm_le hp σ a)
  have h := (ContinuousLinearMap.apply 𝕜 (FiniteLp G 𝕜 p) f).hasSum hsum.hasSum
  change HasSum (fun n => a n • cycleShift hp (σ n) f) (indexedCycleConvolution hp σ a f) at h
  exact h

/-- Apply an absolutely summable shift series term by term. -/
theorem hasSum_cycleConvolution_apply (hp : 0 < p.toReal) (σ : ℕ → G) (a : ℕ → 𝕜)
    (ha : Summable fun n => ‖a n‖) (f : FiniteLp G 𝕜 p) :
    HasSum (fun n => a n • cycleShift hp (σ n) f) (cycleConvolution hp σ a f) :=
  hasSum_indexedCycleConvolution_apply hp σ a ha f

omit [CompleteSpace 𝕜] in
/-- Summation on a finite group is invariant under every translation. -/
theorem sum_cycleShift [Fintype G] (hp : 0 < p.toReal) (j : G) (f : FiniteLp G 𝕜 p) :
    ∑ i, cycleShift hp j f i = ∑ i, f i :=
  (Equiv.subRight j).sum_comp f

/-- The sum of the convolution output is the coefficient sum times the input sum. -/
theorem sum_cycleConvolution [Fintype G] (hp : 0 < p.toReal) (σ : ℕ → G) (a : ℕ → 𝕜)
    (ha : Summable fun n => ‖a n‖) (f : FiniteLp G 𝕜 p) :
    ∑ i, cycleConvolution hp σ a f i = (∑' n, a n) * ∑ i, f i := by
  let S : FiniteLp G 𝕜 p →L[𝕜] 𝕜 := ∑ i, lp.evalCLM 𝕜 (fun _ => 𝕜) p i
  have hS (g : FiniteLp G 𝕜 p) : S g = ∑ i, g i := by
    simp only [S, sum_apply]
    rfl
  have hf := S.hasSum (hasSum_cycleConvolution_apply hp σ a ha f)
  have ht (n : ℕ) : S (a n • cycleShift hp (σ n) f) = a n * ∑ i, f i := by
    rw [S.map_smul, hS, sum_cycleShift, smul_eq_mul]
  simp only [ht, hS] at hf
  exact hf.unique (ha.of_norm.hasSum.smul_const (∑ i, f i))

section Fractional

variable (N : ℕ) [NeZero N]

/-- Damping for the fractional kernel on the cycle. -/
def cycleDamping : ℝ := Real.exp (-(1 : ℝ) / N)

omit [NeZero N] in
theorem cycleDamping_pos : 0 < cycleDamping N := Real.exp_pos _

theorem cycleDamping_lt_one : cycleDamping N < 1 := by
  rw [cycleDamping, Real.exp_lt_one_iff]
  have hN : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  exact div_neg_of_neg_of_pos (by norm_num) hN

/-- Fractional difference operator on the cycle with the stipulated damping. -/
def fractionalDifference (hp : 0 < p.toReal) (θ : ℝ) :
    FiniteLp (ZMod N) ℝ p →L[ℝ] FiniteLp (ZMod N) ℝ p :=
  cycleConvolution hp (fun n => (n : ZMod N)) (fun n => diffCoeff θ n * cycleDamping N ^ n)

/-- The operator norm bound in (D1), uniform over the cycle length. -/
theorem norm_fractionalDifference_le (hp : 0 < p.toReal) {θ : ℝ}
    (hθ : 0 < θ) (hθ' : θ < 1) :
    ‖fractionalDifference N hp θ‖ ≤ 2 := by
  have hsum := hasSum_abs_diffCoeff hθ hθ'
  have hbound (n : ℕ) : ‖diffCoeff θ n * cycleDamping N ^ n‖ ≤ |diffCoeff θ n| := by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (cycleDamping_pos N).le n)]
    exact mul_le_of_le_one_right (abs_nonneg _)
      (pow_le_one₀ (cycleDamping_pos N).le (cycleDamping_lt_one N).le)
  have hsum' := hsum.summable.of_nonneg_of_le (fun n => norm_nonneg _) hbound
  exact (norm_cycleConvolution_le hp _ _ hsum').trans
    ((hsum'.tsum_le_tsum hbound hsum.summable).trans_eq hsum.tsum_eq)


/-- The inverse fractional kernel from the manuscript. -/
def inverseFractionalDifference (hp : 0 < p.toReal) (θ : ℝ) :
    FiniteLp (ZMod N) ℝ p →L[ℝ] FiniteLp (ZMod N) ℝ p :=
  cycleConvolution hp (fun n => (n : ZMod N))
    (fun n => inverseDiffCoeff θ n * cycleDamping N ^ n)

theorem inverseDamping_norm_summable {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1) :
    Summable (fun n => ‖inverseDiffCoeff θ n * cycleDamping N ^ n‖) := by
  apply (summable_geometric_of_lt_one (cycleDamping_pos N).le
    (cycleDamping_lt_one N)).of_nonneg_of_le (fun n => norm_nonneg _)
  intro n
  rw [Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg (inverseDiffCoeff_pos hθ n).le (pow_nonneg (cycleDamping_pos N).le _))]
  apply mul_le_of_le_one_left (pow_nonneg (cycleDamping_pos N).le _)
  rw [inverseDiffCoeff_eq_partial]
  exact diffPartial_le_one (by linarith) (by linarith) n

/-- Multiplying the two damped kernels gives the identity on the finite cycle. -/
theorem fractionalDifference_mul_inverse (hp : 0 < p.toReal) {θ : ℝ}
    (hθ : 0 < θ) (hθ' : θ < 1) :
    fractionalDifference N hp θ * inverseFractionalDifference N hp θ = 1 := by
  have hda : Summable (fun n => ‖diffCoeff θ n * cycleDamping N ^ n‖) := by
    apply (hasSum_abs_diffCoeff hθ hθ').summable.of_nonneg_of_le (fun n => norm_nonneg _)
    intro n
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (cycleDamping_pos N).le n)]
    exact mul_le_of_le_one_right (abs_nonneg _)
      (pow_le_one₀ (cycleDamping_pos N).le (cycleDamping_lt_one N).le)
  rw [fractionalDifference, inverseFractionalDifference, cycleConvolution_mul hp _
    (fun i j => by push_cast; ac_rfl) _ _ hda (inverseDamping_norm_summable N hθ hθ')]
  convert cycleConvolution_unit (𝕜 := ℝ) hp (fun n => (n : ZMod N)) (by simp) using 2
  funext n
  have hsum : ∑ i ∈ Finset.range (n + 1),
        (diffCoeff θ i * cycleDamping N ^ i) * (inverseDiffCoeff θ (n - i) * cycleDamping N ^ (n - i)) =
      (∑ i ∈ Finset.range (n + 1), diffCoeff θ i * inverseDiffCoeff θ (n - i)) * cycleDamping N ^ n := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hin : i + (n - i) = n := Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    have he : cycleDamping N ^ i * cycleDamping N ^ (n - i) = cycleDamping N ^ n := by
      rw [← pow_add, hin]
    rw [← he]
    ring
  rw [hsum]
  by_cases hn : n = 0
  · simp [hn]
  · simp [hn, diffCoeff_inverse_convolution θ n (Nat.pos_of_ne_zero hn)]


theorem inverse_mul_fractionalDifference (hp : 0 < p.toReal) {θ : ℝ}
    (hθ : 0 < θ) (hθ' : θ < 1) :
    inverseFractionalDifference N hp θ * fractionalDifference N hp θ = 1 := by
  have hc : Commute (inverseFractionalDifference N hp θ) (fractionalDifference N hp θ) := by
    unfold inverseFractionalDifference fractionalDifference cycleConvolution
    apply Commute.tsum_left
    intro n
    apply Commute.tsum_right
    intro m
    apply Commute.smul_left
    apply Commute.smul_right
    show (cycleShift (𝕜 := ℝ) hp (n : ZMod N)).toContinuousLinearMap *
        (cycleShift hp (m : ZMod N)).toContinuousLinearMap =
      (cycleShift hp (m : ZMod N)).toContinuousLinearMap *
        (cycleShift hp (n : ZMod N)).toContinuousLinearMap
    ext f i
    change f (i - (n : ZMod N) - (m : ZMod N)) = f (i - (m : ZMod N) - (n : ZMod N))
    rw [sub_sub, sub_sub, add_comm (n : ZMod N) (m : ZMod N)]
  exact hc.eq.trans (fractionalDifference_mul_inverse N hp hθ hθ')

/-- Two-sided damping estimates used for the zero and low frequencies. -/
theorem one_sub_cycleDamping_bounds :
    1 / (2 * (N : ℝ)) ≤ 1 - cycleDamping N ∧ 1 - cycleDamping N ≤ 1 / (N : ℝ) := by
  let ρ := cycleDamping N
  have hN : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hN₁ : 1 ≤ (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hsmall : 1 / (2 * (N : ℝ)) ≤ 1 - ρ := by
    have hExp := Real.add_one_le_exp (1 / (N : ℝ))
    have he : ρ = (Real.exp (1 / (N : ℝ)))⁻¹ := by
      unfold ρ cycleDamping
      rw [neg_div, Real.exp_neg]
    have hInv : ρ ≤ (1 / (N : ℝ) + 1)⁻¹ := by
      rw [he]
      exact inv_anti₀ (by positivity) hExp
    apply le_trans _ (sub_le_sub_left hInv 1)
    rw [inv_eq_one_div]
    field_simp
    linarith
  refine ⟨hsmall, ?_⟩
  have he := Real.add_one_le_exp (-(1 : ℝ) / (N : ℝ))
  unfold cycleDamping
  rw [neg_div] at he ⊢
  linarith

theorem norm_inverseFractionalDifference_le (hp : 0 < p.toReal) {θ : ℝ}
    (hθ : 0 < θ) (hθ' : θ < 1) :
    ‖inverseFractionalDifference N hp θ‖ ≤ (2 * (N : ℝ)) ^ θ := by
  let ρ := cycleDamping N
  have hρ₀ : 0 < ρ := cycleDamping_pos N
  have hρ₁ : ρ < 1 := cycleDamping_lt_one N
  have hρnorm : ‖(ρ : ℂ)‖ < 1 := by simpa [Complex.norm_real, abs_of_pos hρ₀] using hρ₁
  have hg := Complex.reCLM.hasSum (hasSum_multichoose_complex θ hρnorm)
  have hg' : HasSum (fun n => inverseDiffCoeff θ n * ρ ^ n) ((1 - ρ) ^ (-θ)) := by
    have h : (1 / (1 - (ρ : ℂ)) ^ (θ : ℂ)) = (((1 - ρ) ^ (-θ) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow (sub_nonneg.mpr hρ₁.le), Complex.ofReal_sub, Complex.ofReal_one,
        Complex.ofReal_neg, Complex.cpow_neg, one_div]
    rw [h] at hg
    have he (n : ℕ) : Complex.reCLM ((↑(Ring.multichoose θ n : ℝ) : ℂ) * (ρ : ℂ) ^ n) =
        inverseDiffCoeff θ n * ρ ^ n := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul]
      rfl
    simpa only [he, Complex.reCLM_apply, Complex.ofReal_re] using hg
  have hsum : ∑' n, ‖inverseDiffCoeff θ n * ρ ^ n‖ = (1 - ρ) ^ (-θ) := by
    simp_rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (inverseDiffCoeff_pos hθ _).le
      (pow_nonneg hρ₀.le _))]
    exact hg'.tsum_eq
  have hsmall : 1 / (2 * (N : ℝ)) ≤ 1 - ρ := (one_sub_cycleDamping_bounds N).1
  have hN : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  calc
    _ ≤ ∑' n, ‖inverseDiffCoeff θ n * ρ ^ n‖ :=
      norm_cycleConvolution_le hp _ _ (inverseDamping_norm_summable N hθ hθ')
    _ = (1 - ρ) ^ (-θ) := hsum
    _ ≤ (1 / (2 * (N : ℝ))) ^ (-θ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hsmall (neg_nonpos.mpr hθ.le)
    _ = _ := by
      rw [one_div, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv]

/-- The bounded inverse gives the direction used in (D3). -/
theorem norm_le_fractionalDifference (hp : 0 < p.toReal) {θ : ℝ}
    (hθ : 0 < θ) (hθ' : θ < 1) (f : FiniteLp (ZMod N) ℝ p) :
    ‖f‖ ≤ (2 * (N : ℝ)) ^ θ * ‖fractionalDifference N hp θ f‖ := by
  have h : inverseFractionalDifference N hp θ (fractionalDifference N hp θ f) = f := by
    change ((inverseFractionalDifference N hp θ * fractionalDifference N hp θ) f) = f
    rw [inverse_mul_fractionalDifference N hp hθ hθ', one_apply_eq_self]
  calc
    ‖f‖ = ‖inverseFractionalDifference N hp θ (fractionalDifference N hp θ f)‖ := by rw [h]
    _ ≤ ‖inverseFractionalDifference N hp θ‖ * ‖fractionalDifference N hp θ f‖ :=
      (inverseFractionalDifference N hp θ).le_opNorm _
    _ ≤ _ := mul_le_mul_of_nonneg_right (norm_inverseFractionalDifference_le N hp hθ hθ')
      (norm_nonneg _)


/-- The damped difference coefficient sum at the real frequency zero. -/
theorem hasSum_dampedDiffCoeff {θ : ℝ} :
    HasSum (fun n => diffCoeff θ n * cycleDamping N ^ n) ((1 - cycleDamping N) ^ θ) := by
  let ρ := cycleDamping N
  have hρ₀ : 0 < ρ := cycleDamping_pos N
  have hρ₁ : ρ < 1 := cycleDamping_lt_one N
  have hρnorm : ‖(ρ : ℂ)‖ < 1 := by simpa [Complex.norm_real, abs_of_pos hρ₀] using hρ₁
  have hg := Complex.reCLM.hasSum (hasSum_multichoose_complex (-θ) hρnorm)
  have h : (1 / (1 - (ρ : ℂ)) ^ ((-θ : ℝ) : ℂ)) = ((1 - ρ) ^ θ : ℝ) := by
    rw [Complex.ofReal_cpow (sub_nonneg.mpr hρ₁.le), Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_neg, Complex.cpow_neg, one_div, inv_inv]
  rw [h] at hg
  have he (n : ℕ) : Complex.reCLM ((↑(Ring.multichoose (-θ) n : ℝ) : ℂ) * (ρ : ℂ) ^ n) =
      diffCoeff θ n * ρ ^ n := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul]
    rfl
  simpa only [he, Complex.reCLM_apply, Complex.ofReal_re] using hg

theorem sum_fractionalDifference (hp : 0 < p.toReal) {θ : ℝ}
    (hθ : 0 < θ) (hθ' : θ < 1) (f : FiniteLp (ZMod N) ℝ p) :
    ∑ i, fractionalDifference N hp θ f i =
      (1 - cycleDamping N) ^ θ * ∑ i, f i := by
  have ha : Summable fun n => ‖diffCoeff θ n * cycleDamping N ^ n‖ := by
    apply (hasSum_abs_diffCoeff hθ hθ').summable.of_nonneg_of_le (fun n => norm_nonneg _)
    intro n
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (cycleDamping_pos N).le n)]
    exact mul_le_of_le_one_right (abs_nonneg _)
      (pow_le_one₀ (cycleDamping_pos N).le (cycleDamping_lt_one N).le)
  rw [fractionalDifference, sum_cycleConvolution hp _ _ ha, (hasSum_dampedDiffCoeff N).tsum_eq]


/-- Complex extension of the same fractional shift series. -/
def fractionalDifferenceComplex (hp : 0 < p.toReal) (θ : ℝ) :
    FiniteLp (ZMod N) ℂ p →L[ℂ] FiniteLp (ZMod N) ℂ p :=
  cycleConvolution hp (fun n => (n : ZMod N))
    (fun n => (↑(diffCoeff θ n * cycleDamping N ^ n : ℝ) : ℂ))

set_option maxHeartbeats 450000 in
/-- The character identity in (D7). -/
theorem fractionalDifferenceComplex_character (hp : 0 < p.toReal) {θ : ℝ}
    (hθ : 0 < θ) (hθ' : θ < 1) (u : ZMod N) :
    let e : FiniteLp (ZMod N) ℂ p := ⟨fun i => ZMod.stdAddChar (u * i), Memℓp.all _⟩
    fractionalDifferenceComplex N hp θ e =
      (1 - (cycleDamping N : ℂ) * ZMod.stdAddChar (-u)) ^ (θ : ℂ) • e := by
  let e : FiniteLp (ZMod N) ℂ p := ⟨fun i => ZMod.stdAddChar (u * i), Memℓp.all _⟩
  let ρ := cycleDamping N
  let z := (ρ : ℂ) * ZMod.stdAddChar (-u)
  have hz : ‖z‖ < 1 := by
    rw [show z = (ρ : ℂ) * ZMod.stdAddChar (-u) from rfl, norm_mul,
      ZMod.stdAddChar_apply, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (cycleDamping_pos N)]
    exact cycleDamping_lt_one N
  have hshift (n : ℕ) : cycleShift hp (n : ZMod N) e = (ZMod.stdAddChar (-u) ^ n) • e := by
    apply lp.ext
    funext i
    change ZMod.stdAddChar (u * (i - (n : ZMod N))) = ZMod.stdAddChar (-u) ^ n * ZMod.stdAddChar (u * i)
    rw [mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul, mul_comm,
      ← AddChar.map_nsmul_eq_pow]
    congr 1
    simp [nsmul_eq_mul, mul_comm]
  have ha : Summable fun n => ‖(↑(diffCoeff θ n * ρ ^ n : ℝ) : ℂ)‖ := by
    apply (hasSum_abs_diffCoeff hθ hθ').summable.of_nonneg_of_le (fun n => norm_nonneg _)
    intro n
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (pow_nonneg (cycleDamping_pos N).le n)]
    exact mul_le_of_le_one_right (abs_nonneg _)
      (pow_le_one₀ (cycleDamping_pos N).le (cycleDamping_lt_one N).le)
  have hs := hasSum_cycleConvolution_apply hp (fun n => (n : ZMod N)) _ ha e
  have hexp := (hasSum_multichoose_complex (-θ) hz).smul_const e
  rw [Complex.ofReal_neg, Complex.cpow_neg, one_div, inv_inv] at hexp
  change fractionalDifferenceComplex N hp θ e = (1 - z) ^ (θ : ℂ) • e
  rw [fractionalDifferenceComplex]
  apply hs.unique
  convert hexp using 1
  funext n
  rw [hshift, smul_smul]
  congr 1
  dsimp [z, diffCoeff]
  push_cast
  rw [mul_pow]
  ring


/-- Inverse-kernel entries after grouping the shift series by congruence class. -/
def periodizedInverseCoeff (θ : ℝ) (k : Fin N) : ℝ :=
  ∑' l : ℕ, inverseDiffCoeff θ (l * N + k.val) * cycleDamping N ^ (l * N + k.val)

theorem periodizedInverseCoeff_bounds {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1) (k : Fin N) :
    0 ≤ periodizedInverseCoeff N θ k ∧
      periodizedInverseCoeff N θ k ≤ ((k.val : ℝ) + 1) ^ (θ - 1) / (1 - Real.exp (-1)) := by
  let A := ((k.val : ℝ) + 1) ^ (θ - 1)
  let r := Real.exp (-1)
  have hrn : 0 < r := Real.exp_pos _
  have hrl : r < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hpow : cycleDamping N ^ N = r := by
    rw [cycleDamping, ← Real.exp_nat_mul, show (N : ℝ) * (-(1 : ℝ) / (N : ℝ)) = -1 by field_simp]
  let a (l : ℕ) := inverseDiffCoeff θ (l * N + k.val) * cycleDamping N ^ (l * N + k.val)
  have hnon (l : ℕ) : 0 ≤ a l :=
    mul_nonneg (inverseDiffCoeff_pos hθ _).le (pow_nonneg (cycleDamping_pos N).le _)
  have hbound (l : ℕ) : a l ≤ A * r ^ l := by
    have hg : inverseDiffCoeff θ (l * N + k.val) ≤ A := by
      refine (inverseDiffCoeff_le_rpow hθ hθ' _).trans
        (Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith))
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) l, Nat.cast_nonneg (α := ℝ) N]
    have hd : cycleDamping N ^ (l * N + k.val) ≤ r ^ l := by
      rw [pow_add, Nat.mul_comm l, pow_mul, hpow]
      exact mul_le_of_le_one_right (pow_nonneg hrn.le _)
        (pow_le_one₀ (cycleDamping_pos N).le (cycleDamping_lt_one N).le)
    exact mul_le_mul hg hd (pow_nonneg (cycleDamping_pos N).le _) (by dsimp [A]; positivity)
  have hs := summable_geometric_of_lt_one hrn.le hrl
  have hsr : Summable (fun l : ℕ => A * r ^ l) := hs.mul_left A
  have hsa := hsr.of_nonneg_of_le hnon hbound
  refine ⟨tsum_nonneg hnon, ?_⟩
  change (∑' l, a l) ≤ A / (1 - r)
  refine (hsa.tsum_le_tsum hbound hsr).trans_eq ?_
  rw [tsum_mul_left, tsum_geometric_of_lt_one hrn.le hrl, div_eq_mul_inv]


theorem inverseFractionalDifference_apply (hp : 0 < p.toReal) {θ : ℝ}
    (hθ : 0 < θ) (hθ' : θ < 1) (f : FiniteLp (ZMod N) ℝ p) (i : ZMod N) :
    inverseFractionalDifference N hp θ f i =
      ∑ k : Fin N, periodizedInverseCoeff N θ k * f (i - (k.val : ZMod N)) := by
  let a (n : ℕ) := inverseDiffCoeff θ n * cycleDamping N ^ n
  have hs := hasSum_cycleConvolution_apply hp (fun n => (n : ZMod N)) a
    (inverseDamping_norm_summable N hθ hθ') f
  have h := (lp.evalCLM ℝ (fun _ : ZMod N => ℝ) p i).hasSum hs
  let g (n : ℕ) := a n * f (i - (n : ZMod N))
  change HasSum g (inverseFractionalDifference N hp θ f i) at h
  let e := ((Nat.divModEquiv N).trans (Equiv.prodComm ℕ (Fin N))).symm
  have hne : Summable (fun t : Fin N × ℕ => g (e t)) :=
    e.summable_iff.mpr h.summable
  rw [← h.tsum_eq, ← e.tsum_eq g, hne.tsum_prod, tsum_fintype]
  refine Finset.sum_congr rfl fun k _ => ?_
  change (∑' l : ℕ, g (l * N + k.val)) = _
  have he (l : ℕ) : g (l * N + k.val) = a (l * N + k.val) * f (i - (k.val : ZMod N)) := by
    unfold g
    simp
  simp_rw [he, tsum_mul_right, periodizedInverseCoeff, a]

/-- The point evaluations in (D2), uniformly bounded in the cycle length. -/
theorem abs_le_fractionalDifference (hp : 0 < p.toReal) {q θ : ℝ}
    (hpq : p.toReal.HolderConjugate q) (hθ : 0 < θ) (hθp : θ < 1 / p.toReal) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) [NeZero N] (f : FiniteLp (ZMod N) ℝ p) (i : ZMod N),
      |f i| ≤ C * ‖fractionalDifference N hp θ f‖ := by
  have hq : 0 < q := hpq.symm.pos
  have hθ' : θ < 1 := hθp.trans ((div_lt_one hp).mpr hpq.lt)
  have hqneg : (θ - 1) * q < -1 := by
    have h := hpq.inv_add_inv_eq_one
    have ht : θ < 1 - 1 / q := by
      rw [one_div] at hθp ⊢
      linarith
    have hm := mul_lt_mul_of_pos_right ht hq
    rw [sub_mul, one_mul, one_div_mul_cancel hq.ne'] at hm
    linarith
  let M := 1 / (1 - Real.exp (-1))
  have hM : 0 < M := by
    apply div_pos zero_lt_one
    exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  let U (k : ℕ) := ((k : ℝ) + 1) ^ ((θ - 1) * q)
  have hsU : Summable U := by
    have H := Real.summable_nat_rpow.mpr hqneg
    have H' := (summable_nat_add_iff 1).2 H
    simpa [U, Nat.cast_succ] using H'
  have hU : 0 ≤ ∑' k, U k := tsum_nonneg fun k => Real.rpow_nonneg (by positivity) _
  let B := M ^ q * ∑' k, U k
  let C := B ^ (1 / q)
  have hB : 0 ≤ B := mul_nonneg (Real.rpow_nonneg hM.le _) hU
  refine ⟨C, Real.rpow_nonneg hB _, fun n _ f i => ?_⟩
  let g := fractionalDifference n hp θ f
  have hfg : inverseFractionalDifference n hp θ g = f := by
    change ((inverseFractionalDifference n hp θ * fractionalDifference n hp θ) f) = f
    rw [inverse_mul_fractionalDifference n hp hθ hθ', one_apply_eq_self]
  have hterm := inverseFractionalDifference_apply n hp hθ hθ' g i
  rw [hfg] at hterm
  rw [hterm]
  change _ ≤ C * ‖g‖
  have hkpos (k : Fin n) : 0 ≤ periodizedInverseCoeff n θ k :=
    (periodizedInverseCoeff_bounds n hθ hθ' k).1
  have hcoeff : ∑ k : Fin n, (periodizedInverseCoeff n θ k) ^ q ≤ B := by
    have hpoint (k : Fin n) : (periodizedInverseCoeff n θ k) ^ q ≤ M ^ q * U k.val := by
      have hk := (periodizedInverseCoeff_bounds n hθ hθ' k).2
      have hb : periodizedInverseCoeff n θ k ≤ M * ((k.val : ℝ) + 1) ^ (θ - 1) := by
        unfold M
        rw [one_div, mul_comm, ← div_eq_mul_inv]
        exact hk
      refine (Real.rpow_le_rpow (hkpos k) hb hq.le).trans_eq ?_
      rw [Real.mul_rpow hM.le (by positivity), ← Real.rpow_mul (by positivity)]
    calc
      _ ≤ ∑ k : Fin n, M ^ q * U k.val := Finset.sum_le_sum fun k _ => hpoint k
      _ = M ^ q * ∑ k ∈ Finset.range n, U k := by rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hsU.sum_le_tsum _ (fun k _ =>
        Real.rpow_nonneg (show 0 ≤ (k : ℝ) + 1 by positivity) _)) (Real.rpow_nonneg hM.le _)
  have hnorm : (∑ k : Fin n, |g (i - (k.val : ZMod n))| ^ p.toReal) ^ (1 / p.toReal) = ‖g‖ := by
    rw [lp.norm_eq_tsum_rpow hp, tsum_fintype]
    congr 1
    let E : Fin n ≃ ZMod n := (ZMod.finEquiv n).toEquiv.trans
      ((Equiv.neg (ZMod n)).trans (Equiv.addLeft i))
    have hE (k : Fin n) : E k = i - (k.val : ZMod n) := by
      have hk : (ZMod.finEquiv n) k = (k.val : ZMod n) := by
        cases n with
        | zero => exact Fin.elim0 k
        | succ n =>
          apply ZMod.val_injective
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt k.isLt]
          rfl
      change i + -((ZMod.finEquiv n) k) = _
      rw [hk, sub_eq_add_neg]
    simpa only [hE, Real.norm_eq_abs] using E.sum_comp (fun k => |g k| ^ p.toReal)
  calc
    _ ≤ ∑ k : Fin n, |periodizedInverseCoeff n θ k * g (i - (k.val : ZMod n))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k : Fin n, periodizedInverseCoeff n θ k * |g (i - (k.val : ZMod n))| := by
      exact Finset.sum_congr rfl fun k _ => by rw [abs_mul, abs_of_nonneg (hkpos k)]
    _ ≤ (∑ k : Fin n, periodizedInverseCoeff n θ k ^ q) ^ (1 / q) *
        (∑ k : Fin n, |g (i - (k.val : ZMod n))| ^ p.toReal) ^ (1 / p.toReal) :=
      Real.inner_le_Lp_mul_Lq_of_nonneg _ hpq.symm (fun k _ => hkpos k) (fun _ _ => abs_nonneg _)
    _ ≤ _ := by
      rw [hnorm]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow
        (Finset.sum_nonneg fun k _ => Real.rpow_nonneg (hkpos k) _) hcoeff (by positivity)) (norm_nonneg _)

end Fractional

end ShowcaseProofs.D
