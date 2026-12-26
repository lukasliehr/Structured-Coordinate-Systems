module

public import Lean_Code.ShowcaseProofs.A.GreedyCoefficients
public import Lean_Code.SchauderTranslates.Lp.DisjointNorm

@[expose] public section

/-! The finite-dimensional obstruction to a quasi-greedy translate basis below two. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology Function
open SchauderTranslates.LpConstruction (SupportedOn)

namespace ShowcaseProofs

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [Fact (1 ≤ p)] in
theorem norm_restrictLp_of_supported {I : Set ℝ} (hI : MeasurableSet I)
    {x : LebesgueLp 𝕜 p} (hx : SupportedOn x I) : ‖restrictLp I x‖ = ‖x‖ := by
  have he : I.indicator x =ᵐ[volume] x := by
    filter_upwards [hx] with t ht
    by_cases hi : t ∈ I
    · simp [hi]
    · simp [hi, ht hi]
  rw [Lp.norm_def, eLpNorm_congr_ae (restrictLp_ae I x),
    ← eLpNorm_indicator_eq_eLpNorm_restrict hI.nullMeasurableSet, eLpNorm_congr_ae he, Lp.norm_def]

/-- A positive-length interval supports a nonzero vector annihilated by the first N coordinates. -/
theorem exists_supported_annihilator (hp0 : p ≠ 0) (hpf : p ≠ ∞)
    (b : SchauderBasis 𝕜 (LebesgueLp 𝕜 p)) (N : ℕ) {a u : ℝ} (hau : a < u) :
    ∃ x : LebesgueLp 𝕜 p, x ≠ 0 ∧ SupportedOn x (Ico a u) ∧
      ∀ i < N, b.coord i x = 0 := by
  classical
  let d : ℝ := (u - a) / (N + 1)
  have hd : 0 < d := div_pos (sub_pos.mpr hau) (by positivity)
  let c (i : ℕ) := a + i * d
  have hc : StrictMono c := by
    intro i j hij
    have hijR : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
    exact add_lt_add_right (mul_lt_mul_of_pos_right hijR hd) _
  have hc0 : c 0 = a := by simp [c]
  have hclast : c (N + 1) = u := by
    have hn : (↑N + 1 : ℝ) ≠ 0 := by positivity
    simp only [c, Nat.cast_add, Nat.cast_one, d]
    field_simp
    ring
  let J (i : Fin (N + 1)) := Ico (c i) (c (i.val + 1))
  have hJ (i : Fin (N + 1)) : J i ⊆ Ico a u := by
    apply Ico_subset_Ico
    · rw [← hc0]
      exact hc.monotone (Nat.zero_le _)
    · rw [← hclast]
      exact hc.monotone (by omega)
  have hdis : Pairwise (Disjoint on J) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro t hi hj
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    rcases lt_or_gt_of_ne hne with h | h
    · exact (not_lt_of_ge ((hc.monotone h).trans hj.1)) hi.2
    · exact (not_lt_of_ge ((hc.monotone h).trans hi.1)) hj.2
  have hJm (i : Fin (N + 1)) : (volume : Measure ℝ) (J i) ≠ ∞ := by
    change volume (Ico (c i) (c (i.val + 1))) ≠ ∞
    rw [Real.volume_Ico]
    exact ENNReal.ofReal_ne_top
  let e (i : Fin (N + 1)) : LebesgueLp 𝕜 p :=
    indicatorConstLp p measurableSet_Ico (hJm i) 1
  have he (i : Fin (N + 1)) : SupportedOn (e i) (J i) := indicatorConstLp_coeFn_notMem
  have henorm (i : Fin (N + 1)) : 0 < ‖e i‖ := by
    have hji : 0 < c (i.val + 1) - c i := sub_pos.mpr (hc (Nat.lt_succ_self _))
    unfold e
    rw [norm_indicatorConstLp hp0 hpf, norm_one, one_mul, measureReal_def,
      Real.volume_Ico, ENNReal.toReal_ofReal hji.le]
    exact Real.rpow_pos_of_pos hji _
  let U := Fintype.linearCombination 𝕜 e
  let C : LebesgueLp 𝕜 p →ₗ[𝕜] (Fin N → 𝕜) :=
    LinearMap.pi fun i : Fin N => (b.coord i.val).toLinearMap
  let A := C.comp U
  have hdim := LinearMap.finrank_range_add_finrank_ker A
  have hr := Submodule.finrank_le A.range
  rw [Module.finrank_pi, Fintype.card_fin] at hr hdim
  have hk : A.ker ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hdim
    omega
  obtain ⟨v, hv, hv0⟩ := A.ker.ne_bot_iff.mp hk
  have hsv (i : Fin (N + 1)) : SupportedOn (v i • e i) (J i) := by
    filter_upwards [he i, Lp.coeFn_smul (v i) (e i)] with t ht hs hmem
    simp [hs, ht hmem]
  have hpower : ‖U v‖ ^ p.toReal = ∑ i, ‖v i • e i‖ ^ p.toReal := by
    rw [Fintype.linearCombination_apply]
    exact SchauderTranslates.LpConstruction.norm_finset_sum_rpow _ _ hp0 hpf
      (fun i _ j _ hij => (hsv i).ae_disjoint (hsv j) (hdis hij))
  have hUv : U v ≠ 0 := by
    intro hz
    have hp := ENNReal.toReal_ne_zero.mpr ⟨hp0, hpf⟩
    rw [hz, norm_zero, Real.zero_rpow hp] at hpower
    apply hv0
    funext i
    have hz' := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => Real.rpow_nonneg (norm_nonneg (v j • e j)) _)).mp hpower.symm i
      (Finset.mem_univ i)
    rw [norm_smul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)] at hz'
    rcases mul_eq_zero.mp hz' with h | h
    · by_contra hi
      exact (ne_of_gt (Real.rpow_pos_of_pos (norm_pos_iff.mpr hi) _)) h
    · exact False.elim ((ne_of_gt (Real.rpow_pos_of_pos (henorm i) _)) h)
  refine ⟨U v, hUv, ?_, ?_⟩
  · rw [Fintype.linearCombination_apply]
    exact SupportedOn.finset_sum _ _ (fun i _ => (hsv i).mono (hJ i))
  · intro i hi
    exact congrFun (LinearMap.mem_ker.mp hv) (⟨i, hi⟩ : Fin N)

/-- A uniform contraction on all finite tails over an interval contradicts completeness. -/
theorem no_contracting_restriction_tail (hp0 : p ≠ 0) (hpf : p ≠ ∞)
    (b : SchauderBasis 𝕜 (LebesgueLp 𝕜 p)) (N : ℕ) {a u D : ℝ} (hau : a < u) (hD : D < 1)
    (hbound : ∀ (s : Finset ℕ) (z : ℕ → 𝕜), (∀ n ∈ s, N ≤ n) →
      ‖restrictLp (Ico a u) (∑ i ∈ s, z i • b i)‖ ≤ D * ‖∑ i ∈ s, z i • b i‖) :
    False := by
  obtain ⟨x, hx0, hxs, hxc⟩ := exists_supported_annihilator hp0 hpf b N hau
  let R := restrictLp (𝕜 := 𝕜) (p := p) (Ico a u)
  have hrx : ‖R x‖ = ‖x‖ := norm_restrictLp_of_supported measurableSet_Ico hxs
  have hpfx (M : ℕ) : b.proj M x =
      ∑ i ∈ (Finset.range M).filter (N ≤ ·), b.coord i x • b i := by
    rw [SchauderBasis.proj_apply, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs with h
    · rfl
    · rw [hxc i (lt_of_not_ge h), zero_smul]
  have hM (M : ℕ) : ‖R (b.proj M x)‖ ≤ D * ‖b.proj M x‖ := by
    rw [hpfx]
    exact hbound _ _ (fun n hn => (Finset.mem_filter.mp hn).2)
  have hR (M : ℕ) : ‖x‖ ≤ ‖x - b.proj M x‖ + D * ‖b.proj M x‖ := by
    calc
      ‖x‖ = ‖R (x - b.proj M x) + R (b.proj M x)‖ := by rw [← map_add, sub_add_cancel, hrx]
      _ ≤ ‖R (x - b.proj M x)‖ + ‖R (b.proj M x)‖ := norm_add_le _ _
      _ ≤ ‖x - b.proj M x‖ + D * ‖b.proj M x‖ :=
        add_le_add (norm_restrictLp_le _ _) (hM M)
  have hpfxConv := StructuredBases.tendsto_expansion b x
  simp only [← SchauderBasis.proj_apply] at hpfxConv
  have hxconst : Tendsto (fun _ : ℕ => x) atTop (𝓝 x) := tendsto_const_nhds
  have hlim := ((hxconst.sub hpfxConv).norm).add (hpfxConv.norm.const_mul D)
  have h := le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hR
  simp only [sub_self, norm_zero, zero_add] at h
  have := (mul_lt_mul_of_pos_right hD (norm_pos_iff.mpr hx0))
  linarith


private theorem sum_le_tsum_tail {f : ℕ → ℝ} (hf : Summable f) (hf0 : ∀ i, 0 ≤ f i)
    {s : Finset ℕ} {N : ℕ} (hs : ∀ i ∈ s, N ≤ i) :
    ∑ i ∈ s, f i ≤ ∑' k, f (k + N) := by
  let S := s.image (fun i => i - N)
  have hinj : Set.InjOn (fun i => i - N) (↑s : Set ℕ) := by
    intro i hi j hj hij
    have h₁ := hs i hi
    have h₂ := hs j hj
    change i - N = j - N at hij
    omega
  have ht := (summable_nat_add_iff N).mpr hf
  refine le_trans ?_ (ht.sum_le_tsum S (fun i _ => hf0 _))
  change _ ≤ ∑ k ∈ s.image (fun i => i - N), f (k + N)
  rw [Finset.sum_image hinj]
  exact Finset.sum_le_sum (fun i hi => by rw [Nat.sub_add_cancel (hs i hi)])

private theorem exists_small_tail (f : ℕ → ℝ) {r : ℝ} (hr : 0 < r) (H : ℝ) :
    ∃ N, H * (∑' k, f (k + N)) ^ (1 / r) < 1 := by
  have hz : (0 : ℝ) ^ (1 / r) = 0 := Real.zero_rpow (by positivity)
  have hpow := (Real.continuousAt_rpow_const 0 (1 / r) (.inr (by positivity))).tendsto.comp
    (tendsto_sum_nat_add f)
  have hlimit := hpow.const_mul H
  rw [hz, mul_zero] at hlimit
  exact ((tendsto_order.mp hlimit).2 1 zero_lt_one).exists

private theorem norm_restrictLp_sum_le (I : Set ℝ) (b : ℕ → LebesgueLp 𝕜 p)
    (s : Finset ℕ) (z : ℕ → 𝕜) :
    ‖restrictLp I (∑ i ∈ s, z i • b i)‖ ≤ ∑ i ∈ s, ‖z i‖ * ‖restrictLp I (b i)‖ := by
  rw [map_sum]
  simpa only [map_smul, norm_smul] using norm_sum_le s (fun i => restrictLp I (z i • b i))

/-- The obstruction holds at p = 1 and throughout the open range 1 < p < 2. -/
theorem no_quasiGreedy_translate_basis (hp : p < 2)
    (g : LebesgueLp 𝕜 p) (lam : ℕ → ℝ) (b : SchauderBasis 𝕜 (LebesgueLp 𝕜 p))
    (ht : IsTranslateBasis b g lam) : ¬ IsQuasiGreedy b := by
  intro hqg
  have hp1 : 1 ≤ p := Fact.out
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le hp1)
  have hpf : p ≠ ∞ := ne_of_lt (hp.trans (by norm_num))
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hpf
  obtain ⟨δ, hδ, hsep⟩ := separatedShifts hpf g lam b ht hqg
  obtain ⟨Q, hQ, hgreedy⟩ := hqg
  have hQ0 : 0 ≤ Q := zero_le_one.trans hQ
  let I := Ico 0 (0 + δ / 2)
  let mass (i : ℕ) := ‖restrictLp I (b i)‖
  let f (i : ℕ) := mass i ^ p.toReal
  have hf : Summable f := summable_localMass hp0 hpf g lam b ht hsep 0
  have hf0 (i : ℕ) : 0 ≤ f i := Real.rpow_nonneg (norm_nonneg _) _
  have hI : 0 < 0 + δ / 2 := by linarith
  have hnorm (n : ℕ) : ‖b n‖ = ‖g‖ :=
    (congrArg norm (isTranslateBasis_iff.mp ht n)).trans (norm_translate _ _)
  have hg : 0 < ‖g‖ := by
    rw [← hnorm 0]
    exact norm_pos_iff.mpr (StructuredBases.basis_ne_zero b 0)
  rcases hp1.eq_or_lt with heq | hlt
  · have hreal : p.toReal = 1 := by rw [← heq, ENNReal.toReal_one]
    obtain ⟨N, hN⟩ := exists_small_tail f hpr (Q / ‖g‖)
    refine no_contracting_restriction_tail hp0 hpf b N hI hN (fun s z hs => ?_)
    let x := ∑ i ∈ s, z i • b i
    have hf_eq (i : ℕ) : f i = mass i := by simp [f, hreal]
    have ht0 := sum_le_tsum_tail hf hf0 hs
    have ht : ∑ i ∈ s, mass i ≤ ∑' k, f (k + N) := by simpa only [hf_eq] using ht0
    have hnonneg : 0 ≤ (Q / ‖g‖) * ‖x‖ := mul_nonneg (div_nonneg hQ0 hg.le) (norm_nonneg _)
    calc
      ‖restrictLp I x‖ ≤ ∑ i ∈ s, ‖z i‖ * mass i := norm_restrictLp_sum_le I b s z
      _ ≤ ∑ i ∈ s, ((Q / ‖g‖) * ‖x‖) * mass i :=
        Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_right
          (maxCoeff_bound b Q ‖g‖ hg hgreedy hnorm s z i hi) (norm_nonneg _))
      _ ≤ _ := by
        rw [← Finset.mul_sum, hreal, div_one, Real.rpow_one]
        simpa only [mul_assoc, mul_comm ‖x‖] using mul_le_mul_of_nonneg_left ht hnonneg
  · have hr1 : 1 < p.toReal := by
      simpa using (ENNReal.toReal_lt_toReal (by norm_num) hpf).mpr hlt
    have hr2 : p.toReal < 2 := by
      simpa using (ENNReal.toReal_lt_toReal hpf (by norm_num)).mpr hp
    let q := Real.conjExponent p.toReal
    have hpq : p.toReal.HolderConjugate q := Real.HolderConjugate.conjExponent hr1
    have hqr : 1 < q / p.toReal := by
      have he : q / p.toReal = 1 / (p.toReal - 1) := by
        rw [hpq.conjugate_eq]
        field_simp [hpr.ne', (sub_pos.mpr hr1).ne']
      rw [he, one_lt_div₀ (sub_pos.mpr hr1)]
      linarith
    obtain ⟨a, ha⟩ := exists_pos_localMass hp0 hpf g (norm_pos_iff.mp hg) hδ
    obtain ⟨H, hH, hcoeff⟩ := exists_lqCoeffBound b hpr hqr hQ0 (by linarith : 0 ≤ 2 * Q + 1)
      ha hgreedy (constantModulus_lower hp0 hpf g lam b ht Q hgreedy hsep a)
    obtain ⟨N, hN⟩ := exists_small_tail f hpr H
    refine no_contracting_restriction_tail hp0 hpf b N hI hN (fun s z hs => ?_)
    let x := ∑ i ∈ s, z i • b i
    have hmass := sum_le_tsum_tail hf hf0 hs
    have hms : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg (fun i _ => hf0 i)
    have htail := Real.rpow_le_rpow hms hmass (one_div_nonneg.mpr hpr.le)
    calc
      ‖restrictLp I x‖ ≤ ∑ i ∈ s, ‖z i‖ * mass i := norm_restrictLp_sum_le I b s z
      _ ≤ (∑ i ∈ s, ‖z i‖ ^ q) ^ (1 / q) * (∑ i ∈ s, f i) ^ (1 / p.toReal) :=
        Real.inner_le_Lp_mul_Lq_of_nonneg s hpq.symm
          (fun i _ => norm_nonneg (z i)) (fun i _ => norm_nonneg (restrictLp I (b i)))
      _ ≤ (H * ‖x‖) * (∑' k, f (k + N)) ^ (1 / p.toReal) :=
        mul_le_mul (hcoeff s z) htail (Real.rpow_nonneg hms _) (mul_nonneg hH (norm_nonneg x))
      _ = _ := by change (H * ‖x‖) * _ = (H * _) * ‖x‖; ac_rfl

end ShowcaseProofs
