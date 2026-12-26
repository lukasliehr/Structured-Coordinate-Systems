module

public import Lean_Code.ShowcaseProofs.Basic
public import Lean_Code.PositiveBiorthogonal.MeshDensity
public import Lean_Code.SchauderTranslates.Lp.StepFunctions
public import Lean_Code.SchauderTranslates.Lp.LpSupportedSubmodule

@[expose] public section

/-! # The local Haar increment and prefix estimates -/

noncomputable section

open Filter MeasureTheory
open scoped BigOperators ENNReal Topology

namespace ShowcaseProofs

/-- The midpoint power inequality for the two values created by a Haar split. -/
theorem haar_midpoint_rpow {r : ℝ} (hr : 2 ≤ r) (u v : ℂ) :
    ‖u‖ ^ r + ‖v‖ ^ r ≤ (‖u + v‖ ^ r + ‖u - v‖ ^ r) / 2 := by
  have he : 1 ≤ r / 2 := by linarith
  have hpow (x : ℂ) : (‖x‖ ^ (2 : ℕ)) ^ (r / 2) = ‖x‖ ^ r := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    norm_num
    ring_nf
  have hsum :
      (1 / 2 : ℝ) * ‖u + v‖ ^ (2 : ℕ) + (1 / 2 : ℝ) * ‖u - v‖ ^ (2 : ℕ) =
        ‖u‖ ^ (2 : ℕ) + ‖v‖ ^ (2 : ℕ) := by
    linarith [parallelogram_law_with_norm ℂ u v]
  have hconv := (convexOn_rpow he).2
    (show ‖u + v‖ ^ (2 : ℕ) ∈ Set.Ici (0 : ℝ) from Set.mem_Ici.mpr (sq_nonneg ‖u + v‖))
    (show ‖u - v‖ ^ (2 : ℕ) ∈ Set.Ici (0 : ℝ) from Set.mem_Ici.mpr (sq_nonneg ‖u - v‖))
    (show 0 ≤ (1 / 2 : ℝ) by norm_num) (show 0 ≤ (1 / 2 : ℝ) by norm_num)
    (by norm_num)
  simp only [smul_eq_mul, hsum, hpow] at hconv
  have hadd := Real.add_rpow_le_rpow_add
    (a := ‖u‖ ^ (2 : ℕ)) (b := ‖v‖ ^ (2 : ℕ)) (by positivity) (by positivity) he
  rw [hpow, hpow] at hadd
  linarith

open PositiveBiorthogonal
open SchauderTranslates.LpConstruction (integral_norm_rpow integrable_norm_rpow norm_add_rpow_of_ae_disjoint)

/-- Bisect a positive interval cell. -/
def midpointSplit (D : IntervalCell) : IntervalSplit where
  parent := D
  point := (D.left + D.right) / 2
  left_lt := by linarith [D.proper]
  right_lt := by linarith [D.proper]

theorem midpointSplit_child_lengths (D : IntervalCell) :
    (midpointSplit D).leftChild.length = (midpointSplit D).rightChild.length := by
  dsimp [midpointSplit, IntervalSplit.leftChild, IntervalSplit.rightChild, IntervalCell.length]
  ring

/-- A midpoint split increases the norm power by at least the mass of its
signed increment. The old value is constant on the parent cell. -/
theorem haar_midpoint_lp_increment {p : ℝ≥0∞} (hp : 2 ≤ p.toReal) (hp0 : p ≠ 0)
    (hpfin : p ≠ ∞) (S : IntervalSplit) (hmid : S.leftChild.length = S.rightChild.length)
    (F G : LebesgueLp ℂ p) (u v : ℂ)
    (hF : ∀ᵐ x ∂volume, x ∈ S.parent.carrier → F x = u)
    (hGleft : ∀ᵐ x ∂volume, x ∈ S.leftChild.carrier → G x = u + v)
    (hGright : ∀ᵐ x ∂volume, x ∈ S.rightChild.carrier → G x = u - v)
    (houtside : ∀ᵐ x ∂volume, x ∉ S.parent.carrier → F x = G x) :
    ‖F‖ ^ p.toReal + S.parent.length * ‖v‖ ^ p.toReal ≤ ‖G‖ ^ p.toReal := by
  have hhalf : S.leftChild.length = S.parent.length / 2 := by
    linarith [S.lengths_add]
  have hcell (D : IntervalCell) (X : LebesgueLp ℂ p) (z : ℂ)
      (hz : ∀ᵐ x ∂volume, x ∈ D.carrier → X x = z) :
      (∫ x in D.carrier, ‖X x‖ ^ p.toReal ∂volume) = D.length * ‖z‖ ^ p.toReal := by
    rw [setIntegral_congr_ae D.measurable (hz.mono fun x hx hm => by rw [hx hm]),
      setIntegral_const, D.volume_real, smul_eq_mul]
  have hparent (X : LebesgueLp ℂ p) (z₁ z₂ : ℂ)
      (hl : ∀ᵐ x ∂volume, x ∈ S.leftChild.carrier → X x = z₁)
      (hr : ∀ᵐ x ∂volume, x ∈ S.rightChild.carrier → X x = z₂) :
      (∫ x in S.parent.carrier, ‖X x‖ ^ p.toReal ∂volume) =
        S.parent.length * ((‖z₁‖ ^ p.toReal + ‖z₂‖ ^ p.toReal) / 2) := by
    have hInt := integrable_norm_rpow X hp0 hpfin
    rw [← S.children_union,
      setIntegral_union S.children_disjoint S.rightChild.measurable
        hInt.integrableOn hInt.integrableOn,
      hcell _ X z₁ hl, hcell _ X z₂ hr, ← hmid, hhalf]
    ring
  have hout :
      (∫ x in S.parent.carrierᶜ, ‖F x‖ ^ p.toReal ∂volume) =
        ∫ x in S.parent.carrierᶜ, ‖G x‖ ^ p.toReal ∂volume :=
    setIntegral_congr_ae S.parent.measurable.compl (houtside.mono fun _ hx hm => by rw [hx hm])
  rw [← integral_norm_rpow F hp0 hpfin, ← integral_norm_rpow G hp0 hpfin,
    ← integral_add_compl S.parent.measurable (integrable_norm_rpow F hp0 hpfin),
    ← integral_add_compl S.parent.measurable (integrable_norm_rpow G hp0 hpfin),
    hcell S.parent F u hF, hparent G (u + v) (u - v) hGleft hGright, hout]
  have hincrement := mul_le_mul_of_nonneg_left (haar_midpoint_rpow hp u v) S.parent.length_pos.le
  linarith only [hincrement, mul_add S.parent.length (‖u‖ ^ p.toReal) (‖v‖ ^ p.toReal)]

/-- Haar vector with the Lᵖ normalization for a midpoint split. -/
def normalizedHaar {p : ℝ≥0∞} (S : IntervalSplit) : LebesgueLp ℂ p :=
  ((S.parent.length ^ (-1 / p.toReal) : ℝ) : ℂ) •
    (S.leftChild.indicator - S.rightChild.indicator : LebesgueLp ℂ p)

/-- The interval indicator used by the averaging library represents a bounded
half-open real step in the compact-step space. -/
theorem intervalCell_indicator_isCompactStep {p : ℝ≥0∞} (D : IntervalCell) :
    SchauderTranslates.LpConstruction.IsCompactStep p (D.indicator : LebesgueLp ℂ p) := by
  classical
  open SchauderTranslates.LpConstruction in
  have heq : (D.indicator : LebesgueLp ℂ p) = intervalAtom p (D.left, D.right) := by
    apply Lp.ext
    filter_upwards [D.coe_indicator (𝕜 := ℂ) (p := p), intervalAtom_ae p (D.left, D.right),
      Ico_ae_eq_Ioc (μ := (volume : Measure ℝ)) (a := D.left) (b := D.right)]
      with x hD hstep hboundary
    change (x ∈ Set.Ico D.left D.right) = (x ∈ D.carrier) at hboundary
    rw [hD, hstep, Set.indicator_apply, Set.indicator_apply]
    simp only [hboundary]
  rw [heq]
  exact SchauderTranslates.LpConstruction.intervalAtom_isCompactStep p _

theorem normalizedHaar_isCompactStep {p : ℝ≥0∞} (S : IntervalSplit) :
    SchauderTranslates.LpConstruction.IsCompactStep p (normalizedHaar S) := by
  unfold normalizedHaar
  change SchauderTranslates.LpConstruction.IsCompactStep p
    (algebraMap ℝ ℂ (S.parent.length ^ (-1 / p.toReal)) • _)
  rw [algebraMap_smul]
  exact (SchauderTranslates.LpConstruction.stepSpace p).smul_mem _
    ((SchauderTranslates.LpConstruction.stepSpace p).sub_mem
      (intervalCell_indicator_isCompactStep S.leftChild)
      (intervalCell_indicator_isCompactStep S.rightChild))

private theorem normalizedHaar_ae {p : ℝ≥0∞} (S : IntervalSplit) :
    ∀ᵐ x ∂volume, normalizedHaar (p := p) S x =
      ((S.parent.length ^ (-1 / p.toReal) : ℝ) : ℂ) *
        ((S.leftChild.carrier.indicator (fun _ => (1 : ℂ))) x -
          (S.rightChild.carrier.indicator (fun _ => (1 : ℂ))) x) := by
  unfold normalizedHaar
  filter_upwards [Lp.coeFn_smul ((S.parent.length ^ (-1 / p.toReal) : ℝ) : ℂ)
      (S.leftChild.indicator - S.rightChild.indicator : LebesgueLp ℂ p),
    Lp.coeFn_sub (S.leftChild.indicator : LebesgueLp ℂ p) S.rightChild.indicator,
    S.leftChild.coe_indicator (𝕜 := ℂ) (p := p), S.rightChild.coe_indicator (𝕜 := ℂ) (p := p)]
    with x hsmul hsub hleft hright
  rw [hsmul, Pi.smul_apply, smul_eq_mul, hsub, Pi.sub_apply, hleft, hright]

/-- A midpoint Haar wave with coefficient `a` adds at least `‖a‖ ^ p.toReal`
to the norm power of a partial synthesis constant on the cell being split. -/
theorem norm_add_normalizedHaar_rpow {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 2 ≤ p.toReal) (hpfin : p ≠ ∞) (S : IntervalSplit)
    (hmid : S.leftChild.length = S.rightChild.length)
    (F : LebesgueLp ℂ p) (u a : ℂ)
    (hF : ∀ᵐ x ∂volume, x ∈ S.parent.carrier → F x = u) :
    ‖F‖ ^ p.toReal + ‖a‖ ^ p.toReal ≤ ‖F + a • normalizedHaar S‖ ^ p.toReal := by
  have hpR : 0 < p.toReal := by linarith
  have hp0 : p ≠ 0 := by intro h; subst p; simp at hpR
  let c : ℝ := S.parent.length ^ (-1 / p.toReal)
  let G := F + a • normalizedHaar (p := p) S
  have hG :
      ∀ᵐ x ∂volume, G x = F x + (a * (c : ℂ)) *
        ((S.leftChild.carrier.indicator (fun _ => (1 : ℂ))) x -
          (S.rightChild.carrier.indicator (fun _ => (1 : ℂ))) x) := by
    filter_upwards [Lp.coeFn_add F (a • normalizedHaar S),
      Lp.coeFn_smul a (normalizedHaar (p := p) S), normalizedHaar_ae (p := p) S]
      with x hsum hsmul hwave
    change ((F + a • normalizedHaar S : LebesgueLp ℂ p) : ℝ → ℂ) x = _
    rw [hsum, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hwave, mul_assoc]
  have hleft : ∀ᵐ x ∂volume, x ∈ S.leftChild.carrier → G x = u + a * (c : ℂ) := by
    filter_upwards [hG, hF] with x hx hFx hmem
    have hnot := Set.disjoint_left.mp S.children_disjoint hmem
    rw [hx, hFx (S.left_subset hmem)]
    simp [hmem, hnot]
  have hright : ∀ᵐ x ∂volume, x ∈ S.rightChild.carrier → G x = u - a * (c : ℂ) := by
    filter_upwards [hG, hF] with x hx hFx hmem
    have hnot := Set.disjoint_left.mp S.children_disjoint.symm hmem
    rw [hx, hFx (S.right_subset hmem)]
    simp [hmem, hnot, sub_eq_add_neg]
  have houtside : ∀ᵐ x ∂volume, x ∉ S.parent.carrier → F x = G x := by
    filter_upwards [hG] with x hx hnot
    rw [hx]
    have hl : x ∉ S.leftChild.carrier := fun h => hnot (S.left_subset h)
    have hr : x ∉ S.rightChild.carrier := fun h => hnot (S.right_subset h)
    simp [hl, hr]
  have hmass : S.parent.length * ‖a * (c : ℂ)‖ ^ p.toReal = ‖a‖ ^ p.toReal := by
    have hc : 0 ≤ c := Real.rpow_nonneg S.parent.length_pos.le _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc,
      Real.mul_rpow (norm_nonneg _) hc]
    dsimp [c]
    rw [← Real.rpow_mul S.parent.length_pos.le, div_mul_cancel₀ _ hpR.ne', Real.rpow_neg_one,
      mul_left_comm, mul_inv_cancel₀ S.parent.length_pos.ne', mul_one]
  have h := haar_midpoint_lp_increment hp hp0 hpfin S hmid F G u (a * (c : ℂ))
    hF hleft hright houtside
  rwa [hmass] at h

/-- The absolute value of the normalized wave is constant on the parent cell,
which gives unit norm. -/
theorem norm_normalizedHaar {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp0 : p ≠ 0) (hpfin : p ≠ ∞)
    (S : IntervalSplit) : ‖normalizedHaar (p := p) S‖ = 1 := by
  have hpR := ENNReal.toReal_pos hp0 hpfin
  have hnorm (D : IntervalCell) :
      ‖(D.indicator : LebesgueLp ℂ p)‖ ^ p.toReal = D.length := by
    rw [D.indicator_norm hp0 hpfin, one_div, Real.rpow_inv_rpow D.length_pos.le hpR.ne']
  have hdis : ∀ᵐ x ∂volume, (S.leftChild.indicator : LebesgueLp ℂ p) x = 0 ∨
      ((-S.rightChild.indicator : LebesgueLp ℂ p) : ℝ → ℂ) x = 0 := by
    filter_upwards [S.leftChild.coe_indicator (𝕜 := ℂ) (p := p),
      S.rightChild.coe_indicator (𝕜 := ℂ) (p := p),
      Lp.coeFn_neg (S.rightChild.indicator : LebesgueLp ℂ p)] with x hl hr hneg
    by_cases h : x ∈ S.leftChild.carrier
    · have hright := Set.disjoint_left.mp S.children_disjoint h
      right
      rw [hneg, Pi.neg_apply, hr]
      simp [hright]
    · left
      simp [hl, h]
  apply (Real.rpow_left_inj (norm_nonneg _) (by norm_num) hpR.ne').mp
  rw [normalizedHaar, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg S.parent.length_pos.le _),
    Real.mul_rpow (Real.rpow_nonneg S.parent.length_pos.le _) (norm_nonneg _),
    sub_eq_add_neg, norm_add_rpow_of_ae_disjoint _ _ hp0 hpfin hdis, norm_neg,
    hnorm, hnorm, S.lengths_add, ← Real.rpow_mul S.parent.length_pos.le,
    div_mul_cancel₀ _ hpR.ne', Real.rpow_neg_one, inv_mul_cancel₀ S.parent.length_pos.ne',
    Real.one_rpow]

private theorem normalizedHaar_const_of_separated {p : ℝ≥0∞}
    (S T : IntervalSplit) (hST : SplitSeparated S T) :
    ∃ z : ℂ, ∀ᵐ x ∂volume, x ∈ T.parent.carrier → (normalizedHaar (p := p) S) x = z := by
  let c : ℂ := ((S.parent.length ^ (-1 / p.toReal) : ℝ) : ℂ)
  rcases hST with hdis | hleft | hright
  · refine ⟨0, (normalizedHaar_ae (p := p) S).mono fun x hx hmem => ?_⟩
    have hn := Set.disjoint_left.mp hdis.symm hmem
    have hl : x ∉ S.leftChild.carrier := fun h => hn (S.left_subset h)
    have hr : x ∉ S.rightChild.carrier := fun h => hn (S.right_subset h)
    simp [hx, hl, hr]
  · refine ⟨c, (normalizedHaar_ae (p := p) S).mono fun x hx hmem => ?_⟩
    have hl := hleft hmem
    have hr := Set.disjoint_left.mp S.children_disjoint hl
    simp [hx, hl, hr, c]
  · refine ⟨-c, (normalizedHaar_ae (p := p) S).mono fun x hx hmem => ?_⟩
    have hr := hright hmem
    have hl := Set.disjoint_left.mp S.children_disjoint.symm hr
    simp [hx, hl, hr, c]

private theorem refinementTrace_indices_succ {N : ℕ} (j : Fin N) :
    Finset.univ.filter (fun i : Fin N => i.val < j.succ.val) =
      insert j (Finset.univ.filter (fun i : Fin N => i.val < j.castSucc.val)) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ,
    Finset.mem_insert, Fin.val_castSucc, Fin.ext_iff]
  omega

/-- The lower coefficient estimate for a finite sequence of midpoint Haar splits,
with an arbitrary cellwise initial component. -/
theorem refinementTrace_haar_lower {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 2 ≤ p.toReal) (hpfin : p ≠ ∞) {N : ℕ} (T : RefinementTrace N)
    (hmid : ∀ i, (T.split i).leftChild.length = (T.split i).rightChild.length)
    (F : LebesgueLp ℂ p) (hF : (T.state 0).Cellwise F) (a : Fin N → ℂ)
    (k : Fin (N + 1)) :
    ‖F‖ ^ p.toReal + ∑ i ∈ Finset.univ.filter (fun i : Fin N => i.val < k.val), ‖a i‖ ^ p.toReal ≤
      ‖F + ∑ i ∈ Finset.univ.filter (fun i : Fin N => i.val < k.val),
        a i • normalizedHaar (T.split i)‖ ^ p.toReal := by
  classical
  induction k using Fin.induction with
  | zero => simp
  | succ j ih =>
    let earlier := Finset.univ.filter (fun i : Fin N => i.val < j.val)
    let wave := fun i : Fin N => a i • normalizedHaar (p := p) (T.split i)
    let G := F + ∑ i ∈ earlier, wave i
    have hG : ∃ u : ℂ, ∀ᵐ x ∂volume, x ∈ (T.split j).parent.carrier → G x = u := by
      obtain ⟨c, hFc⟩ := hF
      obtain ⟨l, hl⟩ :=
        T.monotone_refines 0 j.castSucc (Fin.zero_le _) (T.index j)
      rw [← T.parent] at hl
      have hFcst : ∀ᵐ x ∂volume, x ∈ (T.split j).parent.carrier → F x = c l := by
        rw [hFc]
        filter_upwards [(T.state 0).cell_sum_coe (p := p) c] with x hx hm
        rw [hx]
        exact (T.state 0).cell_sum_on_cell c l x (hl hm)
      have hwcst (i : Fin N) :
          ∃ z : ℂ, i ∈ earlier →
            ∀ᵐ x ∂volume, x ∈ (T.split j).parent.carrier → wave i x = z := by
        by_cases hi : i ∈ earlier
        · have hij : i < j := by simpa [earlier] using hi
          obtain ⟨z, hz⟩ := normalizedHaar_const_of_separated (p := p) _ _ (T.separated i j hij)
          refine ⟨a i * z, fun _ => ?_⟩
          filter_upwards [Lp.coeFn_smul (a i) (normalizedHaar (p := p) (T.split i)), hz]
            with x hx hconst hm
          change ((a i • normalizedHaar (T.split i) : LebesgueLp ℂ p) : ℝ → ℂ) x = _
          rw [hx, Pi.smul_apply, smul_eq_mul, hconst hm]
        · exact ⟨0, fun h => (hi h).elim⟩
      choose z hz using hwcst
      have hconst : ∀ᵐ x ∂volume, ∀ i ∈ earlier, x ∈ (T.split j).parent.carrier →
          wave i x = z i := by
        simpa only [Filter.eventually_all_finset] using hz
      refine ⟨c l + ∑ i ∈ earlier, z i, ?_⟩
      filter_upwards [Lp.coeFn_add F (∑ i ∈ earlier, wave i),
        Lp.coeFn_fun_finsetSum earlier wave, hFcst, hconst] with x hx hsum hF' hconst' hm
      change ((F + ∑ i ∈ earlier, wave i : LebesgueLp ℂ p) : ℝ → ℂ) x = _
      rw [hx, Pi.add_apply, hF' hm, hsum]
      exact congrArg (c l + ·) (Finset.sum_congr rfl fun i hi => hconst' i hi hm)
    obtain ⟨u, hu⟩ := hG
    have hstep := norm_add_normalizedHaar_rpow hp hpfin (T.split j) (hmid j) G u (a j) hu
    rw [refinementTrace_indices_succ, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    have hsum :
        F + (a j • normalizedHaar (T.split j) +
          ∑ i ∈ Finset.univ.filter (fun i : Fin N => i.val < j.castSucc.val),
            a i • normalizedHaar (T.split i)) =
          G + a j • normalizedHaar (T.split j) := by
      dsimp [G, earlier, wave]
      abel
    rw [hsum]
    change ‖F‖ ^ p.toReal + (‖a j‖ ^ p.toReal + ∑ i ∈ earlier, ‖a i‖ ^ p.toReal) ≤ _
    calc
      _ = (‖F‖ ^ p.toReal + ∑ i ∈ earlier, ‖a i‖ ^ p.toReal) + ‖a j‖ ^ p.toReal := by ring
      _ ≤ ‖G‖ ^ p.toReal + ‖a j‖ ^ p.toReal := add_le_add ih le_rfl
      _ ≤ _ := hstep

section Prefix

variable {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q]

/-- Over a finite refinement trace the rank-one Haar increments telescope to
the averaging projection on the current leaves. -/
theorem refinementTrace_average_eq_haar_prefix {N : ℕ} (T : RefinementTrace N) (k : Fin (N + 1)) :
    (T.state k).averageCLM (𝕜 := ℂ) (p := p) (q := q) =
      (T.state 0).averageCLM (q := q) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin N => i.val < k.val),
          (representedFunctional ((T.split i).haarPhi : LebesgueLp ℂ q)).smulRight
            (T.split i).haarH := by
  classical
  induction k using Fin.induction with
  | zero => simp
  | succ j ih =>
    rw [refinementTrace_indices_succ, Finset.sum_insert (by simp)]
    have hinc := T.average_increment (𝕜 := ℂ) (p := p) (q := q) j
    rw [eq_add_of_sub_eq hinc, ih]
    abel

/-- The finite Haar prefix over a refinement trace, including its initial
cell-average projection, is contractive. -/
theorem norm_refinementTrace_haar_prefix_le_one {N : ℕ} (T : RefinementTrace N)
    (k : Fin (N + 1)) :
    ‖(T.state 0).averageCLM (𝕜 := ℂ) (p := p) (q := q) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin N => i.val < k.val),
          (representedFunctional ((T.split i).haarPhi : LebesgueLp ℂ q)).smulRight
            (T.split i).haarH‖ ≤ 1 := by
  rw [← refinementTrace_average_eq_haar_prefix T k]
  exact (T.state k).averageCLM_norm_le

end Prefix

def haarNormalization (p : ℝ≥0∞) (S : IntervalSplit) : ℂ :=
  ((S.parent.length ^ (-1 / p.toReal) : ℝ) : ℂ) * (S.leftChild.length : ℂ)

private theorem haarNormalization_ne_zero (p : ℝ≥0∞) (S : IntervalSplit) :
    haarNormalization p S ≠ 0 := by
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos S.parent.length_pos _).ne')
    (Complex.ofReal_ne_zero.mpr S.leftChild.length_pos.ne')

private theorem normalizedHaar_eq_smul_haarH {p : ℝ≥0∞} (S : IntervalSplit)
    (hmid : S.leftChild.length = S.rightChild.length) :
    normalizedHaar (p := p) S = haarNormalization p S • S.haarH := by
  unfold normalizedHaar haarNormalization IntervalSplit.haarH IntervalCell.normalizedIndicator
  rw [← hmid, ← smul_sub, smul_smul]
  congr 1
  have hleft : (S.leftChild.length : ℂ) ≠ 0 := by exact_mod_cast S.leftChild.length_pos.ne'
  simp [hleft]

/-- The coordinate functional paired with a normalized midpoint Haar vector. -/
def normalizedHaarCoefficient {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [ENNReal.HolderConjugate p q] (S : IntervalSplit) : LebesgueLp ℂ p →L[ℂ] ℂ :=
  (haarNormalization p S)⁻¹ • representedFunctional (S.haarPhi : LebesgueLp ℂ q)

section NormalizedPrefix

variable {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q]

private theorem normalizedHaar_rankOne (S : IntervalSplit)
    (hmid : S.leftChild.length = S.rightChild.length) :
    (normalizedHaarCoefficient (p := p) (q := q) S).smulRight (normalizedHaar S) =
      (representedFunctional (S.haarPhi : LebesgueLp ℂ q)).smulRight (S.haarH : LebesgueLp ℂ p) := by
  ext x
  rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smulRight_apply,
    normalizedHaar_eq_smul_haarH S hmid, normalizedHaarCoefficient,
    smul_apply, smul_eq_mul, smul_smul,
    mul_right_comm, inv_mul_cancel₀ (haarNormalization_ne_zero p S), one_mul]

/-- The normalized midpoint Haar vectors and coordinates are biorthogonal along a
finite refinement trace. -/
theorem refinementTrace_normalizedHaar_biorthogonal {N : ℕ} (T : RefinementTrace N)
    (hmid : ∀ i, (T.split i).leftChild.length = (T.split i).rightChild.length) (i j : Fin N) :
    normalizedHaarCoefficient (p := p) (q := q) (T.split i) (normalizedHaar (T.split j)) =
      if i = j then 1 else 0 := by
  classical
  rw [normalizedHaar_eq_smul_haarH _ (hmid j), normalizedHaarCoefficient,
    smul_apply, map_smul, smul_eq_mul, smul_eq_mul,
    representedFunctional_apply, T.haar_biorthogonal j i]
  by_cases h : i = j
  · subst j
    simp [haarNormalization_ne_zero]
  · simp [h, Ne.symm h]

/-- The projection formed using the normalized midpoint vectors and their coordinates
is the contractive average on the leaves at that prefix. -/
theorem refinementTrace_average_eq_normalizedHaar_prefix {N : ℕ} (T : RefinementTrace N)
    (hmid : ∀ i, (T.split i).leftChild.length = (T.split i).rightChild.length)
    (k : Fin (N + 1)) :
    (T.state k).averageCLM (𝕜 := ℂ) (p := p) (q := q) =
      (T.state 0).averageCLM (q := q) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin N => i.val < k.val),
          (normalizedHaarCoefficient (p := p) (q := q) (T.split i)).smulRight
            (normalizedHaar (T.split i)) := by
  rw [refinementTrace_average_eq_haar_prefix T k]
  congr 1
  exact Finset.sum_congr rfl fun i _ => (normalizedHaar_rankOne (T.split i) (hmid i)).symm

/-- The normalized midpoint Haar prefixes over a refinement trace are contractive. -/
theorem norm_refinementTrace_normalizedHaar_prefix_le_one {N : ℕ} (T : RefinementTrace N)
    (hmid : ∀ i, (T.split i).leftChild.length = (T.split i).rightChild.length)
    (k : Fin (N + 1)) :
    ‖(T.state 0).averageCLM (𝕜 := ℂ) (p := p) (q := q) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin N => i.val < k.val),
          (normalizedHaarCoefficient (p := p) (q := q) (T.split i)).smulRight
            (normalizedHaar (T.split i))‖ ≤ 1 := by
  rw [← refinementTrace_average_eq_normalizedHaar_prefix T hmid k]
  exact (T.state k).averageCLM_norm_le

end NormalizedPrefix

section Dyadic

theorem exists_longest_leftmost (P : ActivePartition) :
    ∃ j : Fin P.R, (∀ i, (P.cell i).length ≤ (P.cell j).length) ∧
      ∀ i, (P.cell i).length = (P.cell j).length → (P.cell j).left ≤ (P.cell i).left := by
  classical
  have hn : (Finset.univ : Finset (Fin P.R)).Nonempty :=
    ⟨⟨0, P.R_pos⟩, Finset.mem_univ _⟩
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (fun i => (P.cell i).length) hn
  let longest := Finset.univ.filter (fun i => (P.cell i).length = (P.cell j).length)
  have hlongest : longest.Nonempty := ⟨j, by simp [longest]⟩
  obtain ⟨k, hk, hleft⟩ := Finset.exists_min_image longest (fun i => (P.cell i).left) hlongest
  have hlen : (P.cell k).length = (P.cell j).length := by simpa [longest] using hk
  refine ⟨k, fun i => (hj i (Finset.mem_univ i)).trans_eq hlen.symm, fun i hi => ?_⟩
  exact hleft i (by simp [longest, hi, hlen])

/-- Select the leftmost interval among the longest current cells. -/
def longestLeftmost (P : ActivePartition) : Fin P.R :=
  (exists_longest_leftmost P).choose

theorem length_le_longestLeftmost (P : ActivePartition) (i : Fin P.R) :
    (P.cell i).length ≤ (P.cell (longestLeftmost P)).length :=
  (exists_longest_leftmost P).choose_spec.1 i

theorem left_longestLeftmost_le (P : ActivePartition) (i : Fin P.R)
    (hi : (P.cell i).length = (P.cell (longestLeftmost P)).length) :
    (P.cell (longestLeftmost P)).left ≤ (P.cell i).left :=
  (exists_longest_leftmost P).choose_spec.2 i hi

/-- The chronological dyadic partitions split the leftmost longest leaf at each step. -/
def dyadicPartition : ℕ → ActivePartition
  | 0 => rootPartition
  | n + 1 =>
    let P := dyadicPartition n
    let j := longestLeftmost P
    P.refine j (midpointSplit (P.cell j)) rfl

def dyadicSplit (n : ℕ) : IntervalSplit :=
  midpointSplit ((dyadicPartition n).cell (longestLeftmost (dyadicPartition n)))

theorem dyadicPartition_succ (n : ℕ) :
    dyadicPartition (n + 1) =
      (dyadicPartition n).refine (longestLeftmost (dyadicPartition n)) (dyadicSplit n) rfl :=
  rfl

theorem dyadicPartition_active (n : ℕ) : (dyadicPartition n).active = (gridUnit 0).carrier := by
  induction n with
  | zero => simp [dyadicPartition, ActivePartition.active, rootPartition]
  | succ n ih => exact ih

/-- Each finite prefix is an admissible trace of midpoint refinements. -/
def dyadicRefinementTrace (N : ℕ) : RefinementTrace N where
  state i := dyadicPartition i
  split i := dyadicSplit i
  index i := longestLeftmost (dyadicPartition i)
  parent _ := rfl
  next _ := rfl

private def meshEnergy (P : ActivePartition) : ℝ :=
  ∑ i : Fin P.R, (P.cell i).length ^ 2

private theorem meshEnergy_nonneg (P : ActivePartition) : 0 ≤ meshEnergy P :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem meshEnergy_refine_midpoint (P : ActivePartition) (j : Fin P.R) :
    meshEnergy (P.refine j (midpointSplit (P.cell j)) rfl) =
      meshEnergy P - (P.cell j).length ^ 2 / 2 := by
  classical
  let S := midpointSplit (P.cell j)
  have hhalf : S.leftChild.length = (P.cell j).length / 2 := by
    change S.leftChild.length = S.parent.length / 2
    linarith [midpointSplit_child_lengths (P.cell j), S.lengths_add]
  have hright : S.rightChild.length = (P.cell j).length / 2 :=
    (midpointSplit_child_lengths (P.cell j)).symm.trans hhalf
  change (∑ i : Fin (P.R + 1), (P.splitCells j S i).length ^ 2) = _
  have hcell (i : Fin P.R) :
      (P.splitCells j S i.castSucc).length ^ 2 =
        (P.cell i).length ^ 2 +
          if i = j then S.rightChild.length ^ 2 - (P.cell j).length ^ 2 else 0 := by
    rw [P.splitCells_old]
    by_cases hi : i = j
    · subst i
      simp only [ite_true]
      ring
    · simp [hi]
  rw [Fin.sum_univ_castSucc, P.splitCells_last]
  simp_rw [hcell]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, hhalf, hright, meshEnergy]
  ring

private theorem summable_dyadic_mesh_decrement :
    Summable (fun n => (dyadicSplit n).parent.length ^ 2 / 2) := by
  have hstep (n : ℕ) : meshEnergy (dyadicPartition (n + 1)) =
      meshEnergy (dyadicPartition n) - (dyadicSplit n).parent.length ^ 2 / 2 := by
    rw [dyadicPartition_succ]
    exact meshEnergy_refine_midpoint _ _
  have hsum (n : ℕ) : (∑ i ∈ Finset.range n, (dyadicSplit i).parent.length ^ 2 / 2) =
      meshEnergy (dyadicPartition 0) - meshEnergy (dyadicPartition n) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih, hstep]; ring
  apply summable_of_sum_range_le (c := meshEnergy (dyadicPartition 0)) (fun _ => by positivity)
  exact fun n => (hsum n).trans_le (sub_le_self _ (meshEnergy_nonneg _))

/-- The largest cell of the chronological dyadic partition tends to length zero. -/
theorem dyadicPartition_mesh_eventually {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ i : Fin (dyadicPartition n).R, ((dyadicPartition n).cell i).length < ε := by
  have ht := summable_dyadic_mesh_decrement.tendsto_atTop_zero
  filter_upwards [ht.eventually (eventually_lt_nhds (show 0 < ε ^ 2 / 2 by positivity))]
    with n hn i
  have hlongest : (dyadicSplit n).parent.length < ε := by
    by_contra! hle
    have hsq := pow_le_pow_left₀ hε.le hle (2 : ℕ)
    linarith
  exact (length_le_longestLeftmost (dyadicPartition n) i).trans_lt hlongest

theorem dyadicPartition_count (n : ℕ) : (dyadicPartition n).R = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (dyadicPartition n).R + 1 = _
    rw [ih]

theorem dyadic_cell_subset_unit (n : ℕ) (i : Fin (dyadicPartition n).R) :
    ((dyadicPartition n).cell i).carrier ⊆ (gridUnit 0).carrier := by
  intro x hx
  rw [← dyadicPartition_active n, ActivePartition.active, ← (dyadicPartition n).cover]
  exact Set.mem_iUnion.mpr ⟨i, hx⟩

private theorem eventually_mem_dyadic_insideUnion (D : IntervalCell) {x : ℝ}
    (hx : x ∈ Set.Ioo D.left D.right) (hunit : x ∈ (gridUnit 0).carrier) :
    ∀ᶠ n in atTop, x ∈ (dyadicPartition n).insideUnion D := by
  have hε : 0 < min (x - D.left) (D.right - x) := lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)
  filter_upwards [dyadicPartition_mesh_eventually hε] with n hn
  rw [← dyadicPartition_active n, ActivePartition.active, ← (dyadicPartition n).cover] at hunit
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hunit
  have hs := IntervalCell.subset_of_mem_length_lt ((dyadicPartition n).cell i) D x hi (hn i)
  exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨((dyadicPartition n).mem_insideCells D i).mpr hs, hi⟩⟩

private theorem dyadic_insideUnion_subset (D : IntervalCell) (n : ℕ) :
    (dyadicPartition n).insideUnion D ⊆ D.carrier ∩ (gridUnit 0).carrier := by
  refine Set.subset_inter ((dyadicPartition n).insideUnion_subset D) ?_
  intro x hx
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  obtain ⟨_, hcell⟩ := Set.mem_iUnion.mp hi
  exact dyadic_cell_subset_unit n i hcell

private theorem dyadic_insideUnion_missing_measure_tendsto (D : IntervalCell) :
    Tendsto (fun n => volume (symmDiff ((dyadicPartition n).insideUnion D)
      (D.carrier ∩ (gridUnit 0).carrier))) atTop (𝓝 0) := by
  let I := D.carrier ∩ (gridUnit 0).carrier
  have hI : MeasurableSet I := D.measurable.inter (gridUnit 0).measurable
  have h := tendsto_measure_of_ae_tendsto_indicator (μ := volume) atTop
    (A := (∅ : Set ℝ)) MeasurableSet.empty
    (fun n => ((dyadicPartition n).insideUnion_measurable D).symmDiff hI)
    hI (measure_ne_top_of_subset Set.inter_subset_left D.measure_ne_top)
    (Eventually.of_forall fun n => by
      rw [symmDiff_of_le (dyadic_insideUnion_subset D n)]
      exact Set.sdiff_subset) ?_
  · simpa only [measure_empty] using h
  · have hne : ∀ᵐ x : ℝ, x ≠ D.right := by
      rw [ae_iff]
      simp
    filter_upwards [hne] with x hxne
    by_cases hx : x ∈ I
    · have hxD : x ∈ D.carrier := hx.1
      have hxo : x ∈ Set.Ioo D.left D.right := ⟨hxD.1, lt_of_le_of_ne hxD.2 hxne⟩
      filter_upwards [eventually_mem_dyadic_insideUnion D hxo hx.2] with n hn
      simp [Set.mem_symmDiff, hx, hn]
    · exact Eventually.of_forall fun n => by
        have hn : x ∉ (dyadicPartition n).insideUnion D :=
          fun h => hx (dyadic_insideUnion_subset D n h)
        simp [Set.mem_symmDiff, hx, hn]

section Density

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The step space generated by all dyadic leaves is dense among unit-supported
vectors. This closure statement is in the ambient Lᵖ space. -/
theorem mem_closure_of_dyadic_cells (hpfin : p ≠ ∞) (W : Submodule ℂ (LebesgueLp ℂ p))
    (hW : ∀ n (i : Fin (dyadicPartition n).R), ((dyadicPartition n).cell i).indicator ∈ W)
    (f : LebesgueLp ℂ p) (hf : ∀ᵐ x ∂volume, x ∉ (gridUnit 0).carrier → f x = 0) :
    f ∈ W.topologicalClosure := by
  let C : LebesgueLp ℂ p →L[ℂ] LebesgueLp ℂ p :=
    restriction (gridUnit 0).carrier (gridUnit 0).measurable
  let U := W.topologicalClosure.comap C.toLinearMap
  have hU : IsClosed (U : Set (LebesgueLp ℂ p)) :=
    (Submodule.isClosed_topologicalClosure W).preimage C.continuous
  have htop : U = ⊤ := by
    apply eq_top_of_closed_contains_intervals hpfin U hU
    intro D
    let I := D.carrier ∩ (gridUnit 0).carrier
    have hI : MeasurableSet I := D.measurable.inter (gridUnit 0).measurable
    have hfin : volume I ≠ ∞ := measure_ne_top_of_subset Set.inter_subset_left D.measure_ne_top
    have hlim : Tendsto (fun n => indicatorConstLp p ((dyadicPartition n).insideUnion_measurable D)
        ((dyadicPartition n).insideUnion_finite D) (1 : ℂ)) atTop
        (𝓝 (indicatorConstLp p hI hfin (1 : ℂ))) :=
      tendsto_indicatorConstLp_set hpfin (dyadic_insideUnion_missing_measure_tendsto D)
    have hC : C D.indicator = indicatorConstLp p hI hfin (1 : ℂ) := by
      apply Lp.ext
      filter_upwards [coeFn_cut (gridUnit 0).carrier (gridUnit 0).measurable
          (D.indicator : LebesgueLp ℂ p), D.coe_indicator (𝕜 := ℂ) (p := p),
        indicatorConstLp_coeFn (p := p) (hs := hI) (hμs := hfin) (c := (1 : ℂ))]
        with x hcut hD htarget
      change cut (gridUnit 0).carrier (gridUnit 0).measurable (D.indicator : LebesgueLp ℂ p) x = _
      rw [hcut, htarget]
      by_cases hx : x ∈ (gridUnit 0).carrier <;> by_cases hxD : x ∈ D.carrier <;>
        simp [I, hx, hxD, hD]
    change C D.indicator ∈ W.topologicalClosure
    rw [hC]
    apply (Submodule.isClosed_topologicalClosure W).mem_of_tendsto hlim
    exact Eventually.of_forall fun n => Submodule.le_topologicalClosure _
      ((dyadicPartition n).insideUnion_indicator_mem D W (hW n))
  have hmem : f ∈ U := htop.symm ▸ Submodule.mem_top
  change C f ∈ W.topologicalClosure at hmem
  rwa [show C f = f from cut_eq_self _ (gridUnit 0).measurable f hf] at hmem

end Density

section Basis

open SchauderTranslates.LpConstruction (supportedLpSubmodule)

variable (p : ℝ≥0∞)

/-- The unit-interval Haar vectors: first the unit indicator, then midpoint waves. -/
def dyadicHaarVector : ℕ → LebesgueLp ℂ p
  | 0 => (gridUnit 0).indicator
  | n + 1 => normalizedHaar (dyadicSplit n)

/-- The Haar coefficient vectors in the conjugate Lebesgue space. -/
def dyadicHaarDual (q : ℝ≥0∞) : ℕ → LebesgueLp ℂ q
  | 0 => (gridUnit 0).indicator
  | n + 1 => (haarNormalization p (dyadicSplit n))⁻¹ • (dyadicSplit n).haarPhi

variable {p} [Fact (1 ≤ p)] {q : ℝ≥0∞} [hq : Fact (1 ≤ q)] [hpq : ENNReal.HolderConjugate p q]

private theorem dyadicHaarDual_succ_coord (n : ℕ) :
    representedFunctional (dyadicHaarDual p q (n + 1)) =
      normalizedHaarCoefficient (p := p) (q := q) (dyadicSplit n) := by
  ext f
  rw [dyadicHaarDual, representedFunctional_apply, pairing_smul_right, normalizedHaarCoefficient,
    smul_apply, representedFunctional_apply, smul_eq_mul]

/-- Every nonempty prefix is exactly the averaging projection at the associated
partition stage. -/
theorem dyadicHaar_projection_succ (n : ℕ) :
    initialProjection (dyadicHaarVector p) (fun i => representedFunctional (dyadicHaarDual p q i))
      (n + 1) = (dyadicPartition n).averageCLM (q := q) := by
  induction n with
  | zero =>
    rw [initialProjection, Finset.range_one, Finset.sum_singleton]
    change _ = ∑ _ : Fin 1, (gridUnit 0).averageCLM (𝕜 := ℂ) (p := p) (q := q)
    rw [Fin.sum_univ_one, IntervalCell.averageCLM]
    simp [dyadicHaarVector, dyadicHaarDual, gridUnit, IntervalCell.length]
  | succ n ih =>
    have hinc :
        (dyadicPartition (n + 1)).averageCLM (𝕜 := ℂ) (p := p) (q := q) -
          (dyadicPartition n).averageCLM (q := q) =
          (representedFunctional ((dyadicSplit n).haarPhi : LebesgueLp ℂ q)).smulRight
            (dyadicSplit n).haarH :=
      (dyadicPartition n).refine_average_increment _ (dyadicSplit n) rfl
    rw [initialProjection, Finset.sum_range_succ, ← initialProjection, ih,
      dyadicHaarDual_succ_coord, dyadicHaarVector, normalizedHaar_rankOne]
    · exact (add_comm _ _).trans (sub_eq_iff_eq_add.mp hinc).symm
    · exact midpointSplit_child_lengths _

theorem dyadicHaar_biorthogonal (i j : ℕ) :
    representedFunctional (dyadicHaarDual p q j) (dyadicHaarVector p i) =
      if i = j then 1 else 0 := by
  classical
  let n := max i j
  have hi : i < (dyadicPartition n).R := by
    rw [dyadicPartition_count]; exact Nat.lt_succ_of_le (le_max_left i j)
  have hj : j < (dyadicPartition n).R := by
    rw [dyadicPartition_count]; exact Nat.lt_succ_of_le (le_max_right i j)
  have h := (dyadicPartition n).biorthogonal_of_projection
    (dyadicHaarVector p) (dyadicHaarDual p q) (by rw [dyadicPartition_count, dyadicHaar_projection_succ])
    ⟨i, hi⟩ ⟨j, hj⟩
  simpa only [representedFunctional_apply, Fin.mk.injEq] using h

theorem dyadicHaar_norm_projection_le_one (n : ℕ) :
    ‖initialProjection (dyadicHaarVector p)
        (fun i => representedFunctional (dyadicHaarDual p q i)) n‖ ≤ 1 := by
  cases n with
  | zero => simp [initialProjection]
  | succ n =>
    rw [dyadicHaar_projection_succ]
    exact (dyadicPartition n).averageCLM_norm_le

include hq hpq in
/-- A unit-supported Lᵖ class is in the closure of the span of these Haar vectors. -/
theorem dyadicHaar_mem_span_closure (hpfin : p ≠ ∞) (f : LebesgueLp ℂ p)
    (hf : ∀ᵐ x ∂volume, x ∉ (gridUnit 0).carrier → f x = 0) :
    f ∈ (Submodule.span ℂ (Set.range (dyadicHaarVector p))).topologicalClosure := by
  refine mem_closure_of_dyadic_cells hpfin _ (fun n i => ?_) f hf
  rw [← (dyadicPartition n).averageCLM_indicator (q := q) i, ← dyadicHaar_projection_succ]
  exact initialProjection_mem_span _ _ _ _

theorem dyadicHaar_tendsto (hpfin : p ≠ ∞) (f : LebesgueLp ℂ p)
    (hf : ∀ᵐ x ∂volume, x ∉ (gridUnit 0).carrier → f x = 0) :
    Tendsto (fun N => ∑ i ∈ Finset.range N,
      representedFunctional (dyadicHaarDual p q i) f • dyadicHaarVector p i) atTop (𝓝 f) := by
  let v := dyadicHaarVector p
  let c := fun i => representedFunctional (p := p) (dyadicHaarDual p q i)
  let P := initialProjection v c
  have hf' : f ∈ closure (Submodule.span ℂ (Set.range v) : Set (LebesgueLp ℂ p)) :=
    dyadicHaar_mem_span_closure (q := q) hpfin f hf
  simp only [← initialProjection_apply]
  change Tendsto (fun N => P N f) atTop (𝓝 f)
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.mp hf' (ε / 2) (by positivity)
  have hevent := initialProjection_eventually_eq v c (dyadicHaar_biorthogonal (q := q)) hg
  obtain ⟨N, hN⟩ := eventually_atTop.mp hevent
  refine ⟨N, fun n hn => ?_⟩
  have heq : P n f - f = P n (f - g) + (g - f) := by
    have hfixed : P n g = g := hN n hn
    rw [map_sub, hfixed]
    abel
  have hbound : ‖P n (f - g)‖ ≤ ‖f - g‖ :=
    ((P n).le_opNorm _).trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (dyadicHaar_norm_projection_le_one (p := p) (q := q) n) (norm_nonneg (f - g)))
  rw [dist_eq_norm, heq]
  calc
    ‖P n (f - g) + (g - f)‖ ≤ ‖P n (f - g)‖ + ‖g - f‖ := norm_add_le _ _
    _ ≤ ‖f - g‖ + ‖f - g‖ := by rw [norm_sub_rev g f]; exact add_le_add hbound le_rfl
    _ < ε := by rw [dist_eq_norm] at hfg; linarith

omit [Fact (1 ≤ p)] in
/-- All Haar vectors are supported on the unit interval. -/
theorem dyadicHaarVector_supported (n : ℕ) :
    dyadicHaarVector p n ∈ supportedLpSubmodule p volume (gridUnit 0).carrier := by
  cases n with
  | zero =>
    filter_upwards [(gridUnit 0).coe_indicator (𝕜 := ℂ) (p := p)] with x hx hout
    change ((gridUnit 0).indicator : LebesgueLp ℂ p) x = 0
    simp [hx, hout]
  | succ n =>
    have hsub := dyadic_cell_subset_unit n (longestLeftmost (dyadicPartition n))
    filter_upwards [normalizedHaar_ae (p := p) (dyadicSplit n)] with x hx hout
    change (normalizedHaar (dyadicSplit n) : LebesgueLp ℂ p) x = 0
    have hl : x ∉ (dyadicSplit n).leftChild.carrier :=
      fun h => hout (hsub ((dyadicSplit n).left_subset h))
    have hr : x ∉ (dyadicSplit n).rightChild.carrier :=
      fun h => hout (hsub ((dyadicSplit n).right_subset h))
    simp [hx, hl, hr]

/-- The normalized dyadic Haar Schauder basis of the unit-supported complex Lᵖ subspace. -/
def dyadicHaarBasis (hpfin : p ≠ ∞) :
    SchauderBasis ℂ (supportedLpSubmodule p volume (gridUnit 0).carrier) :=
  StructuredBases.ofCoord (fun n => ⟨dyadicHaarVector p n, dyadicHaarVector_supported n⟩)
    (fun n => (representedFunctional (dyadicHaarDual p q n)).comp
      ((supportedLpSubmodule p volume (gridUnit 0).carrier).subtypeL))
    (fun i j => by
      classical
      simpa [eq_comm] using dyadicHaar_biorthogonal (p := p) (q := q) j i)
    (fun f => by
      apply tendsto_subtype_rng.mpr
      simpa using dyadicHaar_tendsto (q := q) hpfin f.val f.property)

/-- Every prefix of the normalized Haar basis is contractive. -/
theorem norm_dyadicHaarBasis_proj_le (hpfin : p ≠ ∞) (n : ℕ) :
    ‖(dyadicHaarBasis (q := q) hpfin).proj n‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
  rw [SchauderBasis.proj_apply, one_mul]
  change ‖(↑(∑ i ∈ Finset.range n, (dyadicHaarBasis (q := q) hpfin).coord i f •
      (dyadicHaarBasis (q := q) hpfin) i) : LebesgueLp ℂ p)‖ ≤ ‖f.val‖
  rw [Submodule.coe_sum]
  change ‖∑ i ∈ Finset.range n, representedFunctional (dyadicHaarDual p q i) f.val •
    dyadicHaarVector p i‖ ≤ ‖f.val‖
  have h := (initialProjection (dyadicHaarVector p)
    (fun i => representedFunctional (dyadicHaarDual p q i)) n).le_opNorm f.val
  rw [initialProjection_apply] at h
  have hbound := dyadicHaar_norm_projection_le_one (p := p) (q := q) n
  exact h.trans ((mul_le_mul_of_nonneg_right hbound (norm_nonneg f.val)).trans_eq (one_mul _))

end Basis

section LowerEstimate

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [Fact (1 ≤ p)] in theorem dyadicHaarVector_isCompactStep (n : ℕ) :
    SchauderTranslates.LpConstruction.IsCompactStep p (dyadicHaarVector p n) := by
  cases n with
  | zero => exact intervalCell_indicator_isCompactStep _
  | succ n => exact normalizedHaar_isCompactStep _

/-- The root indicator and every normalized Haar wave have norm one. -/
theorem norm_dyadicHaarVector (hpfin : p ≠ ∞) (n : ℕ) :
    ‖dyadicHaarVector p n‖ = 1 := by
  have hp0 : p ≠ 0 :=
    ne_of_gt ((by norm_num : (0 : ℝ≥0∞) < 1).trans_le (Fact.out : 1 ≤ p))
  cases n with
  | zero =>
    rw [dyadicHaarVector, IntervalCell.indicator_norm _ hp0 hpfin]
    simp [gridUnit, IntervalCell.length]
  | succ n => exact norm_normalizedHaar hp0 hpfin _

/-- The normalized unit-interval Haar sequence has lower ℓₚ constant one, including
the initial constant. -/
theorem dyadicHaar_lower (hp : 2 ≤ p.toReal) (hpfin : p ≠ ∞) (a : ℕ → ℂ) (N : ℕ) :
    (∑ i ∈ Finset.range N, ‖a i‖ ^ p.toReal) ≤
      ‖∑ i ∈ Finset.range N, a i • dyadicHaarVector p i‖ ^ p.toReal := by
  cases N with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, norm_zero]; positivity
  | succ N =>
    let F : LebesgueLp ℂ p := a 0 • dyadicHaarVector p 0
    have hF : ((dyadicRefinementTrace N).state 0).Cellwise F := by
      refine ⟨fun _ => a 0, ?_⟩
      change F = ∑ _i : Fin 1, a 0 • ((gridUnit 0).indicator : LebesgueLp ℂ p)
      simp [F, dyadicHaarVector]
    have h := refinementTrace_haar_lower hp hpfin (dyadicRefinementTrace N)
      (fun i => midpointSplit_child_lengths _) F hF (fun i => a (i.val + 1)) (Fin.last N)
    simp only [Fin.val_last, Fin.is_lt, Finset.filter_true] at h
    change ‖F‖ ^ p.toReal + ∑ i : Fin N, ‖a (i.val + 1)‖ ^ p.toReal ≤
      ‖F + ∑ i : Fin N, a (i.val + 1) • dyadicHaarVector p (i.val + 1)‖ ^ p.toReal at h
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => ‖a (i + 1)‖ ^ p.toReal),
      Fin.sum_univ_eq_sum_range (fun i : ℕ => a (i + 1) • dyadicHaarVector p (i + 1))] at h
    have hFpow : ‖F‖ ^ p.toReal = ‖a 0‖ ^ p.toReal := by
      dsimp [F]
      rw [norm_smul, norm_dyadicHaarVector hpfin, mul_one]
    rw [hFpow] at h
    simpa [F, Finset.sum_range_succ', add_comm] using h

end LowerEstimate

end Dyadic

end ShowcaseProofs
