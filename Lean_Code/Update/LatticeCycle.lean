module

public import Lean_Code.Update.LatticeDuality
public import Lean_Code.ShowcaseProofs.D.CyclicInterval

@[expose] public section

/-!
# Cyclic fractional powers with uniform constants

Use the archive's damping exp(-1/N) throughout. The factor at frequency zero
is retained explicitly when normalizing the label operator. The transpose
of the inverse is the negative power with reversed shift, so that its cuts
follow directly by duality.
-/

noncomputable section
namespace SCSUpdate.Lattice
open Finset ShowcaseProofs.D
open scoped ENNReal

variable {N : ℕ} [NeZero N] {θ : ℝ} {P : ℝ≥0∞} [Fact (1 ≤ P)]

def diff (N : ℕ) [NeZero N] (θ : ℝ) : Module.End ℝ (ZMod N → ℝ) :=
  let e := finiteLpArrayEquiv (G := ZMod N) (𝕜 := ℝ) (p := 2)
  e.toLinearMap.comp ((fractionalDifference N (p := 2) (by norm_num) θ).toLinearMap.comp
    e.symm.toLinearMap)

def anti (N : ℕ) [NeZero N] (θ : ℝ) : Module.End ℝ (ZMod N → ℝ) :=
  let e := finiteLpArrayEquiv (G := ZMod N) (𝕜 := ℝ) (p := 2)
  e.toLinearMap.comp ((inverseFractionalDifference N (p := 2) (by norm_num) θ).toLinearMap.comp
    e.symm.toLinearMap)

lemma countNorm_raw {G : Type} [Fintype G] {K : Type} [NontriviallyNormedField K]
    (hp : 0 < P.toReal) (x : FiniteLp G K P) :
    countNorm P.toReal (finiteLpArrayEquiv x) = ‖x‖ := by
  rw [countNorm, lp.norm_eq_tsum_rpow hp, tsum_fintype, one_div]
  rfl

lemma diff_anti (hθ : 0 < θ) (ht : θ < 1) (x : ZMod N → ℝ) :
    diff N θ (anti N θ x) = x := by
  let e := finiteLpArrayEquiv (G := ZMod N) (𝕜 := ℝ) (p := 2)
  have he := fractionalDifference_mul_inverse N (p := 2) (by norm_num) hθ ht
  exact congrArg e (DFunLike.congr_fun he (e.symm x))

lemma anti_diff (hθ : 0 < θ) (ht : θ < 1) (x : ZMod N → ℝ) :
    anti N θ (diff N θ x) = x := by
  let e := finiteLpArrayEquiv (G := ZMod N) (𝕜 := ℝ) (p := 2)
  have he := inverse_mul_fractionalDifference N (p := 2) (by norm_num) hθ ht
  exact congrArg e (DFunLike.congr_fun he (e.symm x))

lemma anti_apply (hθ : 0 < θ) (ht : θ < 1) (x : ZMod N → ℝ) (i : ZMod N) :
    anti N θ x i = ∑ k : Fin N, periodizedInverseCoeff N θ k * x (i - k.val) :=
  inverseFractionalDifference_apply N (p := 2) (by norm_num) hθ ht
    (finiteLpArrayEquiv.symm x) i

lemma anti_raw (hp : 0 < P.toReal) (hθ : 0 < θ) (ht : θ < 1) (x : ZMod N → ℝ) :
    anti N θ x =
      finiteLpArrayEquiv (inverseFractionalDifference N hp θ (finiteLpArrayEquiv.symm x)) := by
  funext i
  rw [anti_apply hθ ht]
  exact (inverseFractionalDifference_apply N hp hθ ht (finiteLpArrayEquiv.symm x) i).symm

lemma diff_raw (hp : 0 < P.toReal) (hθ : 0 < θ) (ht : θ < 1) (x : ZMod N → ℝ) :
    diff N θ x =
      finiteLpArrayEquiv (fractionalDifference N hp θ (finiteLpArrayEquiv.symm x)) := by
  let e := finiteLpArrayEquiv (G := ZMod N) (𝕜 := ℝ) (p := P)
  have he := inverse_mul_fractionalDifference N hp hθ ht
  have hh : anti N θ (e (fractionalDifference N hp θ (e.symm x))) = x := by
    rw [anti_raw hp hθ ht, LinearEquiv.symm_apply_apply]
    exact congrArg e (DFunLike.congr_fun he (e.symm x))
  exact (congrArg (diff N θ) hh.symm).trans (diff_anti hθ ht _)

lemma sum_diff (hθ : 0 < θ) (ht : θ < 1) (x : ZMod N → ℝ) :
    ∑ i, diff N θ x i = (1 - cycleDamping N) ^ θ * ∑ i, x i :=
  sum_fractionalDifference N (p := 2) (by norm_num) hθ ht (finiteLpArrayEquiv.symm x)

lemma diff_one (hθ : 0 < θ) (ht : θ < 1) :
    diff N θ (fun _ => 1) = (1 - cycleDamping N) ^ θ • (fun _ => 1) :=
  congrArg finiteLpArrayEquiv (fractionalDifference_cycleOnes (N := N) (p := 2) (by norm_num) hθ ht)

lemma anti_one (hθ : 0 < θ) (ht : θ < 1) :
    anti N θ (fun _ => 1) = (1 - cycleDamping N) ^ (-θ) • (fun _ => 1) := by
  have hn := sub_pos.mpr (cycleDamping_lt_one N)
  have he := anti_diff (N := N) hθ ht (fun _ => 1)
  rw [diff_one hθ ht, map_smul] at he
  rw [Real.rpow_neg hn.le]
  exact ((inv_smul_smul₀ (Real.rpow_pos_of_pos hn θ).ne' _).symm.trans
    (congrArg (fun x => ((1 - cycleDamping N) ^ θ)⁻¹ • x) he))

lemma countNorm_raw_symm {G : Type} [Fintype G] {K : Type} [NontriviallyNormedField K]
    (hp : 0 < P.toReal) (x : G → K) :
    ‖(finiteLpArrayEquiv.symm x : FiniteLp G K P)‖ = countNorm P.toReal x :=
  (countNorm_raw hp (finiteLpArrayEquiv.symm x)).symm

lemma diff_bound {p : ℝ} (hp : 1 ≤ p) (hθ : 0 < θ) (ht : θ < 1) (x : ZMod N → ℝ) :
    countNorm p (diff N θ x) ≤ 2 * countNorm p x := by
  have hp0 := zero_lt_one.trans_le hp
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp⟩
  have hP : 0 < (ENNReal.ofReal p).toReal := by simpa [ENNReal.toReal_ofReal hp0.le]
  rw [← ENNReal.toReal_ofReal hp0.le, diff_raw hP hθ ht, countNorm_raw hP, ← countNorm_raw_symm hP]
  exact ((fractionalDifference N hP θ).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (norm_fractionalDifference_le N hP hθ ht) (norm_nonneg _))

lemma anti_bound {p : ℝ} (hp : 1 ≤ p) (hθ : 0 < θ) (ht : θ < 1) (x : ZMod N → ℝ) :
    countNorm p (anti N θ x) ≤ (2 * (N : ℝ)) ^ θ * countNorm p x := by
  have hp0 := zero_lt_one.trans_le hp
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp⟩
  have hP : 0 < (ENNReal.ofReal p).toReal := by simpa [ENNReal.toReal_ofReal hp0.le]
  rw [← ENNReal.toReal_ofReal hp0.le, anti_raw hP hθ ht, countNorm_raw hP, ← countNorm_raw_symm hP]
  exact ((inverseFractionalDifference N hP θ).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (norm_inverseFractionalDifference_le N hP hθ ht) (norm_nonneg _))

lemma countNorm_antitone {ι E : Type} [Fintype ι] [NormedAddCommGroup E]
    {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (x : ι → E) :
    countNorm q x ≤ countNorm p x := by
  have hd := sub_nonneg.mpr hpq
  rw [← Real.rpow_le_rpow_iff (countNorm_nonneg _ _) (countNorm_nonneg _ _) (hp.trans_le hpq),
    countNorm_rpow (hp.trans_le hpq)]
  calc
    _ ≤ ∑ i, ‖x i‖ ^ p * countNorm p x ^ (q-p) := by
      apply sum_le_sum
      intro i _
      refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) (point_le_countNorm hp x i) hd) (by positivity))
      rw [← Real.rpow_add_of_nonneg (norm_nonneg _) hp.le hd, add_sub_cancel]
    _ = _ := by
      rw [← sum_mul, ← countNorm_rpow hp,
        ← Real.rpow_add_of_nonneg (countNorm_nonneg _ _) hp.le hd, add_sub_cancel]

def Cut {N : ℕ} [NeZero N] (I : Finset (ZMod N)) : Prop :=
  ∃ a b : ℤ, 0 ≤ a ∧ a ≤ b ∧ b ≤ (N : ℤ) ∧ (I = cycleWindow N a b ∨ I = (cycleWindow N a b)ᶜ)

def mask {ι : Type} [DecidableEq ι] (I : Finset ι) : Module.End ℝ (ι → ℝ) where
  toFun x i := if i ∈ I then x i else 0
  map_add' x y := by funext i; split <;> simp_all
  map_smul' r x := by funext i; split <;> simp_all

lemma mask_apply {ι : Type} [DecidableEq ι] (I : Finset ι) (x : ι → ℝ) (i : ι) :
    mask I x i = if i ∈ I then x i else 0 := rfl

private lemma fixed_point {p : ℝ} (hp : 1 < p) (hθ : 0 < θ) (ht : θ < p⁻¹) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ} [NeZero N] (x : ZMod N → ℝ) (i : ZMod N),
      |anti N θ x i| ≤ C * countNorm p x := by
  have hp0 := zero_lt_one.trans hp
  have ht' : θ < 1 := ht.trans (inv_lt_one_of_one_lt₀ hp)
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp.le⟩
  have htP : θ < 1 / (ENNReal.ofReal p).toReal := by simpa [ENNReal.toReal_ofReal hp0.le]
  have hpq := Real.HolderConjugate.conjExponent
    (by simpa [ENNReal.toReal_ofReal hp0.le] : 1 < (ENNReal.ofReal p).toReal)
  obtain ⟨C, hC, hc⟩ := abs_le_fractionalDifference hpq.pos hpq hθ htP
  refine ⟨C, hC, ?_⟩
  intro N _ x i
  have hx := hc N (finiteLpArrayEquiv.symm (anti N θ x)) i
  rw [← countNorm_raw hpq.pos, ← diff_raw hpq.pos hθ ht', diff_anti hθ ht',
    ENNReal.toReal_ofReal hp0.le] at hx
  exact hx

private lemma fixed_cut {p : ℝ} (hp : 1 < p) (hθ : 0 < θ) (ht : θ < p⁻¹) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {I : Finset (ZMod N)}, Cut I →
      ∀ x : ZMod N → ℝ,
        countNorm p (diff N θ (mask I (anti N θ x))) ≤ C * countNorm p x := by
  have hp0 := zero_lt_one.trans hp
  have ht' : θ < 1 := ht.trans (inv_lt_one_of_one_lt₀ hp)
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp.le⟩
  have htP : θ < 1 / (ENNReal.ofReal p).toReal := by simpa [ENNReal.toReal_ofReal hp0.le]
  have hpq := Real.HolderConjugate.conjExponent
    (by simpa [ENNReal.toReal_ofReal hp0.le] : 1 < (ENNReal.ofReal p).toReal)
  obtain ⟨C, hC, hc⟩ := fractionalDifference_cutoff_bound hpq hθ htP
  refine ⟨C, zero_le_one.trans hC, ?_⟩
  intro N _ I hI x
  rw [← ENNReal.toReal_ofReal hp0.le, diff_raw hpq.pos hθ ht', anti_raw hpq.pos hθ ht',
    countNorm_raw hpq.pos, ← countNorm_raw_symm hpq.pos]
  exact hc N I hI _

theorem uniform_difference (W : Window) (hθ : 0 < θ) (ht : θ < W.b⁻¹) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {p : ℝ}, W.covers p →
      ∀ x : ZMod N → ℝ, (∀ i, |x i| ≤ C * countNorm p (diff N θ x)) ∧
        ∀ {I : Finset (ZMod N)}, Cut I →
          countNorm p (diff N θ (mask I x)) ≤ C * countNorm p (diff N θ x) := by
  have hb := W.lower.trans W.order
  have ht' := ht.trans (inv_lt_one_of_one_lt₀ hb)
  obtain ⟨A, hA, ha⟩ := fixed_cut W.lower hθ
    (ht.trans_le (inv_anti₀ (zero_lt_one.trans W.lower) W.order.le))
  obtain ⟨B, hB, hb'⟩ := fixed_cut hb hθ ht
  obtain ⟨D, hD, hd⟩ := fixed_point hb hθ ht
  refine ⟨max D (W.loss A B), hD.trans (le_max_left _ _), ?_⟩
  intro N _ p hp x
  constructor
  · intro i
    have hx := hd (diff N θ x) i
    rw [anti_diff hθ ht'] at hx
    exact hx.trans (mul_le_mul (le_max_left _ _)
      (countNorm_antitone (W.pos hp) (W.upper_gt hp).le _) (countNorm_nonneg _ _)
      (hD.trans (le_max_left _ _)))
  · intro I hI
    let T := (diff N θ).comp ((mask I).comp (anti N θ))
    have hx := W.interpolate hA hB T (map_add T) (ha hI) (hb' hI) hp (diff N θ x)
    simp only [T, LinearMap.comp_apply, anti_diff hθ ht'] at hx
    exact hx.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (countNorm_nonneg _ _))

/-- The transposed inverse encodes the label coordinate. -/
def label (N : ℕ) [NeZero N] (θ : ℝ) := transpose (anti N θ)

lemma transpose_inv {ι : Type} [DecidableEq ι] [Fintype ι]
    {A B : Module.End ℝ (ι → ℝ)} (h : ∀ x, B (A x) = x) (y : ι → ℝ) :
    transpose A (transpose B y) = y := by
  apply eq_of_pair
  intro z
  rw [transpose_pair, transpose_pair, h]

lemma label_diff (hθ : 0 < θ) (ht : θ < 1) (x : ZMod N → ℝ) :
    label N θ (transpose (diff N θ) x) = x := transpose_inv (diff_anti hθ ht) x

lemma diff_label (hθ : 0 < θ) (ht : θ < 1) (x : ZMod N → ℝ) :
    transpose (diff N θ) (label N θ x) = x := transpose_inv (anti_diff hθ ht) x

lemma label_lower {p : ℝ} (hp : 1 < p) (hθ : 0 < θ) (ht : θ < 1) (x : ZMod N → ℝ) :
    countNorm p x ≤ 2 * countNorm p (label N θ x) := by
  have hpq := Real.HolderConjugate.conjExponent hp
  have h := transpose_bound hpq (by norm_num : (0 : ℝ) ≤ 2) (diff N θ)
    (diff_bound hpq.symm.lt.le hθ ht) (label N θ x)
  rw [diff_label hθ ht] at h
  exact h

lemma sum_label (hθ : 0 < θ) (ht : θ < 1) (x : ZMod N → ℝ) :
    ∑ i, label N θ x i = (1 - cycleDamping N) ^ (-θ) * ∑ i, x i := by
  have h := transpose_pair (anti N θ) x (fun _ => 1)
  simp only [mul_one, anti_one hθ ht, Pi.smul_apply, smul_eq_mul] at h
  rw [mul_sum]
  exact h.trans (sum_congr rfl fun _ _ => mul_comm _ _)

lemma label_one (hθ : 0 < θ) (ht : θ < 1) :
    label N θ (fun _ => 1) = (1 - cycleDamping N) ^ (-θ) • (fun _ => 1) := by
  apply eq_of_pair
  intro z
  have h := sum_diff hθ ht (anti N θ z)
  rw [diff_anti hθ ht] at h
  change ∑ i, transpose (anti N θ) (fun _ => 1) i * z i = _
  rw [transpose_pair]
  simp only [one_mul, Pi.smul_apply, smul_eq_mul, mul_one, ← mul_sum]
  rw [h, Real.rpow_neg (sub_nonneg.mpr (cycleDamping_lt_one N).le),
    inv_mul_cancel_left₀ (Real.rpow_pos_of_pos (sub_pos.mpr (cycleDamping_lt_one N)) θ).ne']

private lemma fixed_label_cut {p : ℝ} (hp : 1 < p) (hθ : 0 < θ) (ht : θ < 1 - p⁻¹) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {I : Finset (ZMod N)}, Cut I →
      ∀ x : ZMod N → ℝ,
        countNorm p (label N θ (mask I (transpose (diff N θ) x))) ≤ C * countNorm p x := by
  have hpq := Real.HolderConjugate.conjExponent hp
  have ht' : θ < (Real.conjExponent p)⁻¹ := by linarith [hpq.inv_add_inv_eq_one]
  obtain ⟨C, hC, hc⟩ := fixed_cut hpq.symm.lt hθ ht'
  refine ⟨C, hC, ?_⟩
  intro N _ I hI x
  apply countNorm_le_pair hpq (mul_nonneg hC (countNorm_nonneg _ _))
  intro y
  have he : ∑ i, mask I (transpose (diff N θ) x) i * anti N θ y i =
      ∑ i, transpose (diff N θ) x i * mask I (anti N θ y) i := by
    refine sum_congr rfl fun i _ => ?_
    by_cases h : i ∈ I <;> simp [mask_apply, h]
  rw [label, transpose_pair, he, transpose_pair]
  exact (holder hpq _ _).trans ((mul_le_mul_of_nonneg_left (hc hI y)
    (countNorm_nonneg _ _)).trans_eq (by ring))

private lemma fixed_label_unit {p : ℝ} (hp : 1 < p) (hθ : 0 < θ) (ht : θ < 1 - p⁻¹) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ} [NeZero N] (i : ZMod N),
      countNorm p (label N θ (Pi.single i 1)) ≤ C := by
  have hpq := Real.HolderConjugate.conjExponent hp
  have ht' : θ < (Real.conjExponent p)⁻¹ := by linarith [hpq.inv_add_inv_eq_one]
  obtain ⟨C, hC, hc⟩ := fixed_point hpq.symm.lt hθ ht'
  refine ⟨C, hC, ?_⟩
  intro N _ i
  apply countNorm_le_pair hpq hC
  intro y
  rw [label, transpose_pair]
  simpa [Pi.single_apply, ite_mul] using (le_abs_self _).trans (hc y i)

theorem uniform_label (W : Window) (hθ : 0 < θ) (ht : θ < 1 - W.a⁻¹) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {p : ℝ}, W.covers p →
      (∀ i : ZMod N, countNorm p (label N θ (Pi.single i 1)) ≤ C) ∧
        ∀ {I : Finset (ZMod N)}, Cut I → ∀ x : ZMod N → ℝ,
          countNorm p (label N θ (mask I x)) ≤ C * countNorm p (label N θ x) := by
  have ha0 := zero_lt_one.trans W.lower
  have ht' : θ < 1 := ht.trans (sub_lt_self _ (by positivity))
  obtain ⟨A, hA, ha⟩ := fixed_label_cut W.lower hθ ht
  obtain ⟨B, hB, hb⟩ := fixed_label_cut (W.lower.trans W.order) hθ
    (ht.trans_le (sub_le_sub_left (inv_anti₀ ha0 W.order.le) _))
  obtain ⟨D, hD, hd⟩ := fixed_label_unit W.lower hθ ht
  refine ⟨max D (W.loss A B), hD.trans (le_max_left _ _), ?_⟩
  intro N _ p hp
  constructor
  · intro i
    exact (countNorm_antitone ha0 (W.lower_lt hp).le _).trans ((hd i).trans (le_max_left _ _))
  · intro I hI x
    let T := (label N θ).comp ((mask I).comp (transpose (diff N θ)))
    have hx := W.interpolate hA hB T (map_add T) (ha hI) (hb hI) hp (label N θ x)
    simp only [T, LinearMap.comp_apply, diff_label hθ ht'] at hx
    exact hx.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (countNorm_nonneg _ _))

end SCSUpdate.Lattice
