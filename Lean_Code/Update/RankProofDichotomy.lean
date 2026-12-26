module

public import Lean_Code.Update.RankProofSupport

@[expose] public section

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace SCSUpdate.RankProof
variable {𝕜 : Type} [RCLike 𝕜] {p : ℝ≥0∞}

/-- Inclusion and disjointness of essential supports. -/
def Inside (u v : L 𝕜 p) := ∀ᵐ t : ℝ, u t ≠ 0 → v t ≠ 0
def Apart (u v : L 𝕜 p) := ∀ᵐ t : ℝ, u t = 0 ∨ v t = 0

def zeroSet (u : L 𝕜 p) := {t : ℝ | u t = 0}
theorem meas_zeroSet (u : L 𝕜 p) : MeasurableSet (zeroSet u) := by
  let : MeasurableSpace 𝕜 := borel 𝕜
  let : BorelSpace 𝕜 := ⟨rfl⟩
  exact (Lp.stronglyMeasurable u).measurable (measurableSet_singleton 0)

variable {u v w : L 𝕜 p}
theorem Inside.trans (hu : Inside u v) (hv : Inside v w) : Inside u w :=
  (hu.and hv).mono fun _ h => h.2 ∘ h.1

theorem Apart.symm (h : Apart u v) : Apart v u := h.mono fun _ hh => hh.symm

theorem Inside.not_apart (h : Inside u v) (hu : u ≠ 0) : ¬ Apart u v := by
  intro ha
  apply hu
  apply Lp.ext
  filter_upwards [h, ha, Lp.coeFn_zero 𝕜 p volume] with t ht ht' hz
  rw [hz, Pi.zero_apply]
  by_contra hn
  exact ht hn (ht'.resolve_left hn)

theorem Inside.meet (h : Inside u v) (h' : Inside u w) (hu : u ≠ 0) : ¬ Apart v w := by
  intro ha
  apply h.not_apart hu
  filter_upwards [ha, h'] with t ht hs
  exact or_iff_not_imp_left.mpr fun hn => ht.resolve_right (hs hn)

private theorem finite_layer {S : Set ℝ} (hs : MeasurableSet S) (t : ℝ)
    (hi : ∀ᵐ x, x-t ∈ S → x ∈ S) :
    volume (S \ ((fun x => x-t) ⁻¹' S)) ≠ ∞ := by
  let B := S \ ((fun x => x-t) ⁻¹' S)
  have hB : MeasurableSet B := hs.diff (hs.preimage (measurable_id.sub_const _))
  let C (n : ℕ) := B ∩ Icc (-(n:ℝ)) n
  have hh (n) : volume (C n) ≤ ENNReal.ofReal |t| + ENNReal.ofReal |t| := by
    let A := S ∩ Icc (-(n:ℝ)) n
    let D := (fun x => x-t) ⁻¹' A
    let P := Icc (-(n:ℝ)-|t|) (-(n:ℝ))
    let Q := Icc (n:ℝ) (n+|t|)
    have hd : volume D = volume A :=
      (measurePreserving_sub_right volume t).measure_preimage
        (hs.inter measurableSet_Icc).nullMeasurableSet
    have hu : Disjoint D (C n) := disjoint_left.mpr fun _ hx hy => hy.1.2 hx.1
    have hv : ∀ᵐ x, x ∈ D ∪ C n → x ∈ A ∪ (P ∪ Q) := by
      filter_upwards [hi] with x hx h
      rcases h with h | h
      · change x-t ∈ S ∧ -(n:ℝ) ≤ x-t ∧ x-t ≤ n at h
        rcases lt_or_ge x (-(n:ℝ)) with h1 | h1
        · exact Or.inr (Or.inl ⟨by linarith [h.2.1, neg_le_abs t], h1.le⟩)
        rcases le_or_gt x (n:ℝ) with h2 | h2
        · exact Or.inl ⟨hx h.1, h1, h2⟩
        · exact Or.inr (Or.inr ⟨h2.le, by linarith [h.2.2, le_abs_self t]⟩)
      · exact Or.inl ⟨h.1.1, h.2⟩
    have hf : volume A ≠ ∞ :=
      ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono inter_subset_right)
    apply ENNReal.le_of_add_le_add_left hf
    calc
      _ = volume (D ∪ C n) := by rw [measure_union hu (hB.inter measurableSet_Icc), hd]
      _ ≤ _ := measure_mono_ae (s := D ∪ C n) (t := A ∪ (P ∪ Q)) hv
      _ ≤ volume A + volume (P ∪ Q) := measure_union_le _ _
      _ ≤ _ := by
        apply add_le_add_right
        apply (measure_union_le P Q).trans
        unfold P Q
        rw [Real.volume_Icc, Real.volume_Icc, sub_sub_cancel, add_sub_cancel_left]
  have hm : Monotone C := by
    intro m n h
    exact inter_subset_inter_right _ (Icc_subset_Icc (by gcongr) (by gcongr))
  have he : (⋃ n, C n) = B := by
    ext x
    refine ⟨fun h => (mem_iUnion.mp h).elim fun _ hn => hn.1, fun h => ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_gt |x|
    exact mem_iUnion.mpr ⟨n, h, abs_le.mp hn.le⟩
  have hl := tendsto_measure_iUnion_atTop (μ := volume) hm
  rw [he] at hl
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
    ENNReal.ofReal_ne_top⟩) (le_of_tendsto hl (Eventually.of_forall hh))

variable [Fact (1 ≤ p)]

theorem Inside.shifted (h : Inside u v) (a : ℝ) : Inside (shift a u) (shift a v) := by
  filter_upwards [shift_ae a u, shift_ae a v,
    (measurePreserving_sub_right volume a).quasiMeasurePreserving.ae h] with x hx hy hh
  rw [hx,hy]
  exact hh

theorem shift_ne (a : ℝ) (hu : u ≠ 0) : shift a u ≠ 0 :=
  norm_ne_zero_iff.mp ((shift_norm a u).trans_ne (norm_ne_zero_iff.mpr hu))

def Same (u : L 𝕜 p) :=
  ∀ t : ℝ, Inside (shift t u) u → Inside u (shift t u)

def Split (u : L 𝕜 p) (d m : ℝ) :=
  ∀ t : ℝ, d ≤ |t| → Inside (shift t u) u → m ≤ ‖chop (meas_zeroSet (shift t u)) u‖


private theorem inside_iff {t : ℝ} :
    Inside (shift t u) u ↔ ∀ᵐ x, u (x-t) ≠ 0 → u x ≠ 0 := by
  constructor <;> intro h <;> filter_upwards [h, shift_ae t u] with x hx he
  · rwa [he] at hx
  · rwa [he]

/-- Every strict inclusion leaves uniformly positive original mass for all
inclusions with displacement at least the separation constant. -/
theorem dichotomy (hf : p ≠ ∞) {d : ℝ} (hd : 0 < d) :
    Same u ∨ ∃ m : ℝ, 0 < m ∧ Split u d m := by
  by_cases hs : Same u
  · exact Or.inl hs
  right
  unfold Same at hs
  push Not at hs
  obtain ⟨a, ha, hna⟩ := hs
  let S := (zeroSet u)ᶜ
  let B := S \ ((fun x => x-a) ⁻¹' S)
  have heB (x) : x ∈ B ↔ u x ≠ 0 ∧ u (x-a) = 0 := by simp [B, S, zeroSet]
  have hS : MeasurableSet S := (meas_zeroSet u).compl
  have hm : MeasurableSet B := hS.diff (hS.preimage (measurable_id.sub_const _))
  have hfin : volume B ≠ ∞ := finite_layer hS a (inside_iff.mp ha)
  have hpos : volume B ≠ 0 := by
    intro hz
    apply hna
    have hh : ∀ᵐ x : ℝ, x ∉ B := by rw [ae_iff]; simpa using hz
    filter_upwards [hh, shift_ae a u] with x h he hx hn
    exact h ((heB _).mpr ⟨hx, he.symm.trans hn⟩)
  let w : L 𝕜 p := indicatorConstLp p hm hfin (1:𝕜)
  have hw : w ≠ 0 := by
    apply norm_pos_iff.mp
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
    rw [show w = _ from rfl, norm_indicatorConstLp hp0 hf, norm_one, one_mul]
    exact Real.rpow_pos_of_pos (ENNReal.toReal_pos hpos hfin) _
  have hw' : (w : ℝ → 𝕜) =ᵐ[volume] B.indicator (fun _ => 1) := indicatorConstLp_coeFn
  obtain ⟨m, hm0, hgap⟩ := trim_gap hf hw hd
  let A (n : ℕ) := B ∩ {x : ℝ | (n:ℝ)*‖u x‖ < 1}
  have hmA (n) : MeasurableSet (A n) := hm.inter
    (measurableSet_lt (measurable_const.mul (Lp.stronglyMeasurable u).norm.measurable)
      measurable_const)
  have haA : Antitone A := by
    intro i j hij t ht
    refine ⟨ht.1, ?_⟩
    change (i:ℝ) * ‖u t‖ < 1
    apply lt_of_le_of_lt _ (show (j:ℝ)*‖u t‖ < 1 from ht.2)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hij) (norm_nonneg _)
  have heA (x) : ∃ n, x ∉ A n := by
    by_cases h : x ∈ B
    · have hnx := norm_pos_iff.mpr ((heB x).mp h).1
      obtain ⟨n, hn⟩ := exists_nat_gt (1/‖u x‖)
      exact ⟨n, fun hx => hx.2.not_ge ((div_lt_iff₀ hnx).mp hn).le⟩
    · exact ⟨0, fun hx => h hx.1⟩
  obtain ⟨n, hn⟩ := chop_small hf w hmA haA heA (half_pos hm0)
  have hn' : 0 < (n:ℝ)+1 := by positivity
  refine ⟨(m/2)/((n:ℝ)+1), div_pos (half_pos hm0) hn', ?_⟩
  intro t ht hi
  let z := chop (meas_zeroSet (shift t u)) u
  have hh : ‖trim w (shift t w)‖ ≤ ‖chop (hmA n) w‖ + ‖((n:ℝ)+1) • z‖ := by
    apply norm_le_add
    have hsub := (measurePreserving_sub_right volume a).quasiMeasurePreserving.ae
      (inside_iff.mp hi)
    filter_upwards [trim_ae w (shift t w), hw', chop_ae (hmA n) w,
      ShowcaseProofs.translate_ae_congr t w hw', shift_ae t u, hsub,
      chop_ae (meas_zeroSet (shift t u)) u, Lp.coeFn_smul ((n:ℝ)+1) z]
      with x h1 h2 h3 h4 h5 h6 h7 h8
    rw [h1, clip_norm, h3, h8, Pi.smul_apply, norm_smul_of_nonneg hn'.le]
    apply max_le _ (by positivity)
    by_cases hB : x ∈ B
    · by_cases hBt : x-t ∈ B
      · rw [shift_apply, h4, indicator_of_mem hBt, h2, indicator_of_mem hB, sub_self]
        positivity
      have hzero : shift t u x = 0 := by
        rw [h5]
        by_contra hnz
        apply hBt
        refine (heB _).mpr ⟨hnz, ?_⟩
        have h6' : u (x-a-t) ≠ 0 → u (x-a) ≠ 0 := h6
        rw [sub_right_comm]
        exact not_ne_iff.mp (fun h => h6' h ((heB x).mp hB).2)
      by_cases hwk : x ∈ A n
      · rw [indicator_of_mem hwk]
        linarith [norm_nonneg (shift t w x), mul_nonneg hn'.le (norm_nonneg (z x))]
      · have hk : 1 ≤ (n:ℝ)*‖u x‖ := le_of_not_gt fun h => hwk ⟨hB,h⟩
        change z x = _ at h7
        rw [h7, indicator_of_mem (show x ∈ zeroSet (shift t u) from hzero),
          h2, indicator_of_mem hB, norm_one]
        nlinarith [norm_nonneg (shift t w x), norm_nonneg (u x),
          norm_nonneg ((A n).indicator w x)]
    · rw [h2, indicator_of_notMem hB, norm_zero]
      exact (sub_nonpos.mpr (norm_nonneg _)).trans (by positivity)
  rw [norm_smul_of_nonneg hn'.le] at hh
  rw [div_le_iff₀ hn', mul_comm]
  exact (by linarith [hgap t ht] : m/2 ≤ ((n:ℝ)+1)*‖z‖)

end SCSUpdate.RankProof
