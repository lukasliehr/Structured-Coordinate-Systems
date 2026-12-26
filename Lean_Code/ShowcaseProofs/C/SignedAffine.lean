module

public import Lean_Code.PositiveTranslates.Local.RearrangementStep
public import Lean_Code.SchauderTranslates.Lp.LpRestriction
public import Lean_Code.SchauderTranslates.Lp.StepCellSupport
public import Lean_Code.ShowcaseProofs.Basic

@[expose] public section

/-! Piecewise sign changes used after a positive affine rearrangement. -/

noncomputable section

open Finset MeasureTheory Set
open scoped ENNReal
open SchauderTranslates.LpConstruction

namespace ShowcaseProofs

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {A : Set ℝ}

/-- Negate the vector on A and leave it fixed on the complement. -/
def signChange (hA : MeasurableSet A) : LebesgueLp ℂ p →L[ℂ] LebesgueLp ℂ p :=
  ContinuousLinearMap.id ℂ _ - (2 : ℂ) • lpCellProjection p volume A hA

open Classical in
theorem signChange_ae (hA : MeasurableSet A) (f : LebesgueLp ℂ p) :
    signChange hA f =ᵐ[volume] fun x => if x ∈ A then -f x else f x := by
  classical
  let P := lpCellProjection p volume A hA
  change ((f - (2 : ℂ) • P f : LebesgueLp ℂ p) : ℝ → ℂ) =ᵐ[volume] _
  filter_upwards [Lp.coeFn_sub f ((2 : ℂ) • P f), Lp.coeFn_smul (2 : ℂ) (P f),
    lpCellProjection_ae p volume A hA f] with x hs hm hp
  rw [hs, Pi.sub_apply, hm, Pi.smul_apply, hp]
  by_cases hx : x ∈ A
  · rw [Set.indicator_of_mem hx, ite_eq_left hx, smul_eq_mul]
    ring
  · rw [Set.indicator_of_notMem hx, ite_eq_right hx, smul_zero, sub_zero]

theorem norm_signChange (hA : MeasurableSet A) (f : LebesgueLp ℂ p) :
    ‖signChange hA f‖ = ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  congr 1
  apply eLpNorm_congr_enorm_ae (Lp.memLp (signChange hA f)).aestronglyMeasurable
    (Lp.memLp f).aestronglyMeasurable
  filter_upwards [signChange_ae hA f] with x hx
  rw [hx]
  split_ifs <;> simp

theorem signChange_signChange (hA : MeasurableSet A) (f : LebesgueLp ℂ p) :
    signChange hA (signChange hA f) = f := by
  apply Lp.ext
  filter_upwards [signChange_ae hA f, signChange_ae hA (signChange hA f)] with x hx hy
  rw [hy, hx]
  split_ifs <;> simp

theorem signChange_supported (hA : MeasurableSet A) {B : Set ℝ} {f : LebesgueLp ℂ p}
    (hf : SupportedOn f B) : SupportedOn (signChange hA f) B := by
  filter_upwards [signChange_ae hA f, hf] with x hx hf hxB
  rw [hx, hf hxB]
  split_ifs <;> simp

/-- Intersecting two half-open intervals gives the corresponding interval indicator. -/
private theorem cellProjection_intervalAtom (a b c d : ℝ) :
    lpCellProjection p volume (Ico a b) measurableSet_Ico (intervalAtom p (c, d)) =
      intervalAtom p (max a c, min b d) := by
  apply Lp.ext
  filter_upwards [lpCellProjection_ae p volume (Ico a b) measurableSet_Ico (intervalAtom p (c, d)),
    intervalAtom_ae p (c, d), intervalAtom_ae p (max a c, min b d)] with x hx hy hz
  rw [hx, hz]
  have he : x ∈ Ico (max a c) (min b d) ↔ x ∈ Ico a b ∧ x ∈ Ico c d := by
    simp only [Set.mem_Ico, max_le_iff, lt_min_iff]
    tauto
  by_cases hxA : x ∈ Ico a b
  · by_cases hxB : x ∈ Ico c d
    · rw [indicator_of_mem hxA, hy, indicator_of_mem hxB, indicator_of_mem (he.mpr ⟨hxA, hxB⟩)]
    · rw [indicator_of_mem hxA, hy, indicator_of_notMem hxB,
        indicator_of_notMem (fun hm => hxB (he.mp hm).2)]
  · rw [indicator_of_notMem hxA, indicator_of_notMem (fun hm => hxA (he.mp hm).1)]

private theorem cellProjection_Ico_isCompactStep (a b : ℝ) {f : LebesgueLp ℂ p}
    (hf : IsCompactStep p f) :
    IsCompactStep p (lpCellProjection p volume (Ico a b) measurableSet_Ico f) := by
  obtain ⟨c, rfl⟩ := hf.finite_representation
  have hsum : lpCellProjection p volume (Ico a b) measurableSet_Ico
      (∑ ab ∈ c.support, c ab • intervalAtom p ab) =
      ∑ ab ∈ c.support, c ab • intervalAtom p (max a ab.1, min b ab.2) := by
    rw [map_sum]
    apply sum_congr rfl
    intro ab _
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul, cellProjection_intervalAtom,
      ← RCLike.real_smul_eq_coe_smul (K := ℂ)]
  rw [hsum]
  exact IsCompactStep.finset_sum _ _ (fun ab _ => (intervalAtom_isCompactStep _ _).smul _)

private theorem cellProjection_iUnion {ι : Type*} [Fintype ι]
    (I : ι → Set ℝ) (hI : ∀ i, MeasurableSet (I i))
    (hd : Pairwise fun i j => Disjoint (I i) (I j)) (f : LebesgueLp ℂ p) :
    lpCellProjection p volume (⋃ i, I i) (MeasurableSet.iUnion hI) f =
      ∑ i, lpCellProjection p volume (I i) (hI i) f := by
  classical
  apply Lp.ext
  have hall : ∀ᵐ x ∂volume, ∀ i, lpCellProjection p volume (I i) (hI i) f x =
      (I i).indicator f x := ae_all_iff.mpr (fun i => lpCellProjection_ae p volume (I i) (hI i) f)
  filter_upwards [lpCellProjection_ae p volume (⋃ i, I i) (MeasurableSet.iUnion hI) f, hall,
    Lp.coeFn_fun_finsetSum univ (fun i => lpCellProjection p volume (I i) (hI i) f)] with x hx hs hj
  rw [hx, hj]
  simp_rw [hs]
  by_cases h : x ∈ ⋃ i, I i
  · obtain ⟨i, hi⟩ := mem_iUnion.mp h
    rw [indicator_of_mem h, sum_eq_single i, indicator_of_mem hi]
    · intro j _ hj
      exact indicator_of_notMem (fun hj' => (Set.disjoint_left.mp (hd hj) hj' hi)) _
    · simp
  · rw [indicator_of_notMem h]
    exact (sum_eq_zero (fun i _ => indicator_of_notMem (fun hi => h (mem_iUnion.mpr ⟨i, hi⟩)) _)).symm

theorem signChange_isCompactStep {ι : Type*} [Fintype ι] (I : ι → ℝ × ℝ)
    (hd : Pairwise fun i j => Disjoint (Ico (I i).1 (I i).2) (Ico (I j).1 (I j).2))
    {f : LebesgueLp ℂ p} (hf : IsCompactStep p f) :
    IsCompactStep p (signChange (MeasurableSet.iUnion (fun i => (measurableSet_Ico : MeasurableSet (Ico (I i).1 (I i).2)))) f) := by
  let B : Set ℝ := ⋃ i, Ico (I i).1 (I i).2
  change IsCompactStep p (f - (2 : ℂ) • lpCellProjection p volume B
    (MeasurableSet.iUnion (fun _ => measurableSet_Ico)) f)
  have hsmul (v : LebesgueLp ℂ p) : (2 : ℂ) • v = (2 : ℝ) • v := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    exact congrArg (fun a : ℂ => a • v) (by norm_num : (2 : ℂ) = ((2 : ℝ) : ℂ))
  rw [hsmul, cellProjection_iUnion (fun i => Ico (I i).1 (I i).2) (fun _ => measurableSet_Ico) hd]
  exact (stepSpace p).sub_mem hf ((IsCompactStep.finset_sum _ _ (fun i _ =>
    cellProjection_Ico_isCompactStep (I i).1 (I i).2 hf)).smul _)

/-- Sign change regarded as a linear isometric automorphism. -/
def signChangeEquiv (hA : MeasurableSet A) : LebesgueLp ℂ p ≃ₗᵢ[ℂ] LebesgueLp ℂ p where
  toLinearEquiv :=
    { (signChange hA).toLinearMap with
      invFun := signChange hA
      left_inv := signChange_signChange hA
      right_inv := signChange_signChange hA }
  norm_map' := norm_signChange hA


section Rearrangement

open StructuredBases.PositiveTranslates (Rearrangement)

private def affineOffset {m : ℕ} (w : Fin m → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ range k, if h : i < m then w ⟨i, h⟩ else 0

private theorem affineOffset_succ {m : ℕ} (w : Fin m → ℝ) (i : Fin m) :
    affineOffset w (i + 1) = affineOffset w i + w i := by
  simp only [affineOffset, sum_range_succ, dite_eq_left i.isLt, Fin.eta]

/-- The signed affine isometry from the unit interval onto a disjoint family of
intervals, with prescribed values on the image of the constant one. -/
theorem exists_signed_affine (hp0 : p ≠ 0) (hpf : p ≠ ∞)
    {m : ℕ} (I : Fin m → ℝ × ℝ) (c : Fin m → ℝ)
    (hI : ∀ i, (I i).1 < (I i).2) (hc : ∀ i, c i ≠ 0)
    (hdis : Pairwise fun i j => Disjoint (Ico (I i).1 (I i).2) (Ico (I j).1 (I j).2))
    (hmass : ∑ i, |c i| ^ p.toReal * ((I i).2 - (I i).1) = 1) :
    ∃ T : supportedLpSubmodule p volume (Ico (0 : ℝ) 1) ≃ₗᵢ[ℂ]
        supportedLpSubmodule p volume (⋃ i, Ico (I i).1 (I i).2),
      (∀ f, IsCompactStep p f.val → IsCompactStep p (T f).val) ∧
      ∀ v : supportedLpSubmodule p volume (Ico (0 : ℝ) 1), v.val = intervalAtom p (0, 1) →
        (T v).val = ∑ i, c i • intervalAtom p (I i) := by
  classical
  let w (i : Fin m) := |c i| ^ p.toReal * ((I i).2 - (I i).1)
  let o := affineOffset w
  have hw (i : Fin m) : 0 < w i :=
    mul_pos (Real.rpow_pos_of_pos (abs_pos.mpr (hc i)) _) (sub_pos.mpr (hI i))
  have ho0 : o 0 = 0 := sum_range_zero _
  have hop (i : Fin m) : o (i + 1) = o i + w i := affineOffset_succ _ _
  have ho1 : o m = 1 := by
    calc
      _ = ∑ i, w i := (Fin.sum_univ_eq_sum_range (fun i => if h : i < m then w ⟨i, h⟩ else 0) m).symm.trans
        (sum_congr rfl (fun i _ => dite_eq_left i.isLt))
      _ = 1 := hmass
  have hmono : Monotone o := by
    apply monotone_nat_of_le_succ
    intro n
    rw [show o (n + 1) = o n + (if h : n < m then w ⟨n, h⟩ else 0) from
      sum_range_succ _ _]
    split_ifs with h
    · exact le_add_of_nonneg_right (hw _).le
    · rw [add_zero]
  let R : Rearrangement (Fin m) :=
    { src := fun i => (o i, o (i + 1))
      tgt := I
      src_lt := fun i => by rw [hop]; exact lt_add_of_pos_right _ (hw i)
      tgt_lt := hI
      src_disjoint := by
        intro i j hij
        suffices h : ∀ i j : Fin m, i < j → Disjoint (Ico (o i) (o (i + 1))) (Ico (o j) (o (j + 1))) by
          rcases lt_or_gt_of_ne hij with hh | hh
          · exact h i j hh
          · exact (h j i hh).symm
        intro i j hij
        rw [Set.disjoint_left]
        intro x hx hi
        exact (not_lt_of_ge ((hmono hij).trans hi.1)) hx.2
      tgt_disjoint := hdis }
  have hsrc (i : Fin m) : R.srcSet i ⊆ Ico 0 1 := by
    change Ico (o i) (o (i + 1)) ⊆ Ico 0 1
    apply Set.Ico_subset_Ico
    · rw [← ho0]
      exact hmono (Nat.zero_le _)
    · rw [← ho1]
      exact hmono i.isLt
  have hsrcUnion : R.srcUnion = Set.Ico 0 1 := by
    apply Set.Subset.antisymm (iUnion_subset hsrc)
    intro x hx
    have hex : ∃ k, x < o k := ⟨m, ho1.symm ▸ hx.2⟩
    let k := Nat.find hex
    have hkm : k ≤ m := Nat.find_min' hex (show x < o m from ho1.symm ▸ hx.2)
    have hkpos : 0 < k := by
      by_contra! h
      have hh := Nat.find_spec hex
      change x < o k at hh
      rw [Nat.le_zero.mp h, ho0] at hh
      exact (not_lt_of_ge hx.1) hh
    have hk : k - 1 + 1 = k := by omega
    have hkm' : k - 1 < m := by omega
    refine mem_iUnion.mpr ⟨⟨k - 1, hkm'⟩, ?_⟩
    change o (k - 1) ≤ x ∧ x < o (k - 1 + 1)
    rw [hk]
    exact ⟨le_of_not_gt (Nat.find_min hex (by omega : k - 1 < k)), Nat.find_spec hex⟩
  have hweight (i : Fin m) : R.weight p i = |c i| := by
    have hlen := sub_pos.mpr (hI i)
    have hr := ENNReal.toReal_ne_zero.mpr ⟨hp0, hpf⟩
    change ((o (i + 1) - o i) / ((I i).2 - (I i).1)) ^ p.toReal⁻¹ = _
    rw [hop, add_sub_cancel_left, show w i = |c i| ^ p.toReal * ((I i).2 - (I i).1) from rfl,
      mul_div_cancel_right₀ _ hlen.ne', Real.rpow_rpow_inv (abs_nonneg _) hr]
  let Neg := {i : Fin m // c i < 0}
  let B : Set ℝ := ⋃ i : Neg, Ico (I i).1 (I i).2
  have hB : MeasurableSet B := MeasurableSet.iUnion (fun _ => measurableSet_Ico)
  let S := signChangeEquiv (p := p) hB
  have hR (v : supportedLpSubmodule p volume (Ico (0 : ℝ) 1)) :
      SupportedOn v.val R.srcUnion := by rw [hsrcUnion]; exact v.property
  let T' : supportedLpSubmodule p volume (Ico (0 : ℝ) 1) →ₗᵢ[ℂ]
      supportedLpSubmodule p volume (⋃ i, Ico (I i).1 (I i).2) :=
    { toLinearMap := ((S.toLinearEquiv.toLinearMap.comp (R.op hpf)).comp
          (supportedLpSubmodule p volume (Ico (0 : ℝ) 1)).subtype).codRestrict _
          (fun f => signChange_supported hB (R.op_supported hpf f.val))
      norm_map' := fun f => (norm_signChange hB (R.op hpf f.val)).trans
        (R.norm_op_of_supported hpf (hR f)) }
  have hsurj : Function.Surjective T' := by
    intro v
    have hv : SupportedOn (S v.val) R.tgtUnion := signChange_supported hB v.property
    let f := R.symm.op hpf (S v.val)
    have hf : SupportedOn f (Ico (0 : ℝ) 1) := by
      rw [← hsrcUnion]
      exact R.symm.op_supported hpf _
    refine ⟨⟨f, hf⟩, Subtype.ext ?_⟩
    change signChange hB (R.op hpf (R.symm.op hpf (signChange hB v.val))) = v.val
    have he := R.symm.symm_op_op hpf hv
    rw [Rearrangement.symm_symm] at he
    change R.op hpf (R.symm.op hpf (signChange hB v.val)) = signChange hB v.val at he
    rw [he, signChange_signChange]
  let T := LinearIsometryEquiv.ofSurjective T' hsurj
  refine ⟨T, fun f hf => ?_, fun v hv => ?_⟩
  · change IsCompactStep p (signChange hB (R.op hpf f.val))
    exact signChange_isCompactStep (fun i : Neg => I i)
      (fun i j hij => hdis (fun h => hij (Subtype.ext h)))
      (R.op_isCompactStep hpf R.locallyFinite_of_finite hf)
  · change signChange hB (R.op hpf v.val) = _
    rw [hv, R.op_intervalAtom_of_union hpf 0 1 univ (fun i _ => hsrc i) (by simp), map_sum]
    apply sum_congr rfl
    intro i _
    rw [hweight, RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul,
      ← RCLike.real_smul_eq_coe_smul (K := ℂ)]
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul |c i| (signChange hB (intervalAtom p (I i))),
      Lp.coeFn_smul (c i) (intervalAtom p (I i)), signChange_ae hB (intervalAtom p (I i)),
      intervalAtom_ae p (I i)] with x hx hy hs hxi
    rw [hx, hy, Pi.smul_apply, Pi.smul_apply, hs, hxi]
    by_cases hxI : x ∈ Ico (I i).1 (I i).2
    · rw [Set.indicator_of_mem hxI]
      by_cases hcneg : c i < 0
      · have hxB : x ∈ B := mem_iUnion.mpr ⟨⟨i, hcneg⟩, hxI⟩
        rw [ite_eq_left hxB, abs_of_neg hcneg, neg_smul, smul_neg, neg_neg]
      · have hxB : x ∉ B := by
          intro hxB
          obtain ⟨j, hj⟩ := mem_iUnion.mp hxB
          have hij : i ≠ (j : Fin m) := fun he => hcneg (by simpa [he] using j.property)
          exact Set.disjoint_left.mp (hdis hij) hxI hj
        rw [ite_eq_right hxB, abs_of_nonneg (le_of_not_gt hcneg)]
    · rw [Set.indicator_of_notMem hxI, neg_zero, ite_self, smul_zero, smul_zero]



/-- The carrier of any real unit step supports the signed affine image of the unit interval. -/
theorem exists_signed_affine_of_step (hp0 : p ≠ 0) (hpf : p ≠ ∞)
    {e : LebesgueLp ℂ p} (D : DisjointStepData p e) (he : ‖e‖ = 1) :
    ∃ T : supportedLpSubmodule p volume (Ico (0 : ℝ) 1) ≃ₗᵢ[ℂ]
        supportedLpSubmodule p volume D.supportSet,
      (∀ f, IsCompactStep p f.val → IsCompactStep p (T f).val) ∧
      ∀ v : supportedLpSubmodule p volume (Ico (0 : ℝ) 1), v.val = intervalAtom p (0, 1) →
        (T v).val = e := by
  classical
  let en := D.cells.equivFin.symm
  let I (i : Fin D.cells.card) : ℝ × ℝ := en i
  let c (i : Fin D.cells.card) : ℝ := D.value (I i)
  have hm : ∑ i, |c i| ^ p.toReal * ((I i).2 - (I i).1) = 1 := by
    change ∑ i, D.mass (en i) = 1
    rw [Equiv.sum_comp en (fun ab => D.mass ab), univ_eq_attach, sum_attach]
    exact D.mass_sum_one hp0 hpf he
  obtain ⟨T, hstep, hT⟩ := exists_signed_affine hp0 hpf I c
    (fun i => D.length_pos _ (en i).property) (fun i => D.value_ne_zero _ (en i).property)
    (fun i j hij => D.disjoint _ (en i).property _ (en j).property
      (fun h => hij (en.injective (Subtype.ext h)))) hm
  have hset : (⋃ i, Ico (I i).1 (I i).2) = D.supportSet := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨I i, mem_iUnion.mpr ⟨(en i).property, hi⟩⟩
    · intro hx
      obtain ⟨ab, hx⟩ := mem_iUnion.mp hx
      obtain ⟨hab, hx⟩ := mem_iUnion.mp hx
      obtain ⟨i, hi⟩ := en.surjective ⟨ab, hab⟩
      exact mem_iUnion.mpr ⟨i, by simpa [I, hi] using hx⟩
  have heq : (∑ i, c i • intervalAtom p (I i)) = e := by
    change (∑ i, D.value (en i) • intervalAtom p (en i)) = e
    rw [Equiv.sum_comp en (fun ab => D.value ab • intervalAtom p ab),
      univ_eq_attach, sum_attach D.cells (fun ab => D.value ab • intervalAtom p ab),
      ← D.representation]
  rw [heq] at hT
  rw [← hset]
  exact ⟨T, hstep, hT⟩

end Rearrangement

end ShowcaseProofs
