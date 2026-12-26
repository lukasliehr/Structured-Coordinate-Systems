module

public import Lean_Code.ShowcaseProofs.C.RunReferenceData
public import Lean_Code.ShowcaseProofs.C.RunRows
public import Lean_Code.ShowcaseProofs.C.OneRoot

@[expose] public section

/-! Power sums and root/coordinate estimates for the actual signed run. -/

noncomputable section

open Filter Finset MeasureTheory Set
open scoped ENNReal Topology
open SchauderTranslates.LpConstruction
open StructuredBases.PositiveTranslates.Forest

namespace ShowcaseProofs.SignedRun

set_option maxHeartbeats 1200000

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {κ : ℝ} (R : SignedRun p κ)

def visitInput (F : LebesgueLp ℂ p) (j n : ℕ) (i : Fin (R.visitSize j n)) : ℂ :=
  R.rootCells.markedCoord (R.visitCellIndex j n i) F

private def coordAddr :
    Unit ⊕ (Σ j, Σ n, Fin (R.visitSize j n)) → (Σ t, Fin (R.blockSize t))
  | Sum.inl _ => ⟨0, ⟨0, Nat.one_pos⟩⟩
  | Sum.inr ⟨j, n, i⟩ => ⟨R.visitStage j n + 1, i⟩

private theorem coordAddr_injective : Function.Injective R.coordAddr := by
  intro u v h
  cases u with
  | inl a =>
    cases v with
    | inl b => simp
    | inr b =>
      have hc := congrArg Sigma.fst h
      change 0 = R.visitStage b.1 b.2.1 + 1 at hc
      omega
  | inr a =>
    cases v with
    | inl b =>
      have hc := congrArg Sigma.fst h
      change R.visitStage a.1 a.2.1 + 1 = 0 at hc
      omega
    | inr b =>
      rcases a with ⟨j,n,i⟩
      rcases b with ⟨j',n',i'⟩
      have ht := congrArg Sigma.fst h
      change R.visitStage j n + 1 = R.visitStage j' n' + 1 at ht
      have hv : (j,n) = (j',n') := R.schedule.stageVisit.symm.injective (Nat.succ.inj ht)
      injection hv with hj hn
      subst j'
      subst n'
      have hi : i = i' := heq_iff_eq.mp (Sigma.mk.inj_iff.mp h).2
      subst i'
      rfl

private def cellOfCoord (a : Unit ⊕ (Σ j, Σ n, Fin (R.visitSize j n))) : ℕ :=
  R.privateCell (R.coordAddr a).1 (R.coordAddr a).2

private theorem cellOfCoord_injective : Function.Injective R.cellOfCoord :=
  R.privateCell_injective.comp R.coordAddr_injective

private def coordinatePower (F : LebesgueLp ℂ p)
    (a : Unit ⊕ (Σ j, Σ n, Fin (R.visitSize j n))) : ℝ :=
  ‖R.rootCells.markedCoord (R.cellOfCoord a) F‖ ^ p.toReal

private theorem coordinatePower_nonneg (F : LebesgueLp ℂ p) (a) : 0 ≤ R.coordinatePower F a :=
  Real.rpow_nonneg (norm_nonneg _) _

private theorem sum_coordinatePower_le (hpf : p ≠ ∞) (F : LebesgueLp ℂ p)
    (s : Finset (Unit ⊕ (Σ j, Σ n, Fin (R.visitSize j n)))) :
    ∑ a ∈ s, R.coordinatePower F a ≤ ‖R.rootCells.projection hpf F‖ ^ p.toReal := by
  classical
  let P := R.rootCells.projection hpf
  let w (c : ℕ) := ‖R.rootCells.markedCoord c (P F)‖ ^ p.toReal
  change (∑ a ∈ s, ‖R.rootCells.markedCoord (R.cellOfCoord a) F‖ ^ p.toReal) ≤ _
  have he (c : ℕ) : R.rootCells.markedCoord c (P F) = R.rootCells.markedCoord c F :=
    (R.rootCells.projection_spec hpf).2.2.1 c F
  have hrew : (∑ a ∈ s, ‖R.rootCells.markedCoord (R.cellOfCoord a) F‖ ^ p.toReal) =
      ∑ a ∈ s, w (R.cellOfCoord a) :=
    sum_congr rfl (fun a _ => by rw [← he (R.cellOfCoord a)])
  rw [hrew, ← sum_image R.cellOfCoord_injective.injOn]
  apply le_trans ?_ (StructuredBases.PositiveTranslates.sum_norm_lpCellProjection_rpow_le
    R.rootCells.measurable R.rootCells.disjoint hpf (s.image R.cellOfCoord) (P F))
  apply sum_le_sum
  intro c _
  exact Real.rpow_le_rpow (norm_nonneg _) (R.rootCells.norm_markedCoord_le c (P F))
    ENNReal.toReal_nonneg

private theorem summable_coordinatePower (hpf : p ≠ ∞) (F : LebesgueLp ℂ p) :
    Summable (R.coordinatePower F) :=
  summable_of_sum_le (R.coordinatePower_nonneg F) (R.sum_coordinatePower_le hpf F)

private theorem summable_visitPower (hpf : p ≠ ∞) (F : LebesgueLp ℂ p) (j : ℕ) :
    Summable (fun a : Σ n, Fin (R.visitSize j n) => ‖R.visitInput F j a.1 a.2‖ ^ p.toReal) := by
  have hi : Function.Injective (fun a : Σ n, Fin (R.visitSize j n) =>
      (Sum.inr ⟨j, a⟩ : Unit ⊕ (Σ l, Σ n, Fin (R.visitSize l n)))) := by
    intro a b h
    exact heq_iff_eq.mp (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2
  have h := (R.summable_coordinatePower hpf F).comp_injective hi
  exact h

/-- The aggregate mass of the disjoint coordinate group visited by one root. -/
def visitInputNorm (F : LebesgueLp ℂ p) (j : ℕ) : ℝ :=
  (∑' a : Σ n, Fin (R.visitSize j n), ‖R.visitInput F j a.1 a.2‖ ^ p.toReal) ^ (1 / p.toReal)

theorem visitInputNorm_nonneg (F : LebesgueLp ℂ p) (j : ℕ) : 0 ≤ R.visitInputNorm F j := by
  unfold visitInputNorm
  positivity

theorem visitInputNorm_rpow (hp0 : p ≠ 0) (hpf : p ≠ ∞) (F : LebesgueLp ℂ p) (j : ℕ) :
    R.visitInputNorm F j ^ p.toReal =
      ∑' a : Σ n, Fin (R.visitSize j n), ‖R.visitInput F j a.1 a.2‖ ^ p.toReal := by
  unfold visitInputNorm
  rw [← Real.rpow_mul (tsum_nonneg (fun _ => Real.rpow_nonneg (norm_nonneg _) _)),
    one_div_mul_cancel (ENNReal.toReal_ne_zero.mpr ⟨hp0, hpf⟩), Real.rpow_one]

theorem visitInput_prefix_bound (hp0 : p ≠ 0) (hpf : p ≠ ∞) (F : LebesgueLp ℂ p) (j n : ℕ) :
    (∑ l ∈ range n, ∑ i, ‖R.visitInput F j l i‖ ^ p.toReal) ^ (1 / p.toReal) ≤
      R.visitInputNorm F j := by
  classical
  let s := (range n).sigma (fun l => (univ : Finset (Fin (R.visitSize j l))))
  let w (a : Σ l, Fin (R.visitSize j l)) := ‖R.visitInput F j a.1 a.2‖ ^ p.toReal
  have hsum := (R.summable_visitPower hpf F j).sum_le_tsum s
    (fun i _ => Real.rpow_nonneg (norm_nonneg _) _)
  change (∑ l ∈ range n, ∑ i, ‖R.visitInput F j l i‖ ^ p.toReal) ^ (1 / p.toReal) ≤ _
  rw [show (∑ l ∈ range n, ∑ i, ‖R.visitInput F j l i‖ ^ p.toReal) = ∑ a ∈ s, w a from
    sum_sigma' (range n) (fun l => univ) (fun l i => w ⟨l, i⟩)]
  exact Real.rpow_le_rpow (sum_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)) hsum
    (one_div_nonneg.mpr (ENNReal.toReal_pos hp0 hpf).le)

/-- The root groups and the singleton never count the same coordinate. -/
theorem visitInputNorm_aggregate (hp0 : p ≠ 0) (hpf : p ≠ ∞) (F : LebesgueLp ℂ p)
    (s : Finset ℕ) :
    ‖R.rootCells.markedCoord 0 F‖ ^ p.toReal + ∑ j ∈ s, R.visitInputNorm F j ^ p.toReal ≤
      ‖R.rootCells.projection hpf F‖ ^ p.toReal := by
  let w := R.coordinatePower F
  have hw := R.summable_coordinatePower hpf F
  have hwR : Summable (fun a : (Σ j, Σ n, Fin (R.visitSize j n)) => w (Sum.inr a)) :=
    hw.comp_injective Sum.inr_injective
  have hwL : Summable (fun a : Unit => w (Sum.inl a)) :=
    hw.comp_injective Sum.inl_injective
  have htotal := Real.tsum_le_of_sum_le (R.coordinatePower_nonneg F) (R.sum_coordinatePower_le hpf F)
  change (∑' a, w a) ≤ _ at htotal
  rw [Summable.tsum_sum hwL hwR, tsum_fintype,
    show (univ : Finset Unit) = {()} by ext u; cases u; simp, sum_singleton,
    hwR.tsum_sigma' (fun j => R.summable_visitPower hpf F j)] at htotal
  apply le_trans _ htotal
  apply add_le_add le_rfl
  simp_rw [R.visitInputNorm_rpow hp0 hpf]
  have hs : Summable (fun j => ∑' a : Σ n, Fin (R.visitSize j n), ‖R.visitInput F j a.1 a.2‖ ^ p.toReal) :=
    (summable_sigma_of_nonneg (fun a => R.coordinatePower_nonneg F (Sum.inr a))).mp hwR |>.2
  exact hs.sum_le_tsum s (fun j _ => tsum_nonneg (fun a => Real.rpow_nonneg (norm_nonneg _) _))


/-- The disjoint region of private vectors born at visits to one root. -/
def visitRegion (j : ℕ) : Set ℝ :=
  ⋃ n, ⋃ i : Fin (R.visitSize j n), (R.cell (R.visitCellIndex j n i)).region

theorem visitRegion_disjoint : Pairwise (fun j k => Disjoint (R.visitRegion j) (R.visitRegion k)) := by
  intro j k h
  rw [Set.disjoint_left]
  intro x hx hy
  obtain ⟨n, hx⟩ := Set.mem_iUnion.mp hx
  obtain ⟨i, hx⟩ := Set.mem_iUnion.mp hx
  obtain ⟨l, hy⟩ := Set.mem_iUnion.mp hy
  obtain ⟨s, hy⟩ := Set.mem_iUnion.mp hy
  have hne : R.visitCellIndex j n i ≠ R.visitCellIndex k l s := by
    intro hidx
    have h' : (Sum.inr ⟨j,n,i⟩ : Unit ⊕ (Σ l, Σ m, Fin (R.visitSize l m))) =
        Sum.inr ⟨k,l,s⟩ := R.cellOfCoord_injective hidx
    have hp := Sum.inr.inj h'
    exact h (congrArg Sigma.fst hp)
  exact Set.disjoint_left.mp (R.cell_regions_disjoint hne) hx hy

theorem singleton_visitRegion_disjoint (j : ℕ) :
    Disjoint (R.cell 0).region (R.visitRegion j) := by
  rw [Set.disjoint_left]
  intro x hx hy
  obtain ⟨l, hy⟩ := Set.mem_iUnion.mp hy
  obtain ⟨s, hy⟩ := Set.mem_iUnion.mp hy
  have hne : 0 ≠ R.visitCellIndex j l s := by
    intro hidx
    have h' : (Sum.inl () : Unit ⊕ (Σ l, Σ m, Fin (R.visitSize l m))) = Sum.inr ⟨j,l,s⟩ := R.cellOfCoord_injective hidx
    cases h'
  exact Set.disjoint_left.mp (R.cell_regions_disjoint hne) hx hy

theorem rootCell_visitRegion_disjoint (j : ℕ) :
    Disjoint (R.cell (Nat.unpair (R.rootCode j)).1).region (R.visitRegion j) := by
  rw [Set.disjoint_left]
  intro x hx hy
  obtain ⟨n, hy⟩ := Set.mem_iUnion.mp hy
  obtain ⟨i, hy⟩ := Set.mem_iUnion.mp hy
  have hne : (Nat.unpair (R.rootCode j)).1 ≠ R.visitCellIndex j n i := by
    have hf : R.firstStage j ≤ R.visitStage j n := (R.visitStage_strictMono j).monotone (Nat.zero_le n)
    have hlen := List.IsPrefix.length_le (R.cells_prefix hf)
    have ha := R.rootCode_available_at_firstStage j
    unfold visitCellIndex
    omega
  exact Set.disjoint_left.mp (R.cell_regions_disjoint hne) hx hy

theorem rowSynthesis_visit_supported (j n : ℕ) (z : Fin (R.visitSize j n) → ℂ) :
    SupportedOn (rowSynthesis (R.visitRow j) n z) (R.visitRegion j) := by
  unfold rowSynthesis
  rw [Fintype.linearCombination_apply]
  apply SupportedOn.finset_sum
  intro i _
  have he := (R.visitPacket j n).row_supported i
  have hss : SupportedOn (R.visitRow j n i) (R.visitRegion j) := by
    apply he.mono
    intro x hx
    exact Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨i, by
      rw [R.visitCellIndex_eq_cell]
      change x ∈ ((R.step (R.visitStage j n)).coordinateCell
        (show Fin (R.step (R.visitStage j n)).packet.size from i)).region
      rw [(R.step (R.visitStage j n)).coordinate_region]
      exact hx⟩⟩
  filter_upwards [hss, Lp.coeFn_smul (z i) (R.visitRow j n i)] with x hx hsm hnot
  rw [hsm, Pi.smul_apply, hx hnot, smul_zero]

theorem rowSynthesis_visit_norm (hp0 : p ≠ 0) (hpf : p ≠ ∞)
    (j n : ℕ) (z : Fin (R.visitSize j n) → ℂ) :
    ‖rowSynthesis (R.visitRow j) n z‖ = (∑ i, ‖z i‖ ^ p.toReal) ^ (1 / p.toReal) := by
  unfold rowSynthesis
  rw [Fintype.linearCombination_apply]
  exact R.norm_privateVec_sum hp0 hpf univ z (fun i => ⟨R.visitStage j n + 1, i⟩)
    (fun i _ k _ h => heq_iff_eq.mp (Sigma.mk.inj_iff.mp h).2)

theorem rowSynthesis_visit_prefix_bound (hp0 : p ≠ 0) (hpf : p ≠ ∞)
    (F : LebesgueLp ℂ p) (j n : ℕ) :
    ‖∑ l ∈ range n, rowSynthesis (R.visitRow j) l (R.visitInput F j l)‖ ≤
      R.visitInputNorm F j := by
  classical
  let s := (range n).sigma (fun l => (univ : Finset (Fin (R.visitSize j l))))
  let z (a : Σ l, Fin (R.visitSize j l)) := R.visitInput F j a.1 a.2
  let f (a : Σ l, Fin (R.visitSize j l)) : Σ t, Fin (R.blockSize t) :=
    ⟨R.visitStage j a.1 + 1, a.2⟩
  have hf : Function.Injective f := by
    intro a b h
    have ha : R.coordAddr (Sum.inr ⟨j,a⟩) = R.coordAddr (Sum.inr ⟨j,b⟩) := h
    exact heq_iff_eq.mp (Sigma.mk.inj_iff.mp (Sum.inr.inj (R.coordAddr_injective ha))).2
  have hn := R.norm_privateVec_sum hp0 hpf s z f hf.injOn
  unfold s at hn
  rw [Finset.sum_sigma, Finset.sum_sigma] at hn
  unfold rowSynthesis
  simp only [Fintype.linearCombination_apply]
  exact hn.trans_le (R.visitInput_prefix_bound hp0 hpf F j n)

theorem visitZeta_eq_neg_sum (j n : ℕ) :
    rowZeta (R.visitRow j) (R.rootVec j) (primalScale p.toReal 2) p.toReal n =
      -(∑ l ∈ range n, primalScale p.toReal 2 ^ (n - l) • R.visitAverage j l) := by
  unfold rowZeta
  rw [residual_eq_sub_sum]
  have he (l : ℕ) :
      rowSynthesis (R.visitRow j) l (blockUnit p.toReal (R.visitSize j l)) = R.visitAverage j l := by
    rw [rowSynthesis, Fintype.linearCombination_apply, R.visitAverage_eq_sum]
  simp only [he]
  abel

theorem visitZeta_supported (j n : ℕ) :
    SupportedOn (rowZeta (R.visitRow j) (R.rootVec j) (primalScale p.toReal 2) p.toReal n)
      (R.visitRegion j) := by
  rw [R.visitZeta_eq_neg_sum, ← neg_one_smul ℝ]
  apply SupportedOn.real_smul
  apply SupportedOn.finset_sum
  intro l _
  apply SupportedOn.real_smul
  rw [R.visitAverage_eq_sum]
  exact R.rowSynthesis_visit_supported j l (blockUnit p.toReal (R.visitSize j l))

theorem norm_visitZeta_le (hp0 : p ≠ 0) (hpf : p ≠ ∞) (j n : ℕ) :
    ‖rowZeta (R.visitRow j) (R.rootVec j) (primalScale p.toReal 2) p.toReal n‖ ≤ 1 := by
  let ζ := rowZeta (R.visitRow j) (R.rootVec j) (primalScale p.toReal 2) p.toReal n
  have hζ : R.visitTarget j n = primalScale p.toReal 2 ^ n • R.rootVec j + ζ := by
    rw [R.visitTarget_eq_residual]
    have he (l : ℕ) :
        rowSynthesis (R.visitRow j) l (blockUnit p.toReal (R.visitSize j l)) = R.visitAverage j l := by
      rw [rowSynthesis, Fintype.linearCombination_apply, R.visitAverage_eq_sum]
    simp only [ζ, rowZeta, he]
    abel
  have hf : SupportedOn (R.rootVec j) (R.cell (Nat.unpair (R.rootCode j)).1).region :=
    (R.cell _).rootVec_supported _
  have hdis := (hf.real_smul (primalScale p.toReal 2 ^ n)).ae_disjoint (R.visitZeta_supported j n)
    (R.rootCell_visitRegion_disjoint j)
  have hpow := norm_add_rpow_of_ae_disjoint _ _ hp0 hpf hdis
  rw [← hζ, (R.visitTarget_valid j n).2.1, Real.one_rpow] at hpow
  apply (Real.rpow_le_rpow_iff (norm_nonneg _) zero_le_one (ENNReal.toReal_pos hp0 hpf)).mp
  rw [Real.one_rpow, hpow]
  exact le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _)

theorem rowCutPart_visit_supported (ρ ξ : ℂ) (y : (n : ℕ) → Fin (R.visitSize j n) → ℂ)
    (n k : ℕ) :
    SupportedOn (rowCutPart (R.visitRow j) (R.rootVec j) (primalScale p.toReal 2) p.toReal ρ ξ y n k)
      (R.visitRegion j) := by
  unfold rowCutPart
  rw [sub_eq_add_neg, ← neg_smul]
  apply SupportedOn.add
  · exact (SupportedOn.finset_sum _ _ (fun l _ => R.rowSynthesis_visit_supported j l _)).add
      (R.rowSynthesis_visit_supported j n _)
  · let θ := -rowCutTheta p.toReal ρ ξ y n k
    have hs := R.visitZeta_supported j n
    filter_upwards [hs, Lp.coeFn_smul θ
      (rowZeta (R.visitRow j) (R.rootVec j) (primalScale p.toReal 2) p.toReal n)]
      with x hx hsm hnot
    rw [hsm, Pi.smul_apply, hx hnot, smul_zero]

end ShowcaseProofs.SignedRun
