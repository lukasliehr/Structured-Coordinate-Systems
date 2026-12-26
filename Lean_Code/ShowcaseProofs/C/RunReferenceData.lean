module

public import Lean_Code.ShowcaseProofs.C.RunCells
public import Lean_Code.ShowcaseProofs.C.RootSpace
public import Lean_Code.ShowcaseProofs.C.GreedyBlocks

@[expose] public section

/-! The chronological reference vectors and their common birth data. -/

noncomputable section

open Filter Finset MeasureTheory Set
open scoped ENNReal Topology
open SchauderTranslates.LpConstruction
open StructuredBases.PositiveTranslates.Forest
open StructuredBases

namespace ShowcaseProofs.SignedRun

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {κ : ℝ} (R : SignedRun p κ)

def rootCells : RootCellSystem p where
  region c := (R.cell c).region
  measurable c := (R.cell c).meas
  disjoint := R.cell_regions_disjoint
  cover := R.cell_regions_cover
  haar c := (R.cell c).haar
  marked c := (R.cell c).coordinate
  pick := R.rootPairEquiv
  pick_order c := by
    intro k l hkl
    let i := R.rootPairEquiv.symm (c, k)
    let j := R.rootPairEquiv.symm (c, l)
    have hi : R.rootCode i = Nat.pair c k := by
      have h := R.rootPairEquiv.apply_symm_apply (c, k)
      change Nat.unpair (R.rootCode i) = (c, k) at h
      exact (Nat.pair_unpair _).symm.trans (congrArg (fun a : ℕ × ℕ => Nat.pair a.1 a.2) h)
    have hj : R.rootCode j = Nat.pair c l := by
      have h := R.rootPairEquiv.apply_symm_apply (c, l)
      change Nat.unpair (R.rootCode j) = (c, l) at h
      exact (Nat.pair_unpair _).symm.trans (congrArg (fun a : ℕ × ℕ => Nat.pair a.1 a.2) h)
    exact R.rootCode_withinCell_order hi hj hkl

theorem rootCells_rootVec (j : ℕ) : R.rootCells.rootVec j = R.rootVec j := rfl

def blockSize : ℕ → ℕ
  | 0 => 1
  | t + 1 => (R.step t).packet.size

@[simp] theorem blockSize_zero : R.blockSize 0 = 1 := rfl

@[simp] theorem blockSize_succ (t : ℕ) : R.blockSize (t + 1) = (R.step t).packet.size := rfl

theorem blockSize_eq_lastSize (t : ℕ) : R.blockSize t = (R.state t).lastSize := by
  cases t with
  | zero => exact R.size_zero.symm
  | succ t => exact (R.step t).size_eq.symm

theorem blockSize_pos (t : ℕ) : 0 < R.blockSize t := by
  rw [R.blockSize_eq_lastSize]
  exact (R.state t).lastSize_pos

theorem blockSize_double (t : ℕ) : 2 * R.blockSize t ≤ R.blockSize (t + 1) := by
  rw [R.blockSize_eq_lastSize t, R.blockSize_succ]
  exact (R.step t).packet.size_ge

theorem blockOffset_eq_count (t : ℕ) : blockOffset R.blockSize (t + 1) = (R.state t).count := by
  induction t with
  | zero => rw [blockOffset_succ, blockOffset_zero, blockSize_zero, R.count_zero, zero_add]
  | succ t ih =>
      rw [blockOffset_succ, ih, R.blockSize_succ, (R.step t).count_eq]

def packetIndex : (Σ t, Fin (R.blockSize t)) ≃ ℕ := blockIndexEquiv R.blockSize_pos

def packetAddress (m : ℕ) : Σ t, Fin (R.blockSize t) := R.packetIndex.symm m

theorem packetAddress_birth (i : ℕ) : (R.packetAddress i).1 = birthBlock R.blockSize_pos i := rfl

def privateOnBlock : (t : ℕ) → Fin (R.blockSize t) → LebesgueLp ℂ p
  | 0, _ => intervalAtom p (0, 1)
  | t + 1, i => (R.step t).packet.row i

def privateCell : (t : ℕ) → Fin (R.blockSize t) → ℕ
  | 0, _ => 0
  | t + 1, i => (R.state t).cells.length + i

theorem privateCell_injective :
    Function.Injective (fun j : Σ t, Fin (R.blockSize t) => R.privateCell j.1 j.2) := by
  have hmono : StrictMono (fun t => (R.state t).cells.length) := by
    apply strictMono_nat_of_lt_succ
    intro t
    rw [R.cells_length_succ]
    omega
  have hstage (t s : ℕ) (h : t < s) (i : Fin (R.blockSize t)) (j : Fin (R.blockSize s)) :
      R.privateCell t i < R.privateCell s j := by
    cases t with
    | zero =>
      obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h)
      change 0 < (R.state s).cells.length + j.val
      have := R.cells_length_ge s
      omega
    | succ t =>
      obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
      have hts : t + 1 ≤ s := by omega
      have hbound := hmono.monotone hts
      rw [R.cells_length_succ] at hbound
      change (R.state t).cells.length + i.val < (R.state s).cells.length + j.val
      have hi : i.val < (R.step t).packet.size := i.isLt
      omega
  rintro ⟨t,i⟩ ⟨s,j⟩ h
  rcases lt_trichotomy t s with ht | rfl | hs
  · exact (ne_of_lt (hstage t s ht i j) h).elim
  · congr 1
    apply Fin.ext
    cases t with
    | zero =>
      have hi : i.val < 1 := by simpa only [R.blockSize_zero] using i.isLt
      have hj : j.val < 1 := by simpa only [R.blockSize_zero] using j.isLt
      omega
    | succ t =>
      change (R.state t).cells.length + i.val = (R.state t).cells.length + j.val at h
      omega
  · exact (ne_of_gt (hstage s t hs j i) h).elim

theorem privateOnBlock_eq_cellVec (t : ℕ) (i : Fin (R.blockSize t)) :
    R.privateOnBlock t i = R.rootCells.cellVec (R.privateCell t i) 0 := by
  cases t with
  | zero => exact R.cell_zero_singleton.2.symm
  | succ t =>
    change (R.step t).packet.row i =
      (((R.cell ((R.state t).cells.length + i)).haar).basis 0).val
    rw [R.cell_at_row_birth t i]
    exact ((R.step t).coordinate_first i).symm

theorem marked_privateCell (t : ℕ) (i : Fin (R.blockSize t)) :
    R.rootCells.marked (R.privateCell t i) = true := by
  cases t with
  | zero => exact R.cell_zero_singleton.1
  | succ t =>
    change (R.cell ((R.state t).cells.length + i)).coordinate = true
    rw [R.cell_at_row_birth t i]
    exact (R.step t).coordinate_marked i

def blockScale : ℕ → ℝ
  | 0 => 1
  | t + 1 => (R.step t).packet.scale

def blockResidual : ℕ → LebesgueLp ℂ p
  | 0 => 0
  | t + 1 => (R.state t).target

def shiftOnBlock : (t : ℕ) → Fin (R.blockSize t) → ℝ
  | 0, _ => 0
  | t + 1, i => (R.step t).packet.shift i

def unscaledOnBlock (t : ℕ) (i : Fin (R.blockSize t)) : LebesgueLp ℂ p :=
  R.privateOnBlock t i + dualScale p.toReal (R.blockSize t) • R.blockResidual t

def unscaledVec (m : ℕ) : LebesgueLp ℂ p :=
  R.unscaledOnBlock (R.packetAddress m).1 (R.packetAddress m).2

def referenceVec (m : ℕ) : LebesgueLp ℂ p :=
  R.blockScale (R.packetAddress m).1 • R.unscaledVec m

def realGenerator (t : ℕ) : LebesgueLp ℝ p :=
  realPartLp p volume (R.state t).generator

def flatShift (m : ℕ) : ℝ := R.shiftOnBlock (R.packetAddress m).1 (R.packetAddress m).2

theorem complexify_realGenerator (t : ℕ) :
    complexifyLp p volume (R.realGenerator t) = (R.state t).generator :=
  complexifyLp_realPartLp_of_compactStep (R.state t).generator_step

theorem referenceVec_birth (m : ℕ) :
    R.referenceVec m = complexifyLp p volume
      (translate (R.flatShift m) (R.realGenerator (birthBlock R.blockSize_pos m))) := by
  rw [complexifyLp_translate, complexify_realGenerator, ← R.packetAddress_birth]
  unfold referenceVec unscaledVec flatShift
  rcases R.packetAddress m with ⟨t, i⟩
  cases t with
  | zero =>
      simp [blockScale, unscaledOnBlock, privateOnBlock, blockResidual, shiftOnBlock,
        R.generator_zero, translate_zero]
  | succ t =>
      change (R.step t).packet.scale • ((R.step t).packet.row i +
        dualScale p.toReal (R.step t).packet.size • (R.state t).target) =
          translate ((R.step t).packet.shift i) (R.state (t + 1)).generator
      rw [(R.step t).generator_eq]
      exact ((R.step t).packet.translate_eq i).symm

theorem realGenerator_edit_le (t : ℕ) :
    ‖R.realGenerator (t + 1) - R.realGenerator t‖ ≤ (R.state t).tolerance := by
  rw [← norm_complexifyLp, map_sub, R.complexify_realGenerator, R.complexify_realGenerator,
    (R.step t).generator_eq]
  exact (R.step t).packet.edit_norm_le

theorem norm_blockScale_bounds (t : ℕ) : 1 / 2 ≤ R.blockScale t ∧ R.blockScale t ≤ 4 := by
  cases t with
  | zero => norm_num [blockScale]
  | succ t => exact ⟨(R.step t).packet.scale_lower, (R.step t).packet.scale_upper⟩

theorem norm_blockResidual_le (t : ℕ) : ‖R.blockResidual t‖ ≤ 1 := by
  cases t with
  | zero => simp [blockResidual]
  | succ t => exact (R.state t).target_valid.2.1.le

theorem norm_referenceVec_lower (hp0 : p ≠ 0) (hpf : p ≠ ∞) (m : ℕ) :
    1 / 2 ≤ ‖R.referenceVec m‖ := by
  unfold referenceVec unscaledVec
  rcases R.packetAddress m with ⟨t, i⟩
  have hscale := R.norm_blockScale_bounds t
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ R.blockScale t)]
  have hvec : 1 ≤ ‖R.unscaledOnBlock t i‖ := by
    cases t with
    | zero =>
        simp [unscaledOnBlock, privateOnBlock, blockResidual, norm_intervalAtom p hp0 hpf]
    | succ t =>
        let P := (R.step t).packet
        have hs := (R.state t).target_valid.2.2.real_smul (dualScale p.toReal P.size)
        have hd := (P.row_supported i).ae_disjoint hs (P.carrier_outside i)
        have hr := ENNReal.toReal_pos hp0 hpf
        apply (Real.rpow_le_rpow_iff zero_le_one (norm_nonneg _) hr).mp
        change (1 : ℝ) ^ p.toReal ≤
          ‖P.row i + dualScale p.toReal P.size • (R.state t).target‖ ^ p.toReal
        have hn := P.row_norm i
        rw [norm_add_rpow_of_ae_disjoint _ _ hp0 hpf hd, hn, Real.one_rpow]
        exact le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _)
  calc
    _ ≤ R.blockScale t := hscale.1
    _ = R.blockScale t * 1 := (mul_one _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hvec (by linarith)


theorem privateOnBlock_supported (t : ℕ) (i : Fin (R.blockSize t)) :
    SupportedOn (R.privateOnBlock t i) (R.cell (R.privateCell t i)).region := by
  rw [R.privateOnBlock_eq_cellVec]
  exact ((R.cell _).haar.basis 0).property

theorem norm_privateOnBlock (t : ℕ) (i : Fin (R.blockSize t)) :
    ‖R.privateOnBlock t i‖ = 1 := by
  rw [R.privateOnBlock_eq_cellVec]
  exact (R.cell _).haar.norm 0

theorem privateVec_power {ι : Type*} (hp0 : p ≠ 0) (hpf : p ≠ ∞)
    (s : Finset ι) (a : ι → ℂ) (f : ι → (Σ t, Fin (R.blockSize t)))
    (hf : Set.InjOn f (↑s : Set ι)) :
    ‖∑ j ∈ s, a j • R.privateOnBlock (f j).1 (f j).2‖ ^ p.toReal =
      ∑ j ∈ s, ‖a j‖ ^ p.toReal := by
  rw [norm_finset_sum_rpow s _ hp0 hpf]
  · exact sum_congr rfl (fun j _ => by rw [norm_smul, R.norm_privateOnBlock, mul_one])
  · intro i hi j hj hij
    have hne : f i ≠ f j := fun h => hij (hf hi hj h)
    have hdis := R.cell_regions_disjoint (fun h => hne (R.privateCell_injective h))
    have hsup (k : ι) :
        SupportedOn (a k • R.privateOnBlock (f k).1 (f k).2) (R.cell (R.privateCell (f k).1 (f k).2)).region := by
      have hs := R.privateOnBlock_supported (f k).1 (f k).2
      filter_upwards [hs, Lp.coeFn_smul (a k) (R.privateOnBlock (f k).1 (f k).2)] with x hx hsm hmem
      rw [hsm, Pi.smul_apply, hx hmem, smul_zero]
    exact (hsup i).ae_disjoint (hsup j) hdis

theorem norm_privateVec_sum {ι : Type*} (hp0 : p ≠ 0) (hpf : p ≠ ∞)
    (s : Finset ι) (a : ι → ℂ) (f : ι → (Σ t, Fin (R.blockSize t)))
    (hf : Set.InjOn f (↑s : Set ι)) :
    ‖∑ j ∈ s, a j • R.privateOnBlock (f j).1 (f j).2‖ =
      (∑ j ∈ s, ‖a j‖ ^ p.toReal) ^ (1 / p.toReal) := by
  rw [← R.privateVec_power hp0 hpf s a f hf, one_div,
    Real.rpow_rpow_inv (norm_nonneg _) (ENNReal.toReal_ne_zero.mpr ⟨hp0,hpf⟩)]

theorem dualScale_eq_rpow_inv {r : ℝ} (hr : 1 < r) {n : ℕ} (hn : 0 < n) :
    dualScale r n = (1 / (n : ℝ)) ^ (1 / Real.conjExponent r) := by
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [dualScale, Real.div_rpow (by norm_num) hnr.le, Real.one_rpow, one_div, ← Real.rpow_neg hnr.le]
  congr 1
  have he : Real.conjExponent r = r / (r - 1) := rfl
  rw [he]
  have hr' : 0 < r := by linarith
  field_simp [hr'.ne', (sub_pos.mpr hr).ne']

/-- The coefficient estimates and the block criterion use the same reference columns. -/
def greedyBlockData (hp0 : p ≠ 0) (hpf : p ≠ ∞)
    (b : SchauderBasis ℂ (LebesgueLp ℂ p)) (hb : ∀ n, b n = R.referenceVec n) :
    GreedyBlockData b p.toReal (Real.conjExponent p.toReal) where
  size := R.blockSize
  size_zero := R.blockSize_zero
  size_double := R.blockSize_double
  block := birthBlock R.blockSize_pos
  ending t := blockOffset R.blockSize (t + 1)
  early_iff := fun t i => (birthBlock_le_iff R.blockSize_pos i t).symm
  card_le_size := card_le_size_of_birthBlock R.blockSize_pos
  privateVec m := R.privateOnBlock (R.packetAddress m).1 (R.packetAddress m).2
  residual := R.blockResidual
  privateScale t := (R.blockScale t : ℂ)
  residualScale t := ((R.blockScale t * dualScale p.toReal (R.blockSize t) : ℝ) : ℂ)
  atom := by
    intro i
    rw [hb i]
    unfold referenceVec unscaledVec unscaledOnBlock
    rw [← R.packetAddress_birth, smul_add, smul_smul, Complex.ofReal_mul]
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ),
      RCLike.ofReal_mul]
    rfl
  norm_residual := R.norm_blockResidual_le
  synth_private := fun s a => (R.norm_privateVec_sum hp0 hpf s a R.packetAddress
    R.packetIndex.symm.injective.injOn).le

end ShowcaseProofs.SignedRun
