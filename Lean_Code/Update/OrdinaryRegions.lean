module

public import Lean_Code.Update.Selection
public import Lean_Code.ShowcaseProofs.D.StageHistoryInterleave
public import Lean_Code.ShowcaseProofs.D.StageReferenceBasis
public import Lean_Code.ShowcaseProofs.C.RunCutoff

@[expose] public section

/-! Localized projections on shells. A spare annulus allows the enlarged
kernel construction to supply a uniformly controlled basis for every stage. -/

noncomputable section
open MeasureTheory Filter StructuredBases ShowcaseProofs ShowcaseProofs.D Set
open PositiveBiorthogonal (cut coeFn_cut cut_norm_le cut_eq_zero cut_eq_self cut_cut_of_subset
  LocalizedOperator disjoint_operator_sum norm_rpow_sum_of_disjoint)
open scoped ENNReal Topology
namespace SCSUpdate.Ordinary
variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : ℝ} {S : Set ℝ} {g : RealLp p}

def window (r : ℝ) : Set ℝ := {x | |x| ≤ r}

theorem window_meas (r : ℝ) : MeasurableSet (window r) :=
  measurableSet_le measurable_id.abs measurable_const

theorem window_bounded (r : ℝ) : Bornology.IsBounded (window r) :=
  (isCompact_Icc (a := -r) (b := r)).isBounded.subset (fun _ hx => abs_le.mp hx)

theorem window_mono : Monotone window :=
  fun _ _ h _ hx => le_trans hx h

theorem annulus_pos {r r' : ℝ} (hr : 0 ≤ r) (h : r < r') :
    volume (window r' \ window r) ≠ 0 := by
  have hs : Ioc r r' ⊆ window r' \ window r := by
    intro x hx
    simp only [window, Set.mem_sdiff, mem_ofPred_eq, abs_of_nonneg (hr.trans hx.1.le), not_le]
    exact ⟨hx.2, hx.1⟩
  have hv : 0 < volume (Ioc r r') := by
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_pos.mpr (by linarith)
  exact (hv.trans_le (measure_mono hs)).ne'

omit [Fact (1 ≤ p)] in
theorem support_mono {U V : Set ℝ} (h : U ⊆ V) :
    supportedSubmodule (p := p) U ≤ supportedSubmodule V := by
  intro f hf
  change ∀ᵐ x, x ∉ V → f x = 0
  filter_upwards [hf] with x hx hV
  exact hx (mt (@h x) hV)

omit [Fact (1 ≤ p)] in
theorem off_cut {U V : Set ℝ} (hU : MeasurableSet U) (hd : Disjoint U V)
    {f : RealLp p} (hf : f ∈ supportedSubmodule V) : cut U hU f = 0 := by
  apply cut_eq_zero
  filter_upwards [hf] with x hx hu
  exact hx (disjoint_left.mp hd hu)

def syn (F : Block p) := Fintype.linearCombination ℝ F.y
abbrev space (F : Block p) := LinearMap.range (syn F)
theorem syn_apply (F : Block p) (b : Fin F.n → ℝ) : syn F b = F.synth b := rfl
theorem syn_inj (F : Block p) : Function.Injective (syn F) :=
  fun _ _ h => funext (Fintype.linearIndependent_iffₛ.mp F.lin _ _ h)
theorem space_eq (F : Block p) : space F = Submodule.span ℝ (range F.y) :=
  Fintype.range_linearCombination ℝ F.y

def functional (F : Block p) : space F →L[ℝ] ℝ :=
  (F.ell.comp (LinearEquiv.ofInjective (syn F) (syn_inj F)).symm.toLinearMap).toContinuousLinearMap

theorem functional_syn (F : Block p) (b : Fin F.n → ℝ) (h : syn F b ∈ space F) :
    functional F ⟨syn F b, h⟩ = F.ell b := by
  let e := LinearEquiv.ofInjective (syn F) (syn_inj F)
  change F.ell (e.symm (e b)) = _
  rw [e.symm_apply_apply]

/-- Shell data independent of the target and accuracy used to choose it. -/
structure Shell (p : ℝ≥0∞) [Fact (1 ≤ p)] (C : ℝ) where
  F : Block p
  cuts : F.Cuts C
  d : ℝ
  lower : 2 ≤ d
  upper : d ≤ C
  estimate : ∀ b, |F.ell b| ≤ d * ‖syn F b‖
  v : Fin F.n → ℝ
  unit : ‖syn F v‖ = 1
  norming : F.ell v = d
  R : HistoryRegion p C
  T : RealLp p →L[ℝ] RealLp p
  localized : LocalizedOperator R.set R.measurable T
  bound : ‖T‖ ≤ C
  mem : ∀ f, T f ∈ space F
  fix : ∀ f, f ∈ space F → T f = f
  kernel : ∀ f, f ∈ R.space ↔ f ∈ supportedSubmodule R.set ∧ T f = 0

namespace Shell
variable (A : Shell p C)

def u : RealLp p := syn A.F A.v
def read : RealLp p →L[ℝ] ℝ := (functional A.F).comp (A.T.codRestrict _ A.mem)
theorem read_syn (b : Fin A.F.n → ℝ) : A.read (syn A.F b) = A.F.ell b := by
  have he : A.T.codRestrict _ A.mem (syn A.F b) = ⟨syn A.F b, LinearMap.mem_range_self _ _⟩ :=
    Subtype.ext (A.fix _ (LinearMap.mem_range_self _ _))
  rw [read, ContinuousLinearMap.comp_apply, he, functional_syn]

theorem read_eq (x : RealLp p) : A.read (A.T x) = A.read x := by
  unfold read
  simp only [ContinuousLinearMap.comp_apply]
  congr 1
  exact Subtype.ext (A.fix _ (A.mem x))

theorem read_le (x : RealLp p) : |A.read x| ≤ A.d * ‖A.T x‖ := by
  rw [← A.read_eq x]
  obtain ⟨b, hb⟩ := A.mem x
  rw [← hb, A.read_syn]
  exact A.estimate b

theorem supported : space A.F ≤ supportedSubmodule A.R.set := by
  intro f hf
  rw [← A.fix f hf]
  exact A.localized.output f

theorem u_mem : A.u ∈ space A.F := LinearMap.mem_range_self _ _
theorem u_supported : A.u ∈ supportedSubmodule A.R.set := A.supported A.u_mem
theorem norm_u : ‖A.u‖ = 1 := A.unit
theorem read_u : A.read A.u = A.d := (A.read_syn _).trans A.norming
theorem d_pos : 0 < A.d := lt_of_lt_of_le (by norm_num) A.lower

end Shell

/-- Localize the supplied projection, then use an extra annulus to build
a basis of its enlarged kernel. -/
theorem exists_shell (hf : p ≠ ∞) {F : Block p} (hcuts : F.Cuts C)
    (hcomp : F.Complemented C) {d : ℝ} (hd : d ∈ Icc (2:ℝ) C) (hfn : F.FunctionalNorm d)
    {W V : Set ℝ} (hW : MeasurableSet W) (hV : MeasurableSet V) (hdis : Disjoint W V)
    (hb : Bornology.IsBounded W) (hb' : Bornology.IsBounded V)
    (hw : volume W ≠ 0) (hv : volume V ≠ 0) (hs : space F ≤ supportedSubmodule W) :
    ∃ A : Shell p C, A.F = F ∧ A.R.set = W ∪ V := by
  obtain ⟨P, hn, hfix, hmem⟩ := hcomp
  rw [← space_eq F] at hmem
  have hp (f : RealLp p) (h : f ∈ space F) : P f = f := by
    obtain ⟨b, rfl⟩ := h
    simp only [syn_apply, Block.synth, map_sum, map_smul, hfix]
  let Q := (P.comp (supportedSubmodule W).subtypeL).codRestrict (supportedSubmodule W)
    (fun x => hs (hmem x.val))
  have hid (x) : Q (Q x) = Q x := Subtype.ext (hp _ (hmem x.val))
  have hq : ‖Q‖ ≤ C := ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg P).trans hn) fun x =>
    (P.le_opNorm x.val).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
  let R := HistoryRegion.kernel hf W V hW hV hdis hb hb' hw hv Q hid hq
  let T := extendShellProjection W hW (supportedSubmodule W) Q
  have hl := extendShellProjection_localized W hW (supportedSubmodule W) le_rfl Q
  obtain ⟨hest, v, hu, he⟩ := hfn
  refine ⟨⟨F, hcuts, d, hd.1, hd.2, hest, v, hu, he, R, T, ⟨?_, ?_⟩,
    (norm_extendShellProjection_le _ _ _ _).trans hq,
    fun f => hmem (cut W hW f), ?_, ?_⟩, rfl, rfl⟩
  · intro f
    change T f = T (cut (W ∪ V) (hW.union hV) f)
    rw [hl.input f, hl.input (cut (W ∪ V) (hW.union hV) f), cut_cut_of_subset _ _ _ _ subset_union_left]
  · exact fun f => support_mono subset_union_left (hl.output f)
  · intro f ha
    change P (cut W hW f) = f
    rw [cut_eq_self _ _ _ (hs ha), hp f ha]
  · intro f
    change f ∈ supportedEnlargedRegionKernel W V hW Q ↔ _
    rw [supportedEnlargedRegionKernel_mem_iff]
    exact ⟨fun ⟨h, h0⟩ => ⟨h, congrArg Subtype.val h0⟩,
      fun ⟨h,h0⟩ => ⟨h, Subtype.ext h0⟩⟩

/-- At stage s take the inner cutoff above the current radius plus s.
Keeping the shifts inside the new radius enforces separation at every later stage. -/
structure Step (g : RealLp p) (S : Set ℝ) (C e : ℝ) (s : ℕ) (r : ℝ) (h : RealLp p) where
  A : Shell p C
  r' : ℝ
  growth : r + s < r'
  shell : A.R.set = window r' \ window r
  shifts : ∀ i, A.F.a i ∈ S ∧ r + s < |A.F.a i| ∧ |A.F.a i| ≤ r'
  gap : ∀ i j, i ≠ j → (s : ℝ) < |A.F.a i - A.F.a j|
  error : A.F.Error g h e

theorem step_exists (hf : p ≠ ∞) (supply : Supply g S C false)
    (s : ℕ) {e r : ℝ} (he : 0 < e) (hr : 0 < r)
    {h : RealLp p} (hh : ‖h‖ = 1) (hs : h ∈ supportedSubmodule (window r)) :
    Nonempty (Step g S C e s r h) := by
  obtain ⟨R, hR⟩ := exists_nat_gt (r + s)
  have hrR : r < R := by linarith
  have htarget : Target R h := by
    refine ⟨hh, ?_⟩
    filter_upwards [hs] with x hx h1 using hx (not_le.mpr (hrR.trans h1))
  have hpos : 0 < R := by exact_mod_cast hr.trans hrR
  obtain ⟨F, ⟨⟨hshift, hgap, ρ, hρ, hy⟩, hcuts, hcomp, herr, d, hd, hn⟩, -⟩ :=
    supply R hpos h htarget (by simp) _ he
  let r' := ρ + 1 + ∑ i, |F.a i|
  have hg : ρ < r' := by
    have := Finset.sum_nonneg (s := Finset.univ) fun i _ => abs_nonneg (F.a i)
    unfold r'
    linarith
  let W := window ρ \ window r
  let V := window r' \ window ρ
  have hW : space F ≤ supportedSubmodule W := by
    rw [space_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change ∀ᵐ x, x ∉ W → F.y i x = 0
    filter_upwards [hy i] with x hx hout
    by_contra hne
    exact hout ⟨(hx hne).2, not_le.mpr (hrR.trans (hx hne).1)⟩
  obtain ⟨A, hAF, hreg⟩ := exists_shell hf hcuts hcomp hd hn
    ((window_meas ρ).diff (window_meas r)) ((window_meas r').diff (window_meas ρ))
    (disjoint_left.mpr fun _ h1 h2 => h2.2 h1.1)
    ((window_bounded _).subset sdiff_subset) ((window_bounded _).subset sdiff_subset)
    (annulus_pos hr.le (hrR.trans hρ)) (annulus_pos (hr.trans (hrR.trans hρ)).le hg) hW
  refine ⟨⟨A, r', hR.trans (hρ.trans hg), ?_, ?_, ?_, ?_⟩⟩
  · rw [hreg]
    have h1 := window_mono (hrR.trans hρ).le
    have h2 := window_mono hg.le
    grind
  · rw [hAF]
    intro i
    refine ⟨(hshift i).1, hR.trans (hshift i).2, ?_⟩
    have hh := Finset.single_le_sum (f := fun i => |F.a i|) (fun i _ => abs_nonneg _)
      (Finset.mem_univ i)
    unfold r'
    linarith
  · rw [hAF]
    intro i j hij
    exact lt_trans (by linarith) (hgap i j hij)
  · rw [hAF]
    exact herr

end SCSUpdate.Ordinary
