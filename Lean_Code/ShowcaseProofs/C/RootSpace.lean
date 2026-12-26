module

public import Lean_Code.PositiveTranslates.Global.LocalCoordinates
public import Lean_Code.SchauderTranslates.Lp.DisjointLpSynthesis
public import Lean_Code.ShowcaseProofs.C.CellBasis

@[expose] public section

/-! Coordinate projections and lower estimates for disjointly supported local bases. -/

noncomputable section

open Filter Finset MeasureTheory Set
open scoped ENNReal Topology
open SchauderTranslates.LpConstruction
open StructuredBases.PositiveTranslates (lpCellProjection_eq_zero_of_supported)

namespace ShowcaseProofs

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Disjoint unit coordinate cells with norming functionals admit a contractive
projection. Its series is indexed by all cells, with zero terms in the gaps. -/
theorem exists_signedCoordinateProjection (hpf : p ≠ ∞)
    (A : ℕ → Set ℝ) (hA : ∀ c, MeasurableSet (A c))
    (hdis : Pairwise fun i j => Disjoint (A i) (A j))
    (e : ℕ → LebesgueLp ℂ p) (he : ∀ c, SupportedOn (e c) (A c))
    (he1 : ∀ c, ‖e c‖ = 1) (φ : ℕ → LebesgueLp ℂ p →L[ℂ] ℂ) (coord : ℕ → Bool)
    (hφ : ∀ c x, ‖φ c x‖ ≤ ‖lpCellProjection p volume (A c) (hA c) x‖)
    (hφe : ∀ c, φ c (e c) = if coord c then 1 else 0)
    (hgap : ∀ c, coord c = false → φ c = 0) :
    ∃ P : LebesgueLp ℂ p →L[ℂ] LebesgueLp ℂ p, ‖P‖ ≤ 1 ∧
      (∀ x, HasSum (fun c => φ c x • e c) (P x)) ∧
      (∀ c x, φ c (P x) = φ c x) ∧
      ∀ x, P (P x) = P x := by
  classical
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le (Fact.out : 1 ≤ p))
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hpf
  have hbound (x : LebesgueLp ℂ p) (s : Finset ℕ) :
      ∑ c ∈ s, ‖φ c x‖ ^ p.toReal ≤ ‖x‖ ^ p.toReal :=
    (sum_le_sum (fun c _ => Real.rpow_le_rpow (norm_nonneg _) (hφ c x) hr.le)).trans
      (StructuredBases.PositiveTranslates.sum_norm_lpCellProjection_rpow_le hA hdis hpf s x)
  let L : LebesgueLp ℂ p →ₗ[ℂ] lp (fun _ : ℕ => ℂ) p :=
    { toFun := fun x => ⟨fun c => φ c x, memℓp_gen' (hbound x)⟩
      map_add' := fun x y => lp.ext (funext (fun c => map_add (φ c) x y))
      map_smul' := fun c x => lp.ext (funext (fun i => map_smul (φ i) c x)) }
  have hL (x : LebesgueLp ℂ p) : ‖L x‖ ≤ ‖x‖ :=
    lp.norm_le_of_forall_sum_le hr (norm_nonneg _) (hbound x)
  let P := (disjointLpSynthesis e).comp (L.mkContinuous 1 (fun x => by simpa using hL x))
  have hea : Pairwise fun i j => ∀ᵐ x ∂volume, e i x = 0 ∨ e j x = 0 :=
    fun i j hij => (he i).ae_disjoint (he j) (hdis hij)
  have hseries (x : LebesgueLp ℂ p) : HasSum (fun c => φ c x • e c) (P x) :=
    disjointLpSynthesis_hasSum hp0 hpf e he1 hea (L x)
  have hPnorm (x : LebesgueLp ℂ p) : ‖P x‖ ≤ ‖x‖ := by
    change ‖disjointLpSynthesis e (L x)‖ ≤ ‖x‖
    rw [disjointLpSynthesis_norm hp0 hpf e he1 hea]
    exact hL x
  have hcoord (c j : ℕ) (hj : j ≠ c) : φ c (e j) = 0 := by
    have hz := lpCellProjection_eq_zero_of_supported (hA c) (e j) (he j) (hdis hj)
    have h := hφ c (e j)
    rw [hz, norm_zero] at h
    exact norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
  have hfix (c : ℕ) (x : LebesgueLp ℂ p) : φ c (P x) = φ c x := by
    cases hc : coord c
    · rw [hgap c hc]
      simp
    · have hs := (hseries x).mapL (φ c)
      have hm (j : ℕ) : φ c (φ j x • e j) = if j = c then φ c x else 0 := by
        rw [map_smul, smul_eq_mul]
        by_cases hj : j = c
        · subst j
          simp [hφe c, hc]
        · simp [hj, hcoord c j hj]
      have hs' : HasSum (fun j => if j = c then φ c x else 0) (φ c (P x)) := by
        simpa only [hm] using hs
      exact HasSum.unique hs' (hasSum_ite_eq c (φ c x))
  refine ⟨P, ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by simpa using hPnorm x),
    hseries, hfix, fun x => ?_⟩
  have hx : HasSum (fun c => φ c x • e c) (P (P x)) := by
    simpa only [hfix] using hseries (P x)
  exact hx.unique (hseries x)

/-- A local lower coefficient estimate survives any injective interleaving of the
local systems. Rows in distinct cells are disjoint, while each row keeps its own
local lower estimate. -/
theorem root_coeff_rpow_le (hp0 : p ≠ 0) (hpf : p ≠ ∞)
    (A : ℕ → Set ℝ) (hdis : Pairwise fun i j => Disjoint (A i) (A j))
    (v : ℕ → ℕ → LebesgueLp ℂ p) (hv : ∀ c k, SupportedOn (v c k) (A c))
    (hlower : ∀ (c : ℕ) (s : Finset ℕ) (a : ℕ → ℂ),
      ∑ i ∈ s, ‖a i‖ ^ p.toReal ≤ ‖∑ i ∈ s, a i • v c i‖ ^ p.toReal)
    (pos : ℕ → ℕ × ℕ) (hpos : Function.Injective pos) (s : Finset ℕ) (a : ℕ → ℂ) :
    ∑ j ∈ s, ‖a j‖ ^ p.toReal ≤
      ‖∑ j ∈ s, a j • v (pos j).1 (pos j).2‖ ^ p.toReal := by
  classical
  let cell (j : ℕ) := (pos j).1
  let localIndex (j : ℕ) := (pos j).2
  let C := s.image cell
  let U (c : ℕ) := s.filter (fun j => cell j = c)
  let V (c : ℕ) := ∑ j ∈ U c, a j • v (pos j).1 (pos j).2
  have hV (c : ℕ) : SupportedOn (V c) (A c) := by
    apply SupportedOn.finset_sum
    intro j hj
    have heq := (mem_filter.mp hj).2
    have h := hv (pos j).1 (pos j).2
    have hs := Lp.coeFn_smul (a j) (v (pos j).1 (pos j).2)
    filter_upwards [h, hs] with x hx hs hxc
    have hnot : x ∉ A (pos j).1 := by simpa only [← heq] using hxc
    simp [hs, hx hnot]
  have hcell (c : ℕ) : ∑ j ∈ U c, ‖a j‖ ^ p.toReal ≤ ‖V c‖ ^ p.toReal := by
    have hi : Set.InjOn localIndex (↑(U c) : Set ℕ) := by
      intro i hi j hj hij
      apply hpos
      exact Prod.ext ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) hij
    let s' := (U c).image localIndex
    let z (k : ℕ) := if he : ∃ j : ℕ, j ∈ U c ∧ localIndex j = k then a (Classical.choose he) else 0
    have hz (j : ℕ) (hj : j ∈ U c) : z (localIndex j) = a j := by
      have he : ∃ i : ℕ, i ∈ U c ∧ localIndex i = localIndex j := ⟨j, hj, rfl⟩
      have hj' := Classical.choose_spec he
      simp only [z, dite_eq_left he]
      exact congrArg a (hi hj'.1 hj hj'.2)
    have hsuma : ∑ k ∈ s', ‖z k‖ ^ p.toReal = ∑ j ∈ U c, ‖a j‖ ^ p.toReal := by
      rw [sum_image hi]
      exact sum_congr rfl (fun j hj => by rw [hz j hj])
    have hsumv : ∑ k ∈ s', z k • v c k = V c := by
      rw [sum_image hi]
      exact sum_congr rfl (fun j hj => by rw [hz j hj, ← (mem_filter.mp hj).2])
    have h := hlower c s' z
    rwa [hsuma, hsumv] at h
  have hVsum : ∑ c ∈ C, V c = ∑ j ∈ s, a j • v (pos j).1 (pos j).2 :=
    sum_fiberwise_of_maps_to (fun j hj => mem_image_of_mem cell hj) _
  rw [← hVsum, norm_finset_sum_rpow C V hp0 hpf
    (fun i _ j _ hij => (hV i).ae_disjoint (hV j) (hdis hij))]
  rw [← sum_fiberwise_of_maps_to (fun j hj => mem_image_of_mem cell hj)]
  exact sum_le_sum (fun c _ => hcell c)


/-- One complete partition, with a local Haar basis on each cell and a chronological
root enumeration preserving every local order. -/
structure RootCellSystem (p : ℝ≥0∞) [Fact (1 ≤ p)] where
  region : ℕ → Set ℝ
  measurable : ∀ c, MeasurableSet (region c)
  disjoint : Pairwise fun c d => Disjoint (region c) (region d)
  cover : (⋃ c, region c) = Set.univ
  haar : ∀ c, CellHaarData p (region c)
  marked : ℕ → Bool
  pick : ℕ ≃ ℕ × ℕ
  pick_order : ∀ c, StrictMono (fun k => pick.symm (c, k))

namespace RootCellSystem

variable (F : RootCellSystem p)

def offset (c : ℕ) : ℕ := if F.marked c then 1 else 0

def cellPart (c : ℕ) : LebesgueLp ℂ p →L[ℂ] supportedLpSubmodule p volume (F.region c) :=
  (lpCellProjection p volume (F.region c) (F.measurable c)).codRestrict _
    (lpCellProjection_supported p volume (F.region c) (F.measurable c))

def cellVec (c k : ℕ) : LebesgueLp ℂ p := ((F.haar c).basis k).val

def localCoord (c k : ℕ) : LebesgueLp ℂ p →L[ℂ] ℂ :=
  ((F.haar c).basis.coord k).comp (F.cellPart c)

theorem localCoord_cellVec_same (c k l : ℕ) :
    F.localCoord c k (F.cellVec c l) = if k = l then 1 else 0 := by
  change (F.haar c).basis.coord k (F.cellPart c (F.cellVec c l)) = _
  have hx : F.cellPart c (F.cellVec c l) = (F.haar c).basis l :=
    Subtype.ext (lpCellProjection_eq_of_supported p volume (F.region c) (F.measurable c)
      _ ((F.haar c).basis l).property)
  rw [hx, StructuredBases.coord_apply_basis]

theorem localCoord_cellVec_other {c d : ℕ} (h : d ≠ c) (k l : ℕ) :
    F.localCoord c k (F.cellVec d l) = 0 := by
  change (F.haar c).basis.coord k (F.cellPart c (F.cellVec d l)) = 0
  have hz : F.cellPart c (F.cellVec d l) = 0 := by
    apply Subtype.ext
    exact lpCellProjection_eq_zero_of_supported (F.measurable c) _
      ((F.haar d).basis l).property (F.disjoint h)
  rw [hz, map_zero]

def rootVec (j : ℕ) : LebesgueLp ℂ p :=
  F.cellVec (F.pick j).1 ((F.pick j).2 + F.offset (F.pick j).1)

def rootCoord (j : ℕ) : LebesgueLp ℂ p →L[ℂ] ℂ :=
  F.localCoord (F.pick j).1 ((F.pick j).2 + F.offset (F.pick j).1)

def markedCoord (c : ℕ) : LebesgueLp ℂ p →L[ℂ] ℂ :=
  if F.marked c then F.localCoord c 0 else 0

theorem norm_markedCoord_le (c : ℕ) (x : LebesgueLp ℂ p) :
    ‖F.markedCoord c x‖ ≤ ‖F.cellPart c x‖ := by
  classical
  by_cases hc : F.marked c = true
  · rw [markedCoord, ite_eq_left hc]
    change ‖(F.haar c).basis.coord 0 (F.cellPart c x)‖ ≤ _
    have h := ((F.haar c).basis.proj 1).le_opNorm (F.cellPart c x)
    rw [SchauderBasis.proj_apply, sum_range_one, norm_smul, (F.haar c).norm 0, mul_one] at h
    exact h.trans (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right ((F.haar c).prefix_le 1) (norm_nonneg (F.cellPart c x)))
  · rw [markedCoord, ite_eq_right hc, zero_apply, norm_zero]
    exact norm_nonneg _

theorem exists_projection (hpf : p ≠ ∞) :
    ∃ P : LebesgueLp ℂ p →L[ℂ] LebesgueLp ℂ p, ‖P‖ ≤ 1 ∧
      (∀ x, HasSum (fun c => F.markedCoord c x • F.cellVec c 0) (P x)) ∧
      (∀ c x, F.markedCoord c (P x) = F.markedCoord c x) ∧ ∀ x, P (P x) = P x := by
  exact exists_signedCoordinateProjection hpf F.region F.measurable F.disjoint
    (fun c => F.cellVec c 0) (fun c => ((F.haar c).basis 0).property)
    (fun c => (F.haar c).norm 0) F.markedCoord F.marked F.norm_markedCoord_le
    (fun c => by cases h : F.marked c <;> simp [markedCoord, h, F.localCoord_cellVec_same])
    (fun c hc => by simp [markedCoord, hc])

def projection (hpf : p ≠ ∞) : LebesgueLp ℂ p →L[ℂ] LebesgueLp ℂ p :=
  Classical.choose (F.exists_projection hpf)

theorem projection_spec (hpf : p ≠ ∞) :
    ‖F.projection hpf‖ ≤ 1 ∧
      (∀ x, HasSum (fun c => F.markedCoord c x • F.cellVec c 0) (F.projection hpf x)) ∧
      (∀ c x, F.markedCoord c (F.projection hpf x) = F.markedCoord c x) ∧
      ∀ x, F.projection hpf (F.projection hpf x) = F.projection hpf x :=
  Classical.choose_spec (F.exists_projection hpf)

theorem projection_rootVec (hpf : p ≠ ∞) (j : ℕ) : F.projection hpf (F.rootVec j) = 0 := by
  have hz (c : ℕ) : F.markedCoord c (F.rootVec j) = 0 := by
    by_cases hc : F.marked c = true
    · rw [markedCoord, ite_eq_left hc, rootVec]
      by_cases he : (F.pick j).1 = c
      · rw [he, F.localCoord_cellVec_same, offset, ite_eq_left hc]
        simp
      · exact F.localCoord_cellVec_other he _ _
    · rw [markedCoord, ite_eq_right hc, zero_apply]
  have h := (F.projection_spec hpf).2.1 (F.rootVec j)
  simp only [hz, zero_smul] at h
  exact h.unique hasSum_zero

theorem rootCoord_rootVec (i j : ℕ) :
    F.rootCoord i (F.rootVec j) = if i = j then 1 else 0 := by
  classical
  by_cases he : (F.pick j).1 = (F.pick i).1
  · rw [rootCoord, rootVec, he, F.localCoord_cellVec_same]
    simp only [Nat.add_right_cancel_iff]
    have h : (F.pick i).2 = (F.pick j).2 ↔ i = j := by
      refine ⟨fun h => F.pick.injective (Prod.ext he.symm h), ?_⟩
      rintro rfl
      rfl
    simp only [h]
  · rw [rootCoord, rootVec, F.localCoord_cellVec_other he]
    have hij : i ≠ j := fun h => he (by rw [h])
    simp [hij]

theorem rootVec_lower (hp0 : p ≠ 0) (hpf : p ≠ ∞) (s : Finset ℕ) (a : ℕ → ℂ) :
    ∑ j ∈ s, ‖a j‖ ^ p.toReal ≤ ‖∑ j ∈ s, a j • F.rootVec j‖ ^ p.toReal := by
  let pos (j : ℕ) : ℕ × ℕ := ((F.pick j).1, (F.pick j).2 + F.offset (F.pick j).1)
  have hinj : Function.Injective pos := by
    intro j k h
    have h₁ : (F.pick j).1 = (F.pick k).1 := by
      have h' := congrArg Prod.fst h
      exact h'
    have h₂ : (F.pick j).2 + F.offset (F.pick j).1 = (F.pick k).2 + F.offset (F.pick k).1 :=
      by
        have h' := congrArg Prod.snd h
        exact h'
    rw [h₁] at h₂
    exact F.pick.injective (Prod.ext h₁ (Nat.add_right_cancel h₂))
  exact root_coeff_rpow_le hp0 hpf F.region F.disjoint F.cellVec
    (fun c k => ((F.haar c).basis k).property) (fun c s a => by
      have h := (F.haar c).coeff_lower s a
      change ∑ j ∈ s, ‖a j‖ ^ p.toReal ≤
        ‖(↑(∑ j ∈ s, a j • (F.haar c).basis j) : LebesgueLp ℂ p)‖ ^ p.toReal at h
      rw [Submodule.coe_sum] at h
      exact h) pos hinj s a



theorem localCount_exists (c N : ℕ) : ∃ k, N ≤ F.pick.symm (c, k) :=
  ⟨N, (F.pick_order c).id_le N⟩

def localCount (c N : ℕ) : ℕ := Nat.find (F.localCount_exists c N)

theorem lt_localCount_iff (c N k : ℕ) :
    k < F.localCount c N ↔ F.pick.symm (c, k) < N := by
  constructor
  · intro hk
    exact lt_of_not_ge (Nat.find_min (F.localCount_exists c N) hk)
  · intro hk
    by_contra! h
    have hN := Nat.find_spec (F.localCount_exists c N)
    have hmono := (F.pick_order c).monotone h
    exact (not_lt_of_ge (hN.trans hmono)) hk

theorem marked_zero_of_projection_zero (hpf : p ≠ ∞) {x : LebesgueLp ℂ p}
    (hx : F.projection hpf x = 0) {c : ℕ} (hc : F.marked c = true) :
    F.localCoord c 0 x = 0 := by
  have h := (F.projection_spec hpf).2.2.1 c x
  rw [hx, map_zero, markedCoord, ite_eq_left hc] at h
  exact h.symm

/-- The root prefix acts on each cell by a local prefix, omitting the zero first
coordinate on the marked cells. -/
theorem norm_rootPrefix_le (hp0 : p ≠ 0) (hpf : p ≠ ∞) (N : ℕ) (x : LebesgueLp ℂ p)
    (hx : F.projection hpf x = 0) : ‖∑ j ∈ range N, F.rootCoord j x • F.rootVec j‖ ≤ ‖x‖ := by
  classical
  let cell (j : ℕ) := (F.pick j).1
  let C := (range N).image cell
  let W (c : ℕ) : LebesgueLp ℂ p :=
    ((F.haar c).basis.proj (F.localCount c N + F.offset c) (F.cellPart c x)).val
  have hlocal (c : ℕ) :
      (∑ j ∈ (range N).filter (fun j => cell j = c), F.rootCoord j x • F.rootVec j) = W c := by
    let ix (k : ℕ) := F.pick.symm (c, k)
    have hset : (range N).filter (fun j => cell j = c) =
        (range (F.localCount c N)).image ix := by
      ext j
      constructor
      · intro hj
        have h := mem_filter.mp hj
        have he : ix (F.pick j).2 = j := by
          have hc : (F.pick j).1 = c := h.2
          dsimp [ix]
          rw [← hc, Prod.eta, Equiv.symm_apply_apply]
        have hjN : F.pick.symm (c, (F.pick j).2) < N := by
          change ix (F.pick j).2 < N
          rw [he]
          exact Finset.mem_range.mp h.1
        exact mem_image.mpr ⟨(F.pick j).2,
          Finset.mem_range.mpr ((F.lt_localCount_iff c N _).mpr hjN), he⟩
      · rintro hj
        obtain ⟨k, hk, rfl⟩ := mem_image.mp hj
        exact mem_filter.mpr ⟨mem_range.mpr ((F.lt_localCount_iff c N _).mp (mem_range.mp hk)),
          by simp [cell, ix]⟩
    rw [hset, sum_image (F.pick_order c).injective.injOn]
    have heq : (∑ k ∈ range (F.localCount c N), F.rootCoord (ix k) x • F.rootVec (ix k)) =
        ∑ k ∈ range (F.localCount c N), F.localCoord c (k + F.offset c) x • F.cellVec c (k + F.offset c) := by
      exact sum_congr rfl (fun k _ => by simp [rootCoord, rootVec, ix])
    rw [heq]
    unfold W
    rw [SchauderBasis.proj_apply, Submodule.coe_sum]
    change (∑ k ∈ range (F.localCount c N), F.localCoord c (k + F.offset c) x • F.cellVec c (k + F.offset c)) =
      ∑ k ∈ range (F.localCount c N + F.offset c), F.localCoord c k x • F.cellVec c k
    by_cases hc : F.marked c = true
    · rw [offset, ite_eq_left hc, sum_range_succ', F.marked_zero_of_projection_zero hpf hx hc,
        zero_smul, add_zero]
    · simp [offset, hc]
  have hgroups : (∑ j ∈ range N, F.rootCoord j x • F.rootVec j) = ∑ c ∈ C, W c := by
    rw [← sum_fiberwise_of_maps_to (g := cell) (fun j hj => mem_image_of_mem cell hj)]
    exact sum_congr rfl (fun c _ => hlocal c)
  have hWsup (c : ℕ) : SupportedOn (W c) (F.region c) :=
    ((F.haar c).basis.proj (F.localCount c N + F.offset c) (F.cellPart c x)).property
  have hW (c : ℕ) : ‖W c‖ ≤ ‖F.cellPart c x‖ := by
    change ‖(F.haar c).basis.proj _ (F.cellPart c x)‖ ≤ _
    have h := mul_le_mul_of_nonneg_right ((F.haar c).prefix_le (F.localCount c N + F.offset c))
      (norm_nonneg (F.cellPart c x))
    exact (((F.haar c).basis.proj _).le_opNorm _).trans (by simpa only [one_mul] using h)
  rw [hgroups]
  have hr := ENNReal.toReal_pos hp0 hpf
  apply (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hr).mp
  rw [norm_finset_sum_rpow C W hp0 hpf (fun i _ j _ hij => (hWsup i).ae_disjoint (hWsup j) (F.disjoint hij))]
  exact (sum_le_sum (fun c _ => Real.rpow_le_rpow (norm_nonneg _) (hW c) hr.le)).trans
    (StructuredBases.PositiveTranslates.sum_norm_lpCellProjection_rpow_le
      F.measurable F.disjoint hpf C x)



/-- The local expansions, followed by restriction to finitely many cells, give density of
the roots in the kernel of the coordinate projection. -/
theorem mem_rootSpan_of_projection_zero (hpf : p ≠ ∞) (x : LebesgueLp ℂ p)
    (hx : F.projection hpf x = 0) :
    x ∈ (Submodule.span ℂ (Set.range F.rootVec)).topologicalClosure := by
  let S := Submodule.span ℂ (Set.range F.rootVec)
  have hcell (c : ℕ) : (F.cellPart c x).val ∈ S.topologicalClosure := by
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
    have hlim : Tendsto (fun N => ∑ k ∈ range N, F.localCoord c k x • F.cellVec c k) atTop
        (𝓝 (F.cellPart c x).val) := by
      have ht := (continuous_subtype_val.tendsto (F.cellPart c x)).comp
        (StructuredBases.tendsto_expansion (F.haar c).basis (F.cellPart c x))
      simpa only [Function.comp_def, Submodule.coe_sum, localCoord, cellVec,
        ContinuousLinearMap.comp_apply, Submodule.coe_smul] using ht
    refine mem_closure_of_tendsto hlim (Eventually.of_forall (fun N => ?_))
    apply S.sum_mem
    intro k hk
    by_cases hko : F.offset c ≤ k
    · have he : F.cellVec c k = F.rootVec (F.pick.symm (c, k - F.offset c)) := by
        simp [rootVec, Nat.sub_add_cancel hko]
      rw [he]
      exact S.smul_mem _ (Submodule.subset_span ⟨_, rfl⟩)
    · have hc : F.marked c = true := by
        by_contra he
        simp [offset, he] at hko
      have hk0 : k = 0 := by
        have ho : F.offset c = 1 := ite_eq_left hc
        omega
      rw [hk0, F.marked_zero_of_projection_zero hpf hx hc, zero_smul]
      exact S.zero_mem
  have ht := StructuredBases.PositiveTranslates.lpCellProjection_tendsto
    F.measurable F.disjoint hpf (by rw [F.cover, Set.compl_univ, measure_empty]) x
  exact S.isClosed_topologicalClosure.mem_of_tendsto ht
    (Eventually.of_forall fun n => S.topologicalClosure.sum_mem (fun c _ => hcell c))

/-- The chronological roots constitute a normalized Schauder basis of the kernel
with contractive prefixes. -/
theorem exists_rootBasis (hp0 : p ≠ 0) (hpf : p ≠ ∞) :
    ∃ b : SchauderBasis ℂ (F.projection hpf).ker,
      (∀ j, (b j).val = F.rootVec j) ∧ (∀ n, ‖b.proj n‖ ≤ 1) ∧
      ∀ j x, b.coord j x = F.rootCoord j x.val := by
  let X := (F.projection hpf).ker
  let e (j : ℕ) : X := ⟨F.rootVec j, F.projection_rootVec hpf j⟩
  have hdense : Dense (Submodule.span ℂ (Set.range e) : Set X) := by
    intro x
    apply closure_subtype.mpr
    have heq : Subtype.val '' (Submodule.span ℂ (Set.range e) : Set X) =
        (Submodule.span ℂ (Set.range F.rootVec) : Set (LebesgueLp ℂ p)) := by
      change (↑((Submodule.span ℂ (Set.range e)).map X.subtype) : Set (LebesgueLp ℂ p)) = _
      rw [Submodule.map_span, ← Set.range_comp]
      rfl
    rw [heq]
    exact F.mem_rootSpan_of_projection_zero hpf x.val x.property
  have hne (j : ℕ) : e j ≠ 0 := by
    have hnorm : ‖e j‖ = 1 := (F.haar _).norm _
    intro h
    simp [h] at hnorm
  have hcoord (M : ℕ) (a : ℕ → ℂ) (j : ℕ) :
      F.rootCoord j (∑ i ∈ range M, a i • F.rootVec i) = if j < M then a j else 0 := by
    simp only [map_sum, map_smul, F.rootCoord_rootVec, smul_eq_mul]
    by_cases hj : j < M
    · rw [ite_eq_left hj, sum_eq_single_of_mem j (Finset.mem_range.mpr hj)]
      · simp
      · intro i _ hi
        simp [hi.symm]
    · rw [ite_eq_right hj]
      apply sum_eq_zero
      intro i hi
      have hji : j ≠ i := fun h => hj (h ▸ Finset.mem_range.mp hi)
      simp [hji]
  obtain ⟨b, hb, hbpre⟩ := StructuredBases.exists_schauderBasis_of_prefix_bound'
    e hne hdense (C := 1) (fun N M a hNM => by
      rw [one_mul]
      change ‖(↑(∑ j ∈ range N, a j • e j) : LebesgueLp ℂ p)‖ ≤
        ‖(↑(∑ j ∈ range M, a j • e j) : LebesgueLp ℂ p)‖
      rw [Submodule.coe_sum, Submodule.coe_sum]
      change ‖∑ j ∈ range N, a j • F.rootVec j‖ ≤ ‖∑ j ∈ range M, a j • F.rootVec j‖
      let y := ∑ j ∈ range M, a j • F.rootVec j
      have hy : F.projection hpf y = 0 := by simp [y, F.projection_rootVec]
      have hb := F.norm_rootPrefix_le hp0 hpf N y hy
      convert hb using 2
      exact sum_congr rfl (fun j hj => by
        have hlt := (Finset.mem_range.mp hj).trans_le hNM
        rw [hcoord, ite_eq_left hlt]))
  refine ⟨b, fun j => congrArg Subtype.val (congrFun hb j), hbpre, fun j x => ?_⟩
  have hecoord : (b.coord j) = (F.rootCoord j).comp X.subtypeL := by
    have hd : Dense (Submodule.span ℂ (Set.range (⇑b)) : Set X) := by
      rw [hb]
      exact hdense
    refine ContinuousLinearMap.ext_on (s := Set.range (⇑b)) hd ?_
    rintro _ ⟨i, rfl⟩
    rw [StructuredBases.coord_apply_basis]
    change _ = F.rootCoord j (b i).val
    rw [show (b i).val = F.rootVec i from congrArg Subtype.val (congrFun hb i),
      F.rootCoord_rootVec]
  exact congrFun (congrArg DFunLike.coe hecoord) x

end RootCellSystem

end ShowcaseProofs
