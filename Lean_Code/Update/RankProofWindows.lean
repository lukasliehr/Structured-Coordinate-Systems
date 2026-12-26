module

public import Lean_Code.Update.RankProofUniform

@[expose] public section

/-! Uniform windows and disjointness of the retained vectors. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace SCSUpdate.RankProof
variable {𝕜 : Type} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
variable {b : B 𝕜 p} {a : ℕ → ℝ} {g : L 𝕜 p} {d : ℝ}

theorem Spacing.pack (hsep : Spacing a d) (hd : 0 < d) (R : ℝ) :
    (∃ M, ∀ (c : ℝ) (s : Finset ℕ), (∀ j ∈ s, |a j - c| ≤ R) → s.card ≤ M) ∧
    ∀ᶠ i in atTop, R < |a i| := by
  classical
  obtain ⟨T, -, hT, hs⟩ := (isCompact_Icc (a := -R) (b := R)).finite_cover_balls (half_pos hd)
  have he (x : ℝ) : ∃ t, |x| ≤ R → t ∈ T ∧ dist x t < d/2 := by
    by_cases h : |x| ≤ R
    · obtain ⟨t, ht⟩ := mem_iUnion.mp (hs (abs_le.mp h))
      obtain ⟨h1,h2⟩ := mem_iUnion.mp ht
      exact ⟨t, fun _ => ⟨h1,h2⟩⟩
    · exact ⟨0,fun h' => (h h').elim⟩
  choose f hf using he
  have hh (c : ℝ) {i j : ℕ} (hi : |a i-c| ≤ R) (hj : |a j-c| ≤ R)
      (heq : f (a i-c) = f (a j-c)) : i = j := by
    by_contra hn
    have hu := (hf _ hi).2
    rw [heq] at hu
    have hv := (hf _ hj).2
    have hl := dist_triangle_right (a i-c) (a j-c) (f (a j-c))
    rw [Real.dist_eq (a i-c) (a j-c), sub_sub_sub_cancel_right] at hl
    linarith [hsep i j hn]
  constructor
  · refine ⟨hT.toFinset.card, ?_⟩
    intro c s h
    exact Finset.card_le_card_of_injOn (fun i => f (a i-c))
      (fun i hi => hT.mem_toFinset.mpr (hf _ (h i hi)).1)
      (fun i hi j hj heq => hh c (h i hi) (h j hj) heq)
  · have hs' : {i | |a i| ≤ R}.Finite := by
      apply Set.Finite.of_injOn (f := fun i => f (a i)) _ _ hT
      · intro i hi
        exact (hf _ hi).1
      · intro i hi j hj heq
        exact hh 0 (by simpa using hi) (by simpa using hj) (by simpa using heq)
    obtain ⟨K, hK⟩ := hs'.bddAbove
    filter_upwards [eventually_gt_atTop K] with i hi
    exact lt_of_not_ge fun h => hi.not_ge (hK h)

def neighbors (a : ℕ → ℝ) (R : ℝ) (L N i : ℕ) :=
  (Finset.Ico L N).filter fun j => j ≠ i ∧ |a j-a i| ≤ R

theorem mem_neighbors {R : ℝ} {L N i j : ℕ} :
    j ∈ neighbors a R L N i ↔ L ≤ j ∧ j < N ∧ j ≠ i ∧ |a j-a i| ≤ R := by
  simp only [neighbors,Finset.mem_filter,Finset.mem_Ico,and_assoc]

def test (b : B 𝕜 p) (a : ℕ → ℝ) (R δ : ℝ) (L N i : ℕ) :=
  localPiece b δ i ((neighbors a R L N i).orderEmbOfFin rfl)

theorem test_le (R δ : ℝ) (L N i : ℕ) :
    ∀ᵐ t : ℝ, ‖test b a R δ L N i t‖ ≤ ‖b i t‖ := piece_le _ _

theorem test_gt {R δ : ℝ} (hδ : 0 < δ) {L N i j : ℕ} (h : j ∈ neighbors a R L N i) :
    ∀ᵐ t : ℝ, test b a R δ L N i t ≠ 0 → weight δ i j * ‖b j t‖ < ‖b i t‖ := by
  let s := neighbors a R L N i
  have hh : j ∈ Set.range (s.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact h
  obtain ⟨k, rfl⟩ := hh
  let f := s.orderEmbOfFin rfl
  have hc : 0 < weight δ i (f k) := by unfold weight; split <;> positivity
  filter_upwards [piece_gt (b i) (fun l => weight δ i (f l) • b (f l)) k,
    Lp.coeFn_smul (weight δ i (f k)) (b (f k))] with t ht he hx
  have hl := ht hx
  rwa [he, Pi.smul_apply, norm_smul_of_nonneg hc.le] at hl

theorem test_apart {R δ : ℝ} (hδ : 0 < δ) {L N i j : ℕ}
    (hi : L ≤ i) (hj : j < N) (hij : i < j) (h : |a i-a j| ≤ R) :
    Apart (test b a R δ L N i) (test b a R δ L N j) := by
  have h1 : j ∈ neighbors a R L N i := mem_neighbors.mpr
    ⟨hi.trans hij.le,hj,hij.ne',by rwa [abs_sub_comm]⟩
  have h2 : i ∈ neighbors a R L N j := mem_neighbors.mpr
    ⟨hi,hij.trans hj,hij.ne,h⟩
  filter_upwards [test_gt (b := b) hδ h1, test_gt (b := b) hδ h2] with t ht hu
  by_contra! hne
  have ha := ht hne.1
  have hb := hu hne.2
  rw [weight, ite_eq_left hij, inv_mul_lt_iff₀ hδ] at ha
  rw [weight, ite_eq_right hij.not_gt] at hb
  exact ha.not_ge hb.le


theorem measurable_box (R t : ℝ) : MeasurableSet {x : ℝ | |x-t| ≤ R} :=
  measurableSet_le (measurable_id.sub_const t).abs measurable_const

def boxed (b : B 𝕜 p) (a : ℕ → ℝ) (R δ : ℝ) (L N i : ℕ) :=
  chop (measurable_box R (a i)) (test b a (2*R) δ L N i)

theorem boxed_support (R δ : ℝ) (L N i : ℕ) :
    ∀ᵐ t : ℝ, boxed b a R δ L N i t ≠ 0 → |t-a i| ≤ R := by
  filter_upwards [chop_ae (measurable_box R (a i)) (test b a (2*R) δ L N i)] with t ht hn
  by_contra hm
  exact hn (ht.trans (Set.indicator_of_notMem (show t ∉ {s : ℝ | |s-a i| ≤ R} from hm) _))

theorem boxed_apart {R δ : ℝ} (hδ : 0 < δ) {L N i j : ℕ}
    (hi : L ≤ i) (hj : j < N) (hij : i < j) :
    Apart (boxed b a R δ L N i) (boxed b a R δ L N j) := by
  by_cases hh : |a i-a j| ≤ 2*R
  · filter_upwards [test_apart (b := b) hδ hi hj hij hh,
      chop_ae (measurable_box R (a i)) (test b a (2*R) δ L N i),
      chop_ae (measurable_box R (a j)) (test b a (2*R) δ L N j)] with t ht hi' hj'
    unfold boxed
    rcases ht with h | h
    · exact Or.inl (hi'.trans (Set.indicator_apply_eq_zero.mpr (fun _ => h)))
    · exact Or.inr (hj'.trans (Set.indicator_apply_eq_zero.mpr (fun _ => h)))
  · filter_upwards [boxed_support (a := a) (b := b) R δ L N i,
      boxed_support (a := a) (b := b) R δ L N j] with t ht hu
    by_contra! hne
    have hl := abs_sub_le (a i) t (a j)
    rw [abs_sub_comm (a i) t] at hl
    linarith [ht hne.1, hu hne.2]

theorem Orbit.boxed_cost (O : Orbit b a g) (R δ : ℝ) (L N i : ℕ) :
    ‖boxed b a R δ L N i - test b a (2*R) δ L N i‖ ≤
      ‖chop (s := {t : ℝ | R < |t|}) (measurableSet_lt measurable_const measurable_id.abs) g‖ := by
  have hm : MeasurableSet {t : ℝ | R < |t|} := measurableSet_lt measurable_const measurable_id.abs
  let x := test b a (2*R) δ L N i
  let v := boxed b a R δ L N i
  rw [← shift_norm (a i) (chop hm g)]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [chop_ae (measurable_box R (a i)) x, Lp.coeFn_sub v x,
    ShowcaseProofs.translate_ae_congr (a i) _ (chop_ae hm g),
    shift_ae (a i) g, test_le (a := a) (b := b) (2*R) δ L N i] with t hv he hh hg ht
  change v t = _ at hv
  change ‖(v-x) t‖ ≤ _
  rw [he, Pi.sub_apply, hv, shift_apply, hh]
  rcases le_or_gt |t-a i| R with h | h
  · rw [indicator_of_mem (show t ∈ {s : ℝ | |s-a i| ≤ R} from h), sub_self, norm_zero]
    exact norm_nonneg _
  · rw [indicator_of_notMem (show t ∉ {s : ℝ | |s-a i| ≤ R} from h.not_ge),
      indicator_of_mem (show t-a i ∈ {s : ℝ | R < |s|} from h), zero_sub, norm_neg]
    rwa [O.col, hg] at ht

theorem near_unit {x y : L 𝕜 p} {N : ℕ} {r e ε : ℝ}
    (hb : ‖b.proj N‖ ≤ 2) (hr : 0 < r) (he : 0 < e)
    (he1 : ε ≤ r/4) (he2 : ε ≤ e*r/16)
    (hx : Accurate b r ε N x) (hy : ‖y-x‖ ≤ ε) :
    y ≠ 0 ∧ ‖b.proj N (‖y‖⁻¹ • y) - ‖y‖⁻¹ • y‖ ≤ e := by
  have hl : r/4 ≤ ‖y‖ := by
    have hh := norm_sub_norm_le x y
    rw [norm_sub_rev] at hh
    linarith [hx.1]
  have hpos : 0 < ‖y‖ := (by positivity : 0 < r/4).trans_le hl
  have ha := ((b.proj N).le_opNorm (y-x)).trans
    (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  have hd : ‖b.proj N y-y‖ ≤ 4*ε := by
    have hh := norm_add₃_le (a := b.proj N (y-x)) (b := b.proj N x-x) (c := x-y)
    have h : b.proj N (y-x) + (b.proj N x-x) + (x-y) = b.proj N y-y := by rw [map_sub]; abel
    rw [h, norm_sub_rev x y] at hh
    linarith [hx.2]
  refine ⟨norm_pos_iff.mp hpos, ?_⟩
  rw [ContinuousLinearMap.map_smul_of_tower, ← smul_sub,
    norm_smul_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_le_iff₀ hpos]
  nlinarith


abbrev normalize (x : L 𝕜 p) := ‖x‖⁻¹ • x

theorem normalize_norm {x : L 𝕜 p} (h : x ≠ 0) : ‖normalize x‖ = 1 := by
  rw [normalize,norm_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

omit [Fact (1 ≤ p)] in
theorem normalize_ae (x : L 𝕜 p) : ∀ᵐ t : ℝ, x t = 0 → normalize x t = 0 := by
  filter_upwards [Lp.coeFn_smul ‖x‖⁻¹ x] with t ht h0
  rw [normalize,ht,Pi.smul_apply,h0,smul_zero]

omit [Fact (1 ≤ p)] in
theorem Apart.normalize {x y : L 𝕜 p} (h : Apart x y) :
    Apart (normalize x) (normalize y) := by
  filter_upwards [h, normalize_ae x, normalize_ae y] with t ht hx hy
  exact ht.imp hx hy

/-- A family with a common spatial support and prescribed integer indices. -/
structure Pieces (b : B 𝕜 p) (e : ℝ) (N : ℕ) (I : Set ℕ) (s : Set ℝ)
    (x : ℕ → L 𝕜 p) : Prop where
  unit : ∀ i ∈ I, ‖x i‖ = 1
  support : ∀ i ∈ I, ∀ᵐ t, x i t ≠ 0 → t ∈ s
  apart : ∀ i ∈ I, ∀ j ∈ I, i < j → Apart (x i) (x j)
  defect : ∀ i ∈ I, ‖b.proj N (x i) - x i‖ ≤ e

/-- Use a fixed reserve interval. Uniform separation puts all sufficiently
late windows outside it, once the radius has been chosen. -/
theorem Orbit.reserve (O : Orbit b a g) (hs : Separated a) {e : ℝ} (he : 0 < e) :
    ∃ B₀ : ℕ, ∀ N ≥ B₀, ∃ x : ℕ → L 𝕜 p, Pieces b e N (Ico B₀ N) (Icc 0 1)ᶜ x := by
  obtain ⟨d,hd,hsep⟩ := hs
  obtain ⟨r, hr, hcluster⟩ := O.cluster_bound hd hsep
  let ε := min (r/4) (e*r/16)
  have he' : 0 < ε := by unfold ε; positivity
  obtain ⟨R, hR, htail⟩ := tail O.hp.hf.ne g he'
  obtain ⟨M,hM⟩ := (Spacing.pack hsep hd (2*R)).1
  have hout := (Spacing.pack hsep hd (R+1)).2
  obtain ⟨δ,hδ,hgap⟩ := hcluster M
  have hwin := O.window_all hr he' M (2*R) δ hgap
  have hnorm := (tendsto_order.mp O.am).2 2 (by norm_num)
  obtain ⟨k, hk⟩ := eventually_atTop.1 (hout.and hnorm)
  obtain ⟨B₀, hraw, hB⟩ := (hwin.and (eventually_ge_atTop k)).exists
  have hbo (i : ℕ) (hi : B₀ ≤ i) := hk i (hB.trans hi)
  refine ⟨B₀, ?_⟩
  intro N hN
  let z := boxed b a R δ B₀ N
  have hz (i) (hi : i ∈ Ico B₀ N) :
      z i ≠ 0 ∧ ‖b.proj N (normalize (z i)) - normalize (z i)‖ ≤ e := by
    let s := neighbors a (2*R) B₀ N i
    have hc : s.card ≤ M := hM (a i) s (fun j hj => (mem_neighbors.mp hj).2.2.2)
    let j := s.orderEmbOfFin rfl
    have hw : Window a (2*R) B₀ N i j := ⟨hi.1,hi.2,
      fun k => mem_neighbors.mp (s.orderEmbOfFin_mem rfl k), j.strictMono⟩
    exact near_unit (hbo N hN).2.le hr he (min_le_left _ _) (min_le_right _ _)
      (hraw _ hc N i j hw) ((O.boxed_cost R δ B₀ N i).trans htail.le)
  refine ⟨fun i => normalize (z i), fun i hi => normalize_norm (hz i hi).1, ?_, ?_,
    fun i hi => (hz i hi).2⟩
  · intro i hi
    filter_upwards [boxed_support (a := a) (b := b) R δ B₀ N i,
      normalize_ae (z i)] with t ht ha hx
    have h := ht (fun h => hx (ha h))
    intro hm
    have hh := abs_le.mp h
    have h1 := (hbo i hi.1).1
    exact h1.not_ge (abs_le.mpr ⟨by linarith [hm.1,hh.2], by linarith [hm.2,hh.1]⟩)
  · intro i hi j hj hij
    exact (boxed_apart hδ hi.1 hj.2 hij).normalize

end SCSUpdate.RankProof
