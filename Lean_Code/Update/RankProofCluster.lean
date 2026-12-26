module

public import Lean_Code.Update.RankProofFamily

@[expose] public section

/-! Local configurations along a single ultrafilter. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
namespace SCSUpdate.RankProof
variable {𝕜 : Type} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
variable {b : B 𝕜 p} {a : ℕ → ℝ} {g : L 𝕜 p} {d : ℝ}

theorem shift_not_le (hf : p ≠ ∞) (hg : g ≠ 0) {s t : ℝ} (hst : s ≠ t) :
    ¬ (∀ᵐ x, ‖shift s g x‖ ≤ ‖shift t g x‖) := by
  intro h
  have hh := trim_gt.mp (trim_shift_ne hf hg (sub_ne_zero.mpr hst.symm))
  apply hh
  have he : ∀ᵐ x, ‖shift (-s) (shift s g) x‖ ≤ ‖shift (-s) (shift t g) x‖ := by
    filter_upwards [(measurePreserving_sub_right volume (-s)).quasiMeasurePreserving.ae h,
      shift_ae (-s) (shift s g), shift_ae (-s) (shift t g)] with x hx h1 h2
    rw [h1,h2]
    exact hx
  rwa [shift_trans, shift_trans, neg_add_cancel, shift_zero, ← sub_eq_neg_add] at he

theorem same_rev (hs : Same g) {s t : ℝ} (h : Inside (shift s g) (shift t g)) :
    Inside (shift t g) (shift s g) := by
  have hh := h.shifted (-t)
  rw [shift_trans, shift_trans, neg_add_cancel, shift_zero] at hh
  have h' := (hs _ hh).shifted t
  rwa [shift_trans, add_neg_cancel_left] at h'

theorem meet_of_inside (hg : g ≠ 0) {s t : ℝ} (hs : Inside (shift s g) g)
    (ht : Inside (shift t g) g) : ¬ Apart (shift s g) (shift t g) := by
  have hst := hs.shifted t
  have hts := ht.shifted s
  rw [shift_trans, add_comm] at hst
  rw [shift_trans] at hts
  exact hts.meet hst (shift_ne _ hg)

/-- One column, with a convergent displacement relative to the moving center. -/
structure Moving (F : Ultrafilter ℕ) (a c : ℕ → ℝ) where
  i : ℕ → ℕ
  t : ℝ
  hi : Tendsto i (F : Filter ℕ) atTop
  ht : Tendsto (fun m => a (i m) - c m) (F : Filter ℕ) (𝓝 t)

namespace Moving
variable {F : Ultrafilter ℕ} {c : ℕ → ℝ}
variable (u v w : Moving F a c)

def before := ∀ᶠ n in (F : Filter ℕ), u.i n < v.i n

theorem before_trans {u v w : Moving F a c} (h : u.before v) (k : v.before w) : u.before w :=
  (h.and k).mono fun _ hh => hh.1.trans hh.2

theorem sep (hd : ∀ i j, i ≠ j → d ≤ |a i - a j|) (h : u.before v) : d ≤ |u.t-v.t| := by
  apply ge_of_tendsto (u.ht.sub v.ht).abs
  filter_upwards [h] with n hn
  rw [sub_sub_sub_cancel_right]
  exact hd _ _ hn.ne

variable (O : Orbit b a g)
include O

theorem inside (h : u.before v) (ha : ¬ Apart (shift u.t g) (shift v.t g)) :
    Inside (shift v.t g) (shift u.t g) :=
  ((O.step v.hi v.ht).contains O.hp (O.earlier v.hi h u.ht)).resolve_right
    (fun h => ha (Apart.symm h))

theorem same (hs : Same g) (h : u.before v ∨ v.before u)
    (ha : ¬ Apart (shift u.t g) (shift v.t g)) :
    Inside (shift v.t g) (shift u.t g) ∧ Inside (shift u.t g) (shift v.t g) := by
  rcases h with h | h
  · have hh := u.inside v O h ha
    exact ⟨hh,same_rev hs hh⟩
  · have hh := v.inside u O h (fun hh => ha hh.symm)
    exact ⟨same_rev hs hh,hh⟩

theorem no_three (huv : u.before v) (hvw : v.before w)
    (hu : Inside (shift u.t g) (shift w.t g)) (hv : Inside (shift v.t g) (shift w.t g))
    (hne : u.t ≠ v.t) : False := by
  have ha := O.earlier w.hi (before_trans huv hvw) u.ht
  have hb := O.earlier w.hi hvw v.ht
  rcases (O.step w.hi w.ht).pattern O.hp ha hb with hm | hm
  · apply shift_not_le O.hp.hf.ne O.nonzero hne.symm
    filter_upwards [hv, hm] with x hx h
    by_cases hz : shift v.t g x = 0
    · simp [hz]
    exact (h (hx hz)).le
  · apply shift_not_le O.hp.hf.ne O.nonzero hne
    filter_upwards [hu, hm] with x hx h
    by_cases hz : shift u.t g x = 0
    · simp [hz]
    exact h (hx hz)

end Moving


def Spacing (a : ℕ → ℝ) (d : ℝ) := ∀ i j, i ≠ j → d ≤ |a i - a j|

structure Cluster (F : Ultrafilter ℕ) (a c : ℕ → ℝ) (n : ℕ) where
  center : Moving F a c
  near : Fin n → Moving F a c
  zero : center.t = 0
  side : ∀ k, center.before (near k) ∨ (near k).before center
  order : ∀ k j, k < j → (near k).before (near j)

namespace Cluster
variable {F : Ultrafilter ℕ} {c : ℕ → ℝ} {n : ℕ} (C : Cluster F a c n)

def hit (g : L 𝕜 p) (k : Fin n) := ¬ Apart g (shift (C.near k).t g)

def later (k : Fin n) := C.center.before (C.near k)

open Classical in
def weight (δ : ℝ) (k : Fin n) : ℝ := if C.later k then δ⁻¹ else δ

def rival (g : L 𝕜 p) (δ : ℝ) (k : Fin n) : L 𝕜 p :=
  C.weight δ k • shift (C.near k).t g

theorem apart_rival {z : L 𝕜 p} {k : Fin n} (δ : ℝ)
    (h : Apart z (shift (C.near k).t g)) : Apart z (C.rival g δ k) := by
  filter_upwards [h, Lp.coeFn_smul (C.weight δ k) (shift (C.near k).t g)] with t ht he
  rw [rival, he, Pi.smul_apply]
  exact ht.imp_right fun h => by rw [h,smul_zero]

theorem far (hd : Spacing a d) (k : Fin n) : d ≤ |(C.near k).t| := by
  rcases C.side k with h | h
  · simpa only [C.zero, zero_sub, abs_neg] using C.center.sep _ hd h
  · simpa only [C.zero, sub_zero] using (C.near k).sep _ hd h

variable (O : Orbit b a g)
include O

theorem later_inside {k : Fin n} (hl : C.later k) (hh : C.hit g k) :
    Inside (shift (C.near k).t g) g := by
  have ha : ¬ Apart (shift C.center.t g) (shift (C.near k).t g) := by
    rwa [C.zero, shift_zero]
  simpa only [C.zero, shift_zero] using C.center.inside _ O hl ha

theorem unique_hit (hs : Same g) (hd : 0 < d) (hsep : Spacing a d)
    {k j : Fin n} (h : k < j) (hk : C.hit g k) (hj : C.hit g j) : False := by
  have he (m) (hm : C.hit g m) :
      Inside (shift (C.near m).t g) (shift C.center.t g) ∧
        Inside (shift C.center.t g) (shift (C.near m).t g) :=
    C.center.same _ O hs (C.side m) (by rwa [C.zero, shift_zero])
  have hk' := he k hk
  have hj' := he j hj
  have hn {u v : Moving F a c} (h : u.before v) : u.t ≠ v.t :=
    sub_ne_zero.mp (abs_pos.mp (hd.trans_le (u.sep v hsep h)))
  rcases C.side k with h1 | h1
  · exact C.center.no_three _ _ O h1 (C.order _ _ h) hj'.2 (hk'.1.trans hj'.2) (hn h1)
  rcases C.side j with h2 | h2
  · exact (C.near k).no_three _ _ O h1 h2 (hk'.1.trans hj'.2) hj'.2 (hn h1)
  · exact (C.near k).no_three _ _ O (C.order _ _ h) h2 hk'.1 hj'.1 (hn (C.order _ _ h))

theorem same_lower (hs : Same g) (hd : 0 < d) (hsep : Spacing a d)
    {m : ℝ} (hm : m ≤ ‖g‖)
    (hgap : ∀ t : ℝ, d ≤ |t| → m ≤ ‖trim g (shift t g)‖) :
    m ≤ ‖piece g (C.rival g 1)‖ := by
  have he (k) : C.rival g 1 k = shift (C.near k).t g := by simp [rival,weight]
  by_cases hh : ∃ k, C.hit g k
  · obtain ⟨k, hk⟩ := hh
    refine le_trans ?_ (piece_single k ?_)
    · rw [he]
      exact hgap _ (C.far hsep k)
    · intro j hj
      rw [he]
      by_contra ht
      rcases lt_or_gt_of_ne hj with h | h
      · exact C.unique_hit O hs hd hsep h ht hk
      · exact C.unique_hit O hs hd hsep h hk ht
  · rw [piece_apart]
    · exact hm
    · intro k
      rw [he]
      exact by_contra fun ht => hh ⟨k,ht⟩

theorem proper_retain (hsep : Spacing a d) {m : ℝ} (hm : m ≤ ‖g‖) (hsp : Split g d m) :
    ∃ z : L 𝕜 p, m ≤ ‖z‖ ∧ (∀ᵐ t, ‖z t‖ ≤ ‖g t‖) ∧
      ∀ k, C.later k → Apart z (shift (C.near k).t g) := by
  classical
  by_cases hh : ∃ k, C.later k ∧ C.hit g k
  · let A := Finset.univ.filter fun k => C.later k ∧ C.hit g k
    have ha : A.Nonempty := by simpa [A,Finset.Nonempty] using hh
    let j := A.min' ha
    have hj : C.later j ∧ C.hit g j := (Finset.mem_filter.mp (A.min'_mem ha)).2
    have hj' := C.later_inside O hj.1 hj.2
    let v := shift (C.near j).t g
    let z := chop (meas_zeroSet v) g
    have hcut := chop_ae (meas_zeroSet v) g
    refine ⟨z, hsp _ (C.far hsep j) hj', ?_, ?_⟩
    · filter_upwards [hcut] with t ht
      by_cases h : t ∈ zeroSet v <;> simp [z, ht, h]
    · intro k hk
      have hz : Inside z g := by
        filter_upwards [hcut] with t ht
        by_cases h : t ∈ zeroSet v <;> simp [z, ht, h]
      by_cases hr : C.hit g k
      · have hk' := C.later_inside O hk hr
        have hle : j ≤ k := A.min'_le k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk, hr⟩)
        have hsub : Inside (shift (C.near k).t g) v := by
          rcases hle.eq_or_lt with he | hl
          · rw [← he]
            exact Eventually.of_forall fun _ => id
          · exact (C.near j).inside _ O (C.order _ _ hl) (meet_of_inside O.nonzero hj' hk')
        filter_upwards [hsub,hcut] with t ht hd
        by_cases h : t ∈ zeroSet v
        · exact Or.inr (not_ne_iff.mp fun hn => ht hn h)
        · exact Or.inl (hd.trans (Set.indicator_of_notMem h _))
      · have hap : Apart g (shift (C.near k).t g) := not_not.mp hr
        filter_upwards [hz, hap] with t ht hd
        exact or_iff_not_imp_left.mpr fun hn => hd.resolve_left (ht hn)
  · refine ⟨g, hm, Eventually.of_forall (fun _ => le_rfl), ?_⟩
    exact fun k hk => by_contra fun hn => hh ⟨k,hk,hn⟩


theorem proper_lower (hsep : Spacing a d) {m : ℝ} (hm : m ≤ ‖g‖) (hsp : Split g d m)
    {δ : ℝ} (hδ : 0 < δ) (hsmall : (n:ℝ) * (δ * ‖g‖) ≤ m/2) :
    m/2 ≤ ‖piece g (C.rival g δ)‖ := by
  classical
  obtain ⟨z, hz, hz', hret⟩ := C.proper_retain O hsep hm hsp
  let A := Finset.univ.filter fun k => ¬ C.later k
  have hh : ∀ i, i ∉ A → Apart z (C.rival g δ i) := by
    intro i hi
    have hl : C.later i := by simpa [A] using hi
    exact C.apart_rival δ (hret i hl)
  have hc : ∑ i ∈ A, ‖C.rival g δ i‖ ≤ m/2 := by
    have he (i) (hi : i ∈ A) : ‖C.rival g δ i‖ ≤ δ * ‖g‖ := by
      rw [rival, weight, ite_eq_right (Finset.mem_filter.mp hi).2, norm_smul_of_nonneg hδ.le, shift_norm]
    have hn : A.card ≤ n := by simpa using Finset.card_le_univ A
    apply (Finset.sum_le_card_nsmul A _ _ he).trans
    rw [nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)).trans hsmall
  linarith [piece_cost A hz' hh]

end Cluster

/-- The lower bound is fixed before the number of nearby competitors is chosen. -/
theorem Orbit.cluster_bound (O : Orbit b a g) (hd : 0 < d) (hsep : Spacing a d) :
    ∃ m : ℝ, 0 < m ∧ ∀ M : ℕ, ∃ δ : ℝ, 0 < δ ∧
      ∀ (n : ℕ), n ≤ M → ∀ {F c} (C : Cluster F a c n),
        m ≤ ‖piece g (C.rival g δ)‖ := by
  have hg := norm_pos_iff.mpr O.nonzero
  rcases dichotomy (u := g) O.hp.hf.ne hd with hs | ⟨r, hr, hsp⟩
  · obtain ⟨r, hr, hgap⟩ := trim_gap O.hp.hf.ne O.nonzero hd
    refine ⟨min r ‖g‖, lt_min hr hg, fun _ => ⟨1, one_pos, ?_⟩⟩
    exact fun _ _ _ _ C => C.same_lower O hs hd hsep (min_le_right _ _)
      (fun t ht => (min_le_left _ _).trans (hgap t ht))
  · let m := min r ‖g‖
    have hm : 0 < m := lt_min hr hg
    have hm' : Split g d m :=
      fun t ht h => (min_le_left _ _).trans (hsp t ht h)
    refine ⟨m/2, half_pos hm, ?_⟩
    intro M
    let δ := (m/2)/(((M:ℝ)+1) * ‖g‖)
    have hδ : 0 < δ := by unfold δ; positivity
    refine ⟨δ, hδ, ?_⟩
    intro n hn F c C
    apply C.proper_lower O hsep (min_le_right _ _) hm' hδ
    have hn' : (n:ℝ) ≤ (M:ℝ)+1 :=
      (show (n:ℝ) ≤ M by exact_mod_cast hn).trans (by linarith)
    apply (mul_le_mul_of_nonneg_right hn' (by positivity : 0 ≤ δ * ‖g‖)).trans
    unfold δ
    apply le_of_eq
    field_simp
    rfl

end SCSUpdate.RankProof
