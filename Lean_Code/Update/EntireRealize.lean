module

public import Lean_Code.Update.EntirePath

@[expose] public section

/-! Locally uniform complex convergence, uniform real convergence, and
uniform Lᵖ convergence of each path on compact exponent windows. -/

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace SCSUpdate.Density.Entire
variable {s : ℝ} {D : Set ℝ} {even : Bool} {n m : ℕ}
namespace Ray.Path
variable {A : Ray s D even} (x : A.Path)

private theorem distance {U : Type} [PseudoMetricSpace U] {f : ℕ → U}
    (h : ∀ i ≥ n, dist (f (i+1)) (f i) ≤ cap (i+1)) (hn : n ≤ m) :
    dist (f m) (f n) ≤ cap n - cap m := by
  induction m, hn using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    refine (dist_triangle _ (f m) _).trans ((add_le_add (h m hm) ih).trans ?_)
    rw [cap_succ]
    linarith

private theorem close_limit {U : Type} [MetricSpace U] [CompleteSpace U] [Nonempty U] {f : ℕ → U}
    (h : ∀ i ≥ n, dist (f (i+1)) (f i) ≤ cap (i+1)) :
    Tendsto f atTop (𝓝 (limUnder atTop f)) ∧ dist (limUnder atTop f) (f n) ≤ cap n := by
  have hc : CauchySeq f := by
    refine Metric.cauchySeq_iff'.mpr fun ε he => ?_
    obtain ⟨N,hN,hε⟩ := ((eventually_ge_atTop n).and (cap_lim.eventually (gt_mem_nhds he))).exists
    refine ⟨N, fun i hi => ?_⟩
    exact (distance (fun j hj => h j (hN.trans hj)) hi).trans_lt
      ((sub_le_self _ (cap_pos i).le).trans_lt hε)
  refine ⟨hc.tendsto_limUnder, le_of_tendsto (hc.tendsto_limUnder.dist tendsto_const_nhds) ?_⟩
  filter_upwards [eventually_ge_atTop n] with i hi
  exact (distance h hi).trans (sub_le_self _ (cap_pos i).le)

def real : Raw := fun t => limUnder atTop (fun n => (x.val n).v t)

def complex (z : ℂ) : ℂ := limUnder atTop (fun n => (x.val n).F z)

theorem real_close (t : ℝ) (n : ℕ) :
    Tendsto (fun i => (x.val i).v t) atTop (𝓝 (x.real t)) ∧
      dist (x.real t) ((x.val n).v t) ≤ cap n := by
  apply close_limit (f := fun i => (x.val i).v t)
  intro i _
  rw [dist_eq_norm]
  exact (x.property i).uniform t

theorem complex_close (z : ℂ) (hn : ‖z‖ ≤ n) :
    Tendsto (fun i => (x.val i).F z) atTop (𝓝 (x.complex z)) ∧
      dist (x.complex z) ((x.val n).F z) ≤ cap n := by
  apply close_limit (f := fun i => (x.val i).F z)
  intro i hi
  rw [dist_eq_norm]
  exact (x.property i).disk z (hn.trans (Nat.cast_le.mpr hi))

theorem diff : Differentiable ℂ x.complex := by
  have ht : TendstoLocallyUniformlyOn (fun n => (x.val n).F) x.complex atTop univ := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
    intro K _ hK
    obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn (continuousOn_id : ContinuousOn id K)
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε he => ?_
    obtain ⟨N,hN⟩ := exists_nat_gt R
    filter_upwards [eventually_ge_atTop N, cap_lim.eventually (gt_mem_nhds he)]
      with n hn hε z hz
    exact (x.complex_close z ((hR z hz).trans (hN.le.trans (Nat.cast_le.mpr hn)))).2.trans_lt hε
  exact differentiableOn_univ.mp (ht.differentiableOn
    (Eventually.of_forall fun i => (x.val i).good.diff.differentiableOn) isOpen_univ)

theorem re (t : ℝ) : x.complex t = (x.real t : ℂ) := by
  obtain ⟨n,hn⟩ := exists_nat_gt ‖(t:ℂ)‖
  refine tendsto_nhds_unique (x.complex_close t hn.le).1 ?_
  exact (Complex.continuous_ofReal.continuousAt.tendsto.comp (x.real_close t 0).1).congr'
    (Eventually.of_forall fun i => ((x.val i).good.re t).symm)

theorem cont : Continuous x.real :=
  (Complex.continuous_re.comp (x.diff.continuous.comp Complex.continuous_ofReal)).congr
    fun t => by simp [x.re]

theorem even_real (h : even = true) : Function.Even x.real := by
  intro t
  exact tendsto_nhds_unique (x.real_close (-t) 0).1
    ((x.real_close t 0).1.congr' (Eventually.of_forall fun i => ((x.val i).symm h t).symm))

theorem pos (t : ℝ) : 0 < x.real t := by
  have hl (n : ℕ) : (1 + cap n) * (x.val 0).v t ≤ 2 * (x.val n).v t := by
    induction n with
    | zero => norm_num [cap]
    | succ n ih =>
      have h := (x.property n).protect t
      apply le_of_mul_le_mul_left _ (add_pos one_pos (cap_pos n))
      nlinarith [mul_le_mul_of_nonneg_left ih (add_pos one_pos (cap_pos (n+1))).le]
  have h : (x.val 0).v t ≤ 2 * x.real t := by
    refine ge_of_tendsto ((x.real_close t 0).1.const_mul 2) (Eventually.of_forall fun i => ?_)
    exact le_trans (by nlinarith [(cap_pos i), (x.val 0).pos t]) (hl i)
  linarith [(x.val 0).pos t]

theorem entire : ∃ F, EntireOnReal F x.real ∧ (even = true → Function.Even F) := by
  by_cases h : even = true
  · let F : ℂ → ℂ := fun z => (x.complex z + x.complex (-z)) / 2
    refine ⟨F, ⟨(x.diff.add (x.diff.comp differentiable_id.neg)).div_const _,
      fun t => ⟨?_, x.pos _⟩⟩, fun _ z => ?_⟩
    · unfold F
      rw [← Complex.ofReal_neg, x.re, x.re, x.even_real h t]
      ring
    · simp [F, add_comm]
  exact ⟨x.complex, ⟨x.diff, fun t => ⟨x.re t, x.pos t⟩⟩, fun hh => (h hh).elim⟩

theorem decay : Tendsto x.real (cocompact ℝ) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨n,hn⟩ := (cap_lim.eventually (gt_mem_nhds (half_pos he))).exists
  obtain ⟨R,hR⟩ := (x.val n).good.tail _ (half_pos he)
  rw [← Metric.cobounded_eq_cocompact]
  filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop R)] with t ht
  refine (dist_triangle _ ((x.val n).v t) _).trans_lt ?_
  rw [dist_zero_right]
  exact (add_lt_add_of_lt_of_le ((x.real_close t n).2.trans_lt hn) (hR t ht)).trans_eq (add_halves _)

theorem real_extend (n : ℕ) (u : Seed even) (h : Edit (A.exp n) n (x.val n) u) :
    (x.extend n u h).real = u.v := by
  funext t
  refine tendsto_nhds_unique ((x.extend n u h).real_close t 0).1 (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop n] with i hi
  simp [extend, not_le.mpr hi]

theorem cylinder_image {U : Set A.Path} (hu : U ∈ 𝓝 x) :
    ∃ n, ∀ u : Seed even, Edit (A.exp n) n (x.val n) u → u.v ∈ real '' U := by
  obtain ⟨n,hn⟩ := x.cylinder hu
  refine ⟨n, fun u h => ⟨x.extend n u h, hn _ ?_, x.real_extend n u h⟩⟩
  intro k hk
  simp [extend, hk]

theorem real_continuous (t : ℝ) : Continuous (fun x : A.Path => x.real t) := by
  refine continuous_iff_continuousAt.mpr fun y => Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨n,hn⟩ := (cap_lim.eventually (gt_mem_nhds (half_pos he))).exists
  filter_upwards [y.agree n] with z hz
  have h := (z.real_close t n).2
  rw [hz] at h
  exact (dist_triangle_right _ _ _).trans_lt
    ((add_lt_add (h.trans_lt hn) ((y.real_close t n).2.trans_lt hn)).trans_eq (add_halves _))

theorem lp_dist {r : ℝ} (hr : A.exp n ≤ r) (hn : n ≤ m) :
    eLpNorm ((x.val m).v - (x.val n).v) (.ofReal r) volume ≤ .ofReal (cap n - cap m) := by
  induction m, hn using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hstep := higher_bound (a := A.exp m) (zero_lt_one.trans (A.one_lt m))
      ((A.anti hm).trans hr) (Eventually.of_forall (x.property m).uniform) (x.property m).lp
    have h := sub_bound (ENNReal.one_le_ofReal.mpr ((A.one_lt n).le.trans hr))
      (x.val (m+1)).good.integrable.1 (x.val m).good.integrable.1 (x.val n).good.integrable.1
    refine h.trans ((add_le_add hstep ih).trans ?_)
    rw [← ENNReal.ofReal_add (cap_pos _).le (sub_nonneg.mpr (cap_le hm)), cap_succ]
    exact ENNReal.ofReal_le_ofReal (by linarith)

theorem lp_close {r : ℝ} (hr : A.exp n ≤ r) :
    eLpNorm (x.real - (x.val n).v) (.ofReal r) volume ≤ .ofReal (cap n) := by
  refine Lp.eLpNorm_le_of_ae_tendsto (u := atTop) (f := fun m => (x.val m).v - (x.val n).v)
    ?_ (fun m => (x.val m).good.integrable.1.sub (x.val n).good.integrable.1)
    (x.cont.aestronglyMeasurable.sub (x.val n).good.integrable.1)
    (Eventually.of_forall fun t => (x.real_close t 0).1.sub tendsto_const_nhds)
  filter_upwards [eventually_ge_atTop n] with m hm
  exact (x.lp_dist hr hm).trans (ENNReal.ofReal_le_ofReal (sub_le_self _ (cap_pos _).le))

theorem mem {r : ℝ} (hr : r ∈ D) : MemLp x.real (.ofReal r) volume := by
  obtain ⟨n,hn⟩ := A.cofinal r hr
  have hi : MemLp (x.real - (x.val n).v) (.ofReal r) volume :=
    (x.lp_close hn).trans_lt ENNReal.ofReal_lt_top
  simpa only [sub_add_cancel] using hi.add
    ((x.val n).good.all.atReal ((A.one_lt n).le.trans hn))

theorem bounded : MemLp x.real ∞ volume := by
  obtain ⟨C, -, hC⟩ := (x.val 0).good.bounded
  refine memLp_top_of_bound x.cont.aestronglyMeasurable (cap 0 + C)
    (Eventually.of_forall fun t => ?_)
  rw [← dist_zero_right (x.real t)]
  exact (dist_triangle _ ((x.val 0).v t) _).trans
    (add_le_add (x.real_close t 0).2 (by rw [dist_zero_right]; exact hC t))

theorem uniform {J : Set ℝ} (hc : IsCompact J) (hj : J ⊆ D) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ y in 𝓝 x, ∀ r ∈ J, power r (real y - x.real) < ε := by
  rcases J.eq_empty_or_nonempty with h | h
  · simp [h]
  obtain ⟨k,hk⟩ := A.cofinal _ (hj (hc.sInf_mem h))
  obtain ⟨n,hn,hε⟩ := ((eventually_ge_atTop k).and
    (cap_lim.eventually (gt_mem_nhds (half_pos he)))).exists
  filter_upwards [x.agree n] with y hy r hr
  have hnr := (A.anti hn).trans (hk.trans (csInf_le hc.bddBelow hr))
  have h1 := y.lp_close hnr
  have h2 := x.lp_close hnr
  rw [hy] at h1
  rw [sub_reverse] at h2
  have hh := sub_bound (ENNReal.one_le_ofReal.mpr ((A.one_lt n).le.trans hnr))
    y.cont.aestronglyMeasurable (x.val n).good.integrable.1 x.cont.aestronglyMeasurable
  have hl := hh.trans (add_le_add h1 h2)
  rw [← ENNReal.ofReal_add (cap_pos n).le (cap_pos n).le] at hl
  exact (ENNReal.toReal_le_of_le_ofReal (by have := cap_pos n; positivity) hl).trans_lt
    ((add_lt_add hε hε).trans_eq (add_halves _))

end Ray.Path
end SCSUpdate.Density.Entire
