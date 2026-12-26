module

public import Lean_Code.Update.PhysicalError

@[expose] public section

/-! Estimates at one member of the exponent interval. The constants controlling
geometry, recovery, error and the coefficient bound are uniform on the interval. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology Function
namespace SCSUpdate.Lattice.Physical
open Density Channels
variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {r m R : ℕ} {P : Packet r m}
  {A : Fin m → SignedList r} {T L δ ε τ M C B q e ξ H μ η κ : ℝ} {j : Fin m}
  {x y f z g : X p} {v h w V : Raw} {J : Set ℝ}

theorem budget_pos (hM : 2 ≤ M) (hC : 1 ≤ C) : 0 < budget M C :=
  mul_pos (by linarith) (by linarith)

theorem transfer_le (hM : 2 ≤ M) (hC : 1 ≤ C) : 2 ≤ transferConst C (budget M C) := by
  apply le_trans _ (le_max_left _ _)
  have hh : 1 ≤ budget M C := by
    unfold budget
    nlinarith
  nlinarith

theorem mem_error (_hV : AEStronglyMeasurable V volume) (hx : x =ᵐ[volume] v)
    (he : eLpNorm (fun t => V t - v t) p volume < .ofReal ε) :
    ∃ g : X p, g =ᵐ[volume] V ∧ ‖g-x‖ ≤ ε := by
  have hp : 0 < ε := ENNReal.ofReal_pos.mp (zero_le.trans_lt he)
  have he' : eLpNorm (V - (x : ℝ → ℝ)) p volume < .ofReal ε := by
    refine lt_of_eq_of_lt (eLpNorm_congr_ae ?_) he
    exact hx.mono fun t ht => by rw [Pi.sub_apply,ht]
  have hdiff : MemLp (V - (x : ℝ → ℝ)) p volume :=
    memLp_iff.mpr (he'.trans_le le_top)
  have hv : MemLp V p volume := by simpa using hdiff.add (Lp.memLp x)
  let g := hv.toLp V
  have hg : g =ᵐ[volume] V := hv.coeFn_toLp
  refine ⟨g,hg,?_⟩
  rw [← dist_eq_norm, Lp.dist_def, eLpNorm_congr_ae
    (hg.sub (EventuallyEq.refl (ae volume) (x : ℝ → ℝ)))]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he'.le).trans_eq (ENNReal.toReal_ofReal hp.le)

theorem normalize_target {f : X p} (hh : TestTarget R h)
    (hrep : f =ᵐ[volume] h) : Target R (‖f‖⁻¹ • f) := by
  have hn : f ≠ 0 := by
    intro hz
    exact hh.1 (hrep.symm.trans (by rw [hz]; exact Lp.coeFn_zero _ _ _))
  constructor
  · rw [norm_smul_of_nonneg (by positivity : 0 ≤ ‖f‖⁻¹), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
  · filter_upwards [Lp.coeFn_smul ‖f‖⁻¹ f, hrep, hh.2.2.2] with t ht he hs h
    rw [ht,Pi.smul_apply,he,hs h,smul_zero]

def size (P : Packet r m) (M η τ : ℝ) := mass P * M + η + τ

theorem Placement.final_size (S : Placement P A R T L δ)
    (hx : ‖x‖ ≤ M) (hz : ‖z‖ ≤ η) (hg : ‖g-(S.engine x+z)‖ ≤ τ) :
    ‖g‖ ≤ size P M η τ := by
  have hu := (S.engine_norm x).trans (mul_le_mul_of_nonneg_left hx (mass_pos P).le)
  have hv := (norm_add_le _ _).trans (add_le_add hu hz)
  have hh := (norm_sub_norm_le g _).trans hg
  unfold size
  linarith

/-- Tolerances after the discrete model is chosen. -/
structure Small (P : Packet r m) (M C B q e ε τ κ μ : ℝ) : Prop where
  Mlo : 2 ≤ M
  Clo : 1 ≤ C
  Bpos : 0 < B
  qpos : 0 < q
  budget : q * Physical.budget M C ≤ e
  margin : e < 1
  discrete : M * ε ≤ q/4
  channelPos : 0 < τ
  channel : 3 * τ * B ≤ q/2
  list : (8 * Physical.budget M C) * κ ≤ q/8
  listPos : 0 < κ
  trunc : (r:ℝ) * μ ≤ q/8
  norm : μ ≤ 1/(2*M)
  shift : mass P * (μ+μ) ≤ τ

theorem Placement.finish_at (S : Placement P A R T L δ)
    (E : P.Model (A j).sign j p.toReal C ε B)
    (hsm : Small P M C B q e ε τ κ μ)
    (hr : 0 < r) (hf : p ≠ ∞) (hp : 0 < p.toReal)
    (hv : x =ᵐ[volume] v) (hh : f =ᵐ[volume] h) (hft : Target R (‖f‖⁻¹ • f))
    (hlist : GoodList (A j) v h (4 * budget M C) κ p.toReal)
    (hwin : M⁻¹ < ‖x‖ ∧ ‖x‖ < M)
    (hy : ∀ᵐ t : ℝ, T < |t| → y t = 0)
    (hxy : ‖x-y‖ ≤ μ) (hyx : ‖y‖ ≤ ‖x‖)
    (hclose : ∀ a b, |a-b| < δ → ‖tr a x-tr b x‖ ≤ μ)
    (hz : ‖z‖ ≤ η) (hg : ‖g-(S.engine x+z)‖ ≤ τ)
    (Z : Aux p P ξ H) (hξ : S.H < ξ) (hH : 0 < H)
    (hz' : ∀ b : Vec P.n, ‖mix P S.lam j z b - Z.put (P.extras p.toReal j b)‖ ≤
      τ * ∑ i, |b i|) :
    g ≠ 0 ∧ ∃ F : Block p, F.Family g (‖f‖⁻¹ • f) R Set.univ
      (transferConst C (budget M C)) e ∧ F.Coordinates (B * (budget M C * size P M η τ)) := by
  have hM : 0 < M := by linarith [hsm.Mlo]
  have hlo : (2*M)⁻¹ ≤ ‖y‖ := by
    have hh : M⁻¹ = (2*M)⁻¹ + 1/(2*M) := by field_simp; ring
    linarith [hwin.1,hsm.norm,norm_sub_norm_le x y]
  have hpos : 0 < ‖y‖ := (by positivity : 0 < (2*M)⁻¹).trans_le hlo
  have hlo' := inv_anti₀ (by positivity : 0 < (2*M)⁻¹) hlo
  rw [inv_inv] at hlo'
  have hhi := hyx.trans hwin.2.le
  obtain ⟨G,hG⟩ := S.main_frame j y hf hy hpos hlo' hhi
  have hα : gain (A j) p.toReal ∈ Ioo (4 * budget M C) (8 * budget M C) := by
    exact ⟨hlist.1,hlist.2.1.trans_eq (by ring)⟩
  have hlist' := listed_close hf hv hh hlist
  have hcenter := center_error (q := q/4) hr hp hxy hlist' (by
    linarith [hsm.trunc,hsm.list,mul_le_mul_of_nonneg_right hα.2.le hsm.listPos.le])
  have hx (i) := (S.approximation j hxy hclose i).trans hsm.shift
  have herr := S.raw_error E hf hy hhi G hG Z hξ hz' hcenter hsm.discrete
    hsm.qpos hg hx hsm.channelPos hsm.channel
  have hbound := combine_bound G Z hξ E S.lam hsm.Mlo hsm.Clo
  have hgeo := combine_geometry G Z hξ E S.lam S.hH hH S.far S.sep
  exact (combine G Z hξ E S.lam).finish hbound hsm.Clo (budget_pos hsm.Mlo hsm.Clo)
    hsm.Bpos hα hgeo hft herr hsm.qpos.le hsm.budget hsm.margin (S.final_size hwin.2.le hz hg)


variable {s Q : ℝ} {a : ℕ}

theorem Placement.uniform (S : Placement P A R T L δ)
    (hsm : Small P M C B q e ε τ κ μ)
    (hR : 0 < R) (ha : 0 < a) (hr : 0 < r)
    (he : 0 < e) (he' : e < 1 / (a:ℝ))
    (hη : 0 < η) (hs : 1 < s) (hJ : J.Nonempty) (hsub : J ⊆ Ioo s Q)
    (hv : Center v) (hh : TestTarget R h)
    (hwin : ∀ t ∈ J, M⁻¹ < power t v ∧ power t v < M)
    (hl : ∀ t ∈ J, ∃ j, GoodList (A j) v h (4 * budget M C) κ t)
    (hmodel : ∀ t ∈ J, ∀ j, Nonempty (P.Model (A j).sign j t C ε B))
    (htrunc : ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ∞ → 1 ≤ p.toReal → p.toReal ≤ Q →
      ∀ (x : X p), x =ᵐ[volume] v → ∃ y : X p, (∀ᵐ t, T < |t| → y t = 0) ∧
        ‖x-y‖ ≤ μ ∧ ‖y‖ ≤ ‖x‖)
    (hclose : ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ∞ → 1 ≤ p.toReal → p.toReal ≤ Q →
      ∀ (x : X p), x =ᵐ[volume] v → ∀ a b, |a-b| < δ → ‖tr a x-tr b x‖ ≤ μ)
    (hw : Realization P.ch P.sign S.lam J τ 0 w H)
    (hwtop : eLpNorm w ∞ volume < .ofReal η)
    (hws : eLpNorm w (.ofReal s) volume < .ofReal η)
    (hξ : S.H < ξ) (hV : AEStronglyMeasurable V volume)
    (herr : ∀ t ∈ J, eLpNorm (fun x => V x - (Density.principal v 1 P.c S.shiftOf x +
      auxiliary false ξ w x)) (.ofReal t) volume < .ofReal τ) :
    UniformTest (ENNReal.ofReal '' J) V h R a Set.univ (transferConst C (budget M C)) false := by
  have hM : 0 < M := by linarith [hsm.Mlo]
  have hB := hsm.Bpos
  have hU := budget_pos hsm.Mlo hsm.Clo
  have hZ : 0 < size P M η τ := by
    have := mass_pos P
    have := hsm.channelPos
    unfold size
    positivity
  have hi : ENNReal.ofReal '' J ⊆ Ioo 1 ∞ := by
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨ENNReal.one_lt_ofReal.mpr (hs.trans (hsub ht).1),ENNReal.ofReal_lt_top⟩
  refine ⟨hJ.image _,hi,ha,hR,transfer_le hsm.Mlo hsm.Clo,
    e,B * (budget M C * size P M η τ),he,he',by positivity,?_⟩
  intro p ip hp
  have hf := (hi hp).2.ne
  have hpJ : p.toReal ∈ J := by
    obtain ⟨u,hu,hu'⟩ := hp
    rw [← hu',ENNReal.toReal_ofReal (zero_lt_one.trans (hs.trans (hsub hu).1)).le]
    exact hu
  have hs' := (hsub hpJ).1
  have ht := (hs.trans hs').le
  have hQ := (hsub hpJ).2.le
  let x := (hv.2.1 p ip.out).toLp v
  let f := (hh.2.2.1 p ip.out).toLp h
  let z := (hw.mem p ip.out).toLp w
  have hx : x =ᵐ[volume] v := (hv.2.1 p ip.out).coeFn_toLp
  have hrep : f =ᵐ[volume] h := (hh.2.2.1 p ip.out).coeFn_toLp
  have hz : z =ᵐ[volume] w := (hw.mem p ip.out).coeFn_toLp
  have htarg := normalize_target hh hrep
  obtain ⟨j,hj⟩ := hl _ hpJ
  obtain ⟨E⟩ := hmodel _ hpJ j
  obtain ⟨y,hy,hxy,hyx⟩ := htrunc p hf ht hQ x hx
  obtain ⟨Z,hZ'⟩ := aux_frame hw hpJ hz ξ j
  have hz' : ‖tr ξ z‖ ≤ η := by
    have hu := Entire.higher_bound (zero_lt_one.trans hs) hs'.le
      (Entire.ae_norm_bound hwtop.le hη.le) hws.le
    rw [ENNReal.ofReal_toReal hf] at hu
    rw [tr_norm,Lp.norm_def,eLpNorm_congr_ae hz]
    exact ENNReal.toReal_le_of_le_ofReal hη.le hu
  have hwrep : tr ξ z =ᵐ[volume] auxiliary false ξ w :=
    ShowcaseProofs.translate_ae_congr _ _ hz
  have hre : (S.engine x + tr ξ z : X p) =ᵐ[volume]
      (Density.principal v 1 P.c S.shiftOf + auxiliary false ξ w) :=
    (Lp.coeFn_add _ _).trans ((S.engine_ae hx).add hwrep)
  have heV := herr _ hpJ
  rw [ENNReal.ofReal_toReal hf] at heV
  obtain ⟨g,hg,hg'⟩ := mem_error hV hre heV
  have hn := hwin _ hpJ
  rw [power_norm hf hx] at hn
  obtain ⟨hne,F,hF,hco⟩ := S.finish_at E hsm hr hf (zero_lt_one.trans_le ht) hx hrep htarg
    hj hn hy hxy hyx (hclose p hf ht hQ x hx) hz' hg' Z hξ hw.top hZ'
  exact ⟨g,f,hg,hne,hrep,htarg,by simp,F,hF,hco,by simp⟩

end SCSUpdate.Lattice.Physical
