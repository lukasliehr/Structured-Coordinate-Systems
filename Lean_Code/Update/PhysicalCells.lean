module

public import Lean_Code.Update.PhysicalBlock
public import Lean_Code.ShowcaseProofs.A.Obstruction

@[expose] public section

/-! Synthesis and recovery on disjoint measurable cells of the line. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology Function
open SchauderTranslates.LpConstruction (SupportedOn norm_finset_sum_rpow)
open ShowcaseProofs (restrictLp restrictLp_ae norm_restrictLp_of_supported sum_restrictLp_rpow_le)
namespace SCSUpdate.Lattice.Physical
variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {ι : Type} [Fintype ι]

def tr (a : ℝ) : X p →ₗᵢ[ℝ] X p :=
  Lp.compMeasurePreservingₗᵢ ℝ (fun t : ℝ => t-a) (measurePreserving_sub_right volume a)

theorem tr_eq (a : ℝ) (u : X p) : tr a u = translateClass a u := rfl
theorem tr_trans (a b : ℝ) (u : X p) : tr a (tr b u) = tr (a+b) u :=
  ShowcaseProofs.translate_add _ _ _
@[simp] theorem tr_zero (u : X p) : tr 0 u = u := ShowcaseProofs.translate_zero _
theorem tr_ae (a : ℝ) (u : X p) : tr a u =ᵐ[volume] fun t => u (t-a) :=
  ShowcaseProofs.translate_ae _ _
theorem tr_norm (a : ℝ) (u : X p) : ‖tr a u‖ = ‖u‖ := (tr a).norm_map _

def synth (w : ι → X p) : (ι → ℝ) →ₗ[ℝ] X p where
  toFun x := ∑ i, x i • w i
  map_add' x y := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' t x := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum,RingHom.id_apply]

omit [Fact (1 ≤ p)] in
theorem synth_apply (w : ι → X p) (x : ι → ℝ) : synth w x = ∑ i, x i • w i := rfl

theorem synth_norm (hf : p ≠ ∞) {I : ι → Set ℝ} (hd : Pairwise (Disjoint on I))
    {w : ι → X p} (hs : ∀ i, SupportedOn (w i) (I i)) {z : ℝ} (hz : 0 ≤ z)
    (hw : ∀ i, ‖w i‖ = z) (x : ι → ℝ) : ‖synth w x‖ = z * countNorm p.toReal x := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hr := ENNReal.toReal_pos hp0 hf
  apply (Real.rpow_left_inj (norm_nonneg _) (mul_nonneg hz (countNorm_nonneg _ _)) hr.ne').mp
  rw [synth_apply, norm_finset_sum_rpow _ _ hp0 hf (fun i _ j _ hij =>
    ((hs i).real_smul _).ae_disjoint ((hs j).real_smul _) (hd hij)),
    Real.mul_rpow hz (countNorm_nonneg _ _),countNorm_rpow hr,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [norm_smul, hw,mul_comm, Real.mul_rpow hz (norm_nonneg _)]

omit [Fact (1 ≤ p)] in
theorem synth_supported {I : ι → Set ℝ} {S : Set ℝ} (hsub : ∀ i, I i ⊆ S)
    {w : ι → X p} (hs : ∀ i, SupportedOn (w i) (I i)) (x : ι → ℝ) :
    SupportedOn (synth w x) S :=
  SupportedOn.finset_sum _ _ (fun i _ => ((hs i).mono (hsub i)).real_smul _)

/-- The decoder only reads the specified region. -/
structure Frame (p : ℝ≥0∞) [Fact (1 ≤ p)] (E : Type) [AddCommGroup E] [Module ℝ E]
    (W : E → ℝ) (S : Set ℝ) (A B : ℝ) where
  put : E →ₗ[ℝ] X p
  get : X p →ₗ[ℝ] E
  inv : ∀ y, get (put y) = y
  upper : ∀ y, ‖put y‖ ≤ A * W y
  read : ∀ x, W (get x) ≤ B * ‖x‖
  supp : ∀ y, SupportedOn (put y) S
  kill : ∀ x, (∀ᵐ t : ℝ, t ∈ S → x t = 0) → get x = 0

omit [Fact (1 ≤ p)] in
private theorem restrict_zero {s : Set ℝ} (hs : MeasurableSet s) (x : X p)
    (hx : ∀ᵐ t, t ∈ s → x t = 0) : restrictLp s x = 0 := by
  apply Lp.ext
  filter_upwards [restrictLp_ae s x, (ae_restrict_iff' hs).mpr hx,
    Lp.coeFn_zero ℝ p (volume.restrict s)] with t ht ht' h0
  rw [ht,ht',h0]; rfl

theorem cell_frame (hf : p ≠ ∞) {I : ι → Set ℝ} (hi : ∀ i, MeasurableSet (I i))
    (hd : Pairwise (Disjoint on I)) {S : Set ℝ} (hsub : ∀ i, I i ⊆ S)
    {w : ι → X p} (hs : ∀ i, SupportedOn (w i) (I i)) {z A B : ℝ} (hz : 0 < z)
    (hw : ∀ i, ‖w i‖ = z) (ha : z ≤ A) (hb : z⁻¹ ≤ B) :
    ∃ F : Frame p (ι → ℝ) (countNorm p.toReal) S A B, F.put = synth w := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hr := ENNReal.toReal_pos hp0 hf
  have he (i) : ‖restrictLp (I i) (w i)‖ = z :=
    (norm_restrictLp_of_supported (hi i) (hs i)).trans (hw i)
  choose φ hφ hφ' using fun i => exists_dual_vector ℝ (restrictLp (I i) (w i))
    ((he i).trans_ne hz.ne')
  let D := LinearMap.pi fun i => (φ i).toLinearMap.comp (restrictLp (I i))
  refine ⟨⟨synth w, z⁻¹ • D, ?_, ?_, ?_, synth_supported hsub hs, ?_⟩, rfl⟩
  · intro y
    funext i
    change z⁻¹ * φ i (restrictLp (I i) (synth w y)) = y i
    rw [synth_apply,map_sum,Finset.sum_eq_single i]
    · rw [map_smul,map_smul,hφ',he]
      change z⁻¹ * (y i * z) = _
      field_simp
    · intro j _ hj
      rw [map_smul,restrict_zero (hi i) (w j) ?_,smul_zero]
      filter_upwards [hs j] with t ht hx
      exact ht (disjoint_left.mp (hd (Ne.symm hj)) hx)
    · simp
  · intro y
    rw [synth_norm hf hd hs hz.le hw]
    exact mul_le_mul_of_nonneg_right ha (countNorm_nonneg _ _)
  · intro x
    change countNorm p.toReal (z⁻¹ • D x) ≤ _
    rw [countNorm_smul hr,Real.norm_of_nonneg (inv_nonneg.mpr hz.le)]
    refine mul_le_mul hb ?_ (countNorm_nonneg _ _) ((inv_pos.mpr hz).le.trans hb)
    apply (Real.rpow_le_rpow_iff (countNorm_nonneg _ _) (norm_nonneg _) hr).mp
    rw [countNorm_rpow hr]
    refine le_trans (Finset.sum_le_sum ?_) (sum_restrictLp_rpow_le I hi hd hp0 hf x)
    intro i _
    apply Real.rpow_le_rpow (norm_nonneg _) _ hr.le
    exact ((φ i).le_opNorm _).trans_eq (by rw [hφ,one_mul])
  · intro x hx
    have hh : D x = 0 := by
      funext i
      change φ i (restrictLp (I i) x) = 0
      rw [restrict_zero (hi i) x (hx.mono fun _ h h' => h (hsub i h')),map_zero]
    change z⁻¹ • D x = 0
    rw [hh,smul_zero]


theorem Frame.off {E F : Type} [AddCommGroup E] [AddCommGroup F] [Module ℝ E] [Module ℝ F]
    {W : E → ℝ} {V : F → ℝ} {S T : Set ℝ} {A B C D : ℝ}
    (a : Frame p E W S A B) (b : Frame p F V T C D)
    (h : Disjoint S T) (x : F) : a.get (b.put x) = 0 := by
  apply a.kill
  filter_upwards [b.supp x] with t ht hs
  exact ht (disjoint_left.mp h hs)

def region (R : ℕ) (H : ℝ) := {x : ℝ | R < |x| ∧ |x| ≤ H}
def budget (M C : ℝ) := (2*M+3)*C

variable {m r R : ℕ} {C M B ε H ξ T : ℝ} {σ : Vec r}
variable {P : Packet r m} {j : Fin m}
open Channels

abbrev Main (p : ℝ≥0∞) [Fact (1 ≤ p)] (P : Packet r m) (R : ℕ) (H M : ℝ) :=
  Frame p (P.Ω → ℝ) (countNorm p.toReal) (region R H) M (2*M)
abbrev Aux (p : ℝ≥0∞) [Fact (1 ≤ p)] (P : Packet r m) (ξ T : ℝ) :=
  Frame p (Data P.ch) (dataNorm P.ch p.toReal) (Icc ξ (ξ+T)) 3 3

def extra (P : Packet r m) (j : Fin m) (u : ℝ) : Vec P.n →ₗ[ℝ] Data P.ch where
  toFun := P.extras u j
  map_add' x y := by simp only [Packet.extras,Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' t x := by
    simp only [Packet.extras,Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum,RingHom.id_apply]

def combine (A : Main p P R H M) (Z : Aux p P ξ T) (hξ : H < ξ)
    (E : P.Model σ j p.toReal C ε B) (lam : Fin m × Fin P.n → ℝ) : Plan p P.n where
  hn := P.hn
  a i := lam (j,i)
  σ i := P.sign (j,i)
  signs _ := P.hs _
  Y := A.put.comp E.Y + Z.put.comp (extra P j p.toReal)
  D := E.D.comp (A.get.prod Z.get)
  u := E.u
  W := E.W
  inverse x := by
    have hd : Disjoint (region R H) (Icc ξ (ξ+T)) := by
      exact disjoint_left.mpr fun t ht ht' =>
        hξ.not_ge (ht'.1.trans ((le_abs_self t).trans ht.2))
    change E.D (A.get (A.put (E.Y x) + Z.put (P.extras _ j x)),
      Z.get (A.put (E.Y x) + Z.put (P.extras _ j x))) = x
    rw [map_add,map_add,A.inv,Z.inv,A.off Z hd,Z.off A hd.symm,add_zero,zero_add,E.inverse]

theorem combine_bound (A : Main p P R H M) (Z : Aux p P ξ T) (hξ : H < ξ)
    (E : P.Model σ j p.toReal C ε B) (lam : Fin m × Fin P.n → ℝ)
    (hM : 2 ≤ M) (hC : 1 ≤ C) :
    (combine A Z hξ E lam).Bound C (budget M C) B := by
  refine ⟨?_,?_,E.cuts,E.coords,E.functional,E.test⟩
  · intro x
    apply (norm_add_le _ _).trans
    apply (add_le_add (A.upper (E.Y x)) (Z.upper (P.extras _ j x))).trans
    have hn : 0 ≤ dataNorm P.ch p.toReal (P.extras p.toReal j x) := by
      unfold dataNorm
      positivity
    apply le_trans _ (show (2*M+3)*(countNorm p.toReal (E.Y x) +
        dataNorm P.ch _ (P.extras _ j x)) ≤ budget M C * E.W x from
      (mul_le_mul_of_nonneg_left (E.upper x) (by linarith)).trans_eq (mul_assoc _ _ _).symm)
    nlinarith [countNorm_nonneg p.toReal (E.Y x)]
  · intro y
    apply (E.read (A.get y) (Z.get y)).trans
    apply (mul_le_mul_of_nonneg_left (add_le_add (A.read y) (Z.read y)) (by linarith : 0 ≤ C)).trans_eq
    unfold budget
    ring

theorem combine_geometry (A : Main p P R H M) (Z : Aux p P ξ T) (hξ : H < ξ)
    (E : P.Model σ j p.toReal C ε B) (lam : Fin m × Fin P.n → ℝ)
    (hH : (R:ℝ) < H) (hT : 0 < T)
    (hl : ∀ i, (R:ℝ) < |lam i|) (hsep : ∀ i k, i ≠ k → (R:ℝ) < |lam i-lam k|) :
    (combine A Z hξ E lam).Geometry R := by
  refine ⟨fun i => hl _, fun i k h => hsep _ _ (by simpa using h), ξ+T, by linarith,?_⟩
  intro x
  have ha := A.supp (E.Y x)
  have hz := Z.supp (P.extras p.toReal j x)
  filter_upwards [ha,hz,Lp.coeFn_add (A.put (E.Y x)) (Z.put (P.extras p.toReal j x))]
    with t ht ht' he hn
  change (A.put (E.Y x) + Z.put (P.extras p.toReal j x)) t ≠ 0 at hn
  by_cases hm : t ∈ region R H
  · exact ⟨hm.1, hm.2.trans (by linarith)⟩
  have hh : t ∈ Icc ξ (ξ+T) := by
    by_contra hb
    exact hn (by rw [he,Pi.add_apply,ht hm,ht' hb,add_zero])
  have htpos : 0 < t := by linarith [hh.1,Nat.cast_nonneg (α := ℝ) R]
  rw [abs_of_pos htpos]
  exact ⟨by linarith [hh.1],hh.2⟩

end SCSUpdate.Lattice.Physical
