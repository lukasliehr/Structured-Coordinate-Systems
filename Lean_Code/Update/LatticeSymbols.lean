module

public import Lean_Code.Update.LatticeGrid
public import Lean_Code.ShowcaseProofs.D.CyclicGraphPhase

@[expose] public section

/-!
# Positive product symbols and their pairwise weights

The archive's cyclic logarithm and chain rule allow independent periods and
powers on each coordinate. Use a two-term logistic weight to combine candidate
reconstructions. Its derivative constants are independent of both scalar
normalizations. This avoids differentiating a quotient of arbitrarily many terms.
-/

noncomputable section
namespace SCSUpdate.Lattice
open Finset ShowcaseProofs.D
open scoped ENNReal ComplexConjugate

variable {k : ℕ}

def logAxis (N : ℕ) [NeZero N] : C(UnitAddCircle, ℝ) where
  toFun := Function.Periodic.lift (f := fun t => (cyclicSymbolLog N t).re) (c := (1 : ℝ))
    (fun t => by simp only [cyclicSymbolLog, cyclicSymbol_periodic N t])
  continuous_toFun := (isQuotientMap_quotient_mk'.continuous_iff).2
    (Complex.continuous_re.comp (contDiff_cyclicSymbolLog N 0).continuous)

variable (N : Fin k → ℕ) [∀ i, NeZero (N i)] (w : Fin k → ℝ) (a : ℝ)

def logProduct : C(UnitAddTorus (Fin k), ℝ) where
  toFun t := a + ∑ i, w i * logAxis (N i) (t i)
  continuous_toFun := continuous_const.add (continuous_finsetSum _ fun i _ =>
    continuous_const.mul ((logAxis (N i)).continuous.comp (continuous_apply i)))

def positiveSymbol : Symbol k where
  toFun t := (Real.exp (logProduct N w a t) : ℂ)
  continuous_toFun := Complex.continuous_ofReal.comp
    (Real.continuous_exp.comp (logProduct N w a).continuous)

def weight : Symbol k where
  toFun t := (logisticReciprocal (logProduct N w a t) : ℂ)
  continuous_toFun := Complex.continuous_ofReal.comp
    ((contDiff_logisticReciprocal 0).continuous.comp (logProduct N w a).continuous)

lemma logProduct_apply (v : BandEuclidean k) :
    logProduct N w a (finiteGridTorusMap v) =
      a + ∑ i, w i * (cyclicSymbolLog (N i) (v i)).re := rfl

lemma logProduct_smooth :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (logProduct N w a ∘ finiteGridTorusMap) := by
  simp only [Function.comp_def, logProduct_apply]
  apply contDiff_const.add
  exact ContDiff.sum fun i _ => contDiff_const.mul (Complex.reCLM.contDiff.comp
    ((contDiff_cyclicSymbolLog (N i) _).comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff))

lemma positiveSymbol_smooth : Smooth (positiveSymbol N w a) :=
  Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (logProduct_smooth N w a))

lemma weight_smooth : Smooth (weight N w a) :=
  Complex.ofRealCLM.contDiff.comp ((contDiff_logisticReciprocal _).comp (logProduct_smooth N w a))

lemma logProduct_even (t : UnitAddTorus (Fin k)) :
    logProduct N w a (-t) = logProduct N w a t := by
  obtain ⟨x, rfl⟩ := finiteGridTorusMap_surjective k t
  rw [← finiteGridTorusMap_neg, logProduct_apply, logProduct_apply]
  simp [cyclicSymbolLog, Complex.log_re, cyclicSymbol_neg]

lemma positiveSymbol_real (t : UnitAddTorus (Fin k)) :
    positiveSymbol N w a (-t) = conj (positiveSymbol N w a t) := by
  simp only [positiveSymbol, ContinuousMap.coe_mk, logProduct_even, Complex.conj_ofReal]

lemma weight_real (t : UnitAddTorus (Fin k)) :
    weight N w a (-t) = conj (weight N w a t) := by
  simp [weight, logProduct_even]

lemma positiveSymbol_mul (v : Fin k → ℝ) (b : ℝ) (t : UnitAddTorus (Fin k)) :
    positiveSymbol N (w+v) (a+b) t = positiveSymbol N w a t * positiveSymbol N v b t := by
  simp only [positiveSymbol, logProduct, ContinuousMap.coe_mk, Pi.add_apply, add_mul,
    sum_add_distrib, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 2
  ring

lemma positiveSymbol_ne_zero (t : UnitAddTorus (Fin k)) : positiveSymbol N w a t ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'

lemma positiveSymbol_inverse (t : UnitAddTorus (Fin k)) :
    positiveSymbol N (-w) (-a) t * positiveSymbol N w a t = 1 := by
  rw [← positiveSymbol_mul, neg_add_cancel, neg_add_cancel]
  simp [positiveSymbol, logProduct]

lemma weight_mul (v : Fin k → ℝ) (b : ℝ) (t : UnitAddTorus (Fin k)) :
    weight N (v-w) (b-a) t * (positiveSymbol N w a t + positiveSymbol N v b t) =
      positiveSymbol N w a t := by
  have he := positiveSymbol_mul N (v-w) (b-a) w a t
  rw [sub_add_cancel, sub_add_cancel] at he
  rw [he, ← one_add_mul]
  have hp : (1:ℂ) + positiveSymbol N (v-w) (b-a) t ≠ 0 := by
    change 1 + (Real.exp _ : ℂ) ≠ 0
    rw [← Complex.ofReal_one, ← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  have he' : weight N (v-w) (b-a) t = (1 + positiveSymbol N (v-w) (b-a) t)⁻¹ := by
    simp [weight, positiveSymbol, logisticReciprocal]
  rw [he', ← mul_assoc, inv_mul_cancel₀ hp, one_mul]


-- Generalization of D.weighted_mixedAxisDeriv_cyclicReciprocal_le.
private lemma mixed_weight (r : Fin k → ℕ) (w : Fin k → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : Fin k → ℕ) [∀ i, NeZero (N i)], (∀ i, 2 ≤ N i) →
      ∀ (a : ℝ) (v : Fin k → ℝ), (∀ i, |v i| ≤ 3 / 4) →
        (∏ i, |v i| ^ r i) * ‖mixedAxisDeriv k r
          (fun x => logisticReciprocal (a + ∑ i, w i * (cyclicSymbolLog (N i) (x i)).re)) v‖ ≤ C := by
  have hRe : ‖Complex.reCLM‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
    simpa only [Complex.reCLM_apply, Real.norm_eq_abs, one_mul] using Complex.abs_re_le_norm u
  choose B hB₀ hB using fun n => weighted_iteratedDeriv_cyclicLog_linear_le n Complex.reCLM hRe
  choose A hA₀ hA using exists_iteratedDeriv_logisticReciprocal_bound
  let C := ∑ σ : (i : Fin k) → OrderedFinpartition (r i),
    A (∑ i, (σ i).length) * ∏ i, ∏ j, |w i| * B ((σ i).partSize j - 1)
  have hC : 0 ≤ C :=
    sum_nonneg fun σ _ => mul_nonneg (hA₀ _)
      (prod_nonneg fun i _ => prod_nonneg fun j _ => mul_nonneg (abs_nonneg _) (hB₀ _))
  refine ⟨C, hC, ?_⟩
  intro N _ hN a v hv
  let f (i : Fin k) : ℝ → ℝ := fun u => w i * (cyclicSymbolLog (N i) u).re
  have hf (i : Fin k) (n : ℕ) : ContDiff ℝ n (f i) :=
    contDiff_const.mul (Complex.reCLM.contDiff.comp (contDiff_cyclicSymbolLog (N i) n))
  have hh (i : Fin k) (n : ℕ) (hn : 0 < n) :
      |v i| ^ n * ‖iteratedDeriv n (f i) (v i)‖ ≤ |w i| * B (n - 1) := by
    have he : n - 1 + 1 = n := by omega
    have hbound := hB (n - 1) (N i) (hN i) (v i) (hv i)
    rw [he] at hbound
    change |v i| ^ n * ‖iteratedDeriv n (fun u => w i * (Complex.reCLM ∘ cyclicSymbolLog (N i)) u) (v i)‖ ≤ _
    rw [iteratedDeriv_const_mul_field, norm_mul, Real.norm_eq_abs (w i), mul_left_comm]
    exact mul_le_mul_of_nonneg_left hbound (abs_nonneg _)
  exact weighted_mixedAxisDeriv_sum_comp k r logisticReciprocal
    (fun n => contDiff_logisticReciprocal n) f hf a v A
    (fun i n => |w i| * B (n - 1)) (fun n => hA n _) hh

private theorem gridDerivativeWeight_eq_count {k : ℕ} (w : Fin k → ℝ) (I : List (Fin k)) :
    gridDerivativeWeight w I = ∏ i, w i ^ I.count i := by
  rw [gridDerivativeWeight, Finset.prod_list_map_count]
  exact prod_subset (subset_univ _) fun i _ hi => by
    rw [List.count_eq_zero_of_not_mem (mt List.mem_toFinset.mpr hi), pow_zero]

private theorem gridAxisDerivs_clm {k : ℕ} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (I : List (Fin k)) {f : BandEuclidean k → E}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) :
    gridAxisDerivs I (L ∘ f) = L ∘ gridAxisDerivs I f := by
  induction I with
  | nil => rfl
  | cons i I ih =>
    funext x
    change gridAxisDeriv i (gridAxisDerivs I (L ∘ f)) x =
      L (gridAxisDeriv i (gridAxisDerivs I f) x)
    rw [ih]
    unfold gridAxisDeriv
    have hf' := ((gridAxisDerivs_smooth hf I).differentiable (by simp) x).hasFDerivAt
    rw [(L.hasFDerivAt.comp x hf').fderiv, ContinuousLinearMap.comp_apply]

private theorem gridAxisDerivs_eq_count {k : ℕ} (I : List (Fin k)) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : BandEuclidean k → E}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) :
    gridAxisDerivs I f = gridAxisDerivs (bandDerivativeList I.count) f := by
  apply gridAxisDerivs_perm _ hf
  exact List.perm_iff_count.mpr fun i => (count_bandDerivativeList I.count i).symm

theorem weight_derivative (w : Fin k → ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (N : Fin k → ℕ) [∀ i, NeZero (N i)], (∀ i, 2 ≤ N i) →
      ∀ a : ℝ, finiteGridMixedDerivativeBound (weight N w a ∘ finiteGridTorusMap) B := by
  choose A hA hbound using fun r => mixed_weight r w
  let U := Fintype.piFinset (fun _ : Fin k => Icc 0 8)
  let B := ∑ r ∈ U, A r
  refine ⟨B, sum_nonneg fun _ _ => hA _, ?_⟩
  intro N _ hN a I hI x hx _
  let f (y : BandEuclidean k) := logisticReciprocal (logProduct N w a (finiteGridTorusMap y))
  have hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f :=
    (contDiff_logisticReciprocal _).comp (logProduct_smooth N w a)
  have he : weight N w a ∘ finiteGridTorusMap = Complex.ofRealCLM ∘ f := rfl
  rw [he, gridDerivativeWeight_eq_count, gridAxisDerivs_clm Complex.ofRealCLM I hf]
  change (∏ i, |x i| ^ I.count i) * ‖((gridAxisDerivs I f x : ℝ) : ℂ)‖ ≤ B
  rw [Complex.norm_real, gridAxisDerivs_eq_count I hf, gridAxisDerivs_bandDerivativeList _ _ _ hf,
    gridMixedDeriv_real]
  exact (hbound I.count N hN a x.ofLp hx).trans
    (single_le_sum (f := A) (fun _ _ => hA _)
      (Fintype.mem_piFinset.mpr fun i => mem_Icc.mpr ⟨Nat.zero_le _, hI i⟩))

theorem exists_weight_bound [NeZero k] (W : Window) (w : Fin k → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : Fin k → ℕ} [∀ i, NeZero (N i)], (∀ i, 2 ≤ N i) →
      ∀ {L : ℕ} [NeZero L] {G : Type} [AddCommGroup G] [Fintype G]
        {π : Grid k L →+ G} (hπ : Function.Surjective π) (a p : ℝ), W.covers p →
        ∀ x : G → ℂ, countNorm p (quotientAct hπ (weight N w a) x) ≤ C * countNorm p x := by
  obtain ⟨B, hB, hd⟩ := weight_derivative w
  obtain ⟨C, hC, h⟩ := exists_grid_bound W k hB
  exact ⟨C, hC, fun {N} _ hN {_} _ {_} _ _ {_} hπ a p hp x =>
    h hπ (weight_smooth N w a) (hd N hN a) p hp x⟩

end SCSUpdate.Lattice
