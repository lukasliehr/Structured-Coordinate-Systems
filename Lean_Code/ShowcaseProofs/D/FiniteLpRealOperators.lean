module

public import Lean_Code.ShowcaseProofs.D.CyclicOperator

@[expose] public section

/-! Restrict a real-preserving complex counting operator to real arrays. -/

noncomputable section
open Finset
open scoped ENNReal ComplexConjugate

namespace ShowcaseProofs.D

section
variable {G E F : Type*} [Fintype G] [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] {p : ℝ≥0∞} [Fact (1 ≤ p)]

def finiteLpPointwiseLinear (A : E →L[ℝ] F) :
    FiniteLp G E p →ₗ[ℝ] FiniteLp G F p where
  toFun f := ⟨fun g => A (f g), Memℓp.all _⟩
  map_add' f g := lp.ext (funext fun _ => A.map_add _ _)
  map_smul' a f := lp.ext (funext fun _ => A.map_smul a _)

theorem norm_finiteLpPointwiseLinear_le (hp : 0 < p.toReal) (A : E →L[ℝ] F)
    (f : FiniteLp G E p) : ‖finiteLpPointwiseLinear A f‖ ≤ ‖A‖ * ‖f‖ := by
  rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp f, tsum_fintype, tsum_fintype]
  have hsum : (∑ g : G, ‖A (f g)‖ ^ p.toReal) ≤ ‖A‖ ^ p.toReal * ∑ g, ‖f g‖ ^ p.toReal := by
    rw [mul_sum]
    refine sum_le_sum fun g _ => ?_
    rw [← Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
    exact Real.rpow_le_rpow (norm_nonneg _) (A.le_opNorm _) hp.le
  change (∑ g : G, ‖A (f g)‖ ^ p.toReal) ^ (1 / p.toReal) ≤ _
  refine (Real.rpow_le_rpow (sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) hsum
    (by positivity)).trans_eq ?_
  rw [Real.mul_rpow (by positivity) (sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _),
    ← Real.rpow_mul (norm_nonneg _), one_div, mul_inv_cancel₀ hp.ne', Real.rpow_one]

def finiteLpPointwise (hp : 0 < p.toReal) (A : E →L[ℝ] F) :
    FiniteLp G E p →L[ℝ] FiniteLp G F p :=
  (finiteLpPointwiseLinear (G := G) (p := p) A).mkContinuous ‖A‖
    (fun f => norm_finiteLpPointwiseLinear_le (G := G) hp A f)

@[simp] theorem finiteLpPointwise_apply (hp : 0 < p.toReal) (A : E →L[ℝ] F)
    (f : FiniteLp G E p) (g : G) : finiteLpPointwise hp A f g = A (f g) := rfl

theorem norm_finiteLpPointwise_le (hp : 0 < p.toReal) (A : E →L[ℝ] F) :
    ‖finiteLpPointwise (G := G) hp A‖ ≤ ‖A‖ :=
  LinearMap.mkContinuous_norm_le (finiteLpPointwiseLinear (G := G) (p := p) A) (norm_nonneg _)
    (fun f => norm_finiteLpPointwiseLinear_le (G := G) hp A f)
end

section Real
variable {G : Type*} [Fintype G] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 0 < p.toReal)

abbrev finiteLpOfReal : FiniteLp G ℝ p →L[ℝ] FiniteLp G ℂ p :=
  finiteLpPointwise hp Complex.ofRealCLM

abbrev finiteLpRe : FiniteLp G ℂ p →L[ℝ] FiniteLp G ℝ p :=
  finiteLpPointwise hp Complex.reCLM

theorem finiteLpOfReal_injective : Function.Injective (finiteLpOfReal (G := G) hp) := by
  intro f g h
  apply lp.ext
  funext j
  exact Complex.ofReal_injective (congrArg (fun y : FiniteLp G ℂ p => y j) h)

theorem norm_finiteLpOfReal (f : FiniteLp G ℝ p) : ‖finiteLpOfReal hp f‖ = ‖f‖ := by
  rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp f]
  simp only [finiteLpPointwise_apply, Complex.ofRealCLM_apply, Complex.norm_real, Real.norm_eq_abs]

def FiniteLpPreservesReal (T : FiniteLp G ℂ p →L[ℂ] FiniteLp G ℂ p) : Prop :=
  ∀ (f : FiniteLp G ℝ p) (j : G), conj (T (finiteLpOfReal hp f) j) = T (finiteLpOfReal hp f) j

def finiteLpRestrictReal (T : FiniteLp G ℂ p →L[ℂ] FiniteLp G ℂ p) :
    FiniteLp G ℝ p →L[ℝ] FiniteLp G ℝ p :=
  (finiteLpRe hp).comp ((T.restrictScalars ℝ).comp (finiteLpOfReal hp))

theorem finiteLpOfReal_restrictReal {T : FiniteLp G ℂ p →L[ℂ] FiniteLp G ℂ p}
    (hT : FiniteLpPreservesReal hp T) (f : FiniteLp G ℝ p) :
    finiteLpOfReal hp (finiteLpRestrictReal hp T f) = T (finiteLpOfReal hp f) := by
  apply lp.ext
  funext j
  exact Complex.conj_eq_iff_re.mp (hT f j)

theorem norm_finiteLpRestrictReal_le {T : FiniteLp G ℂ p →L[ℂ] FiniteLp G ℂ p}
    (hT : FiniteLpPreservesReal hp T) : ‖finiteLpRestrictReal hp T‖ ≤ ‖T‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f => ?_
  rw [← norm_finiteLpOfReal hp (finiteLpRestrictReal hp T f), finiteLpOfReal_restrictReal hp hT,
    ← norm_finiteLpOfReal hp f]
  exact T.le_opNorm _

theorem FiniteLpPreservesReal.one : FiniteLpPreservesReal hp
    (1 : FiniteLp G ℂ p →L[ℂ] FiniteLp G ℂ p) := by
  intro f j
  exact Complex.conj_ofReal _

theorem FiniteLpPreservesReal.mul {T S : FiniteLp G ℂ p →L[ℂ] FiniteLp G ℂ p}
    (hT : FiniteLpPreservesReal hp T) (hS : FiniteLpPreservesReal hp S) :
    FiniteLpPreservesReal hp (T * S) := by
  intro f j
  change conj (T (S (finiteLpOfReal hp f)) j) = T (S (finiteLpOfReal hp f)) j
  rw [← finiteLpOfReal_restrictReal hp hS]
  exact hT _ _

theorem finiteLpRestrictReal_one :
    finiteLpRestrictReal hp (1 : FiniteLp G ℂ p →L[ℂ] FiniteLp G ℂ p) = 1 := by
  ext f j
  exact Complex.ofReal_re _

theorem finiteLpRestrictReal_mul {T S : FiniteLp G ℂ p →L[ℂ] FiniteLp G ℂ p}
    (hT : FiniteLpPreservesReal hp T) (hS : FiniteLpPreservesReal hp S) :
    finiteLpRestrictReal hp (T * S) = finiteLpRestrictReal hp T * finiteLpRestrictReal hp S := by
  ext1 f
  apply finiteLpOfReal_injective hp
  rw [finiteLpOfReal_restrictReal hp (FiniteLpPreservesReal.mul hp hT hS)]
  change T (S (finiteLpOfReal hp f)) =
    finiteLpOfReal hp (finiteLpRestrictReal hp T (finiteLpRestrictReal hp S f))
  rw [finiteLpOfReal_restrictReal hp hT, finiteLpOfReal_restrictReal hp hS]

theorem FiniteLpPreservesReal.one_add_real_smul (z : ℝ)
    {T : FiniteLp G ℂ p →L[ℂ] FiniteLp G ℂ p} (hT : FiniteLpPreservesReal hp T) :
    FiniteLpPreservesReal hp (1 + (z : ℂ) • T) := by
  intro f j
  change conj ((f j : ℂ) + (z : ℂ) * T (finiteLpOfReal hp f) j) = _
  rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, hT f j]
  rfl

theorem finiteLpRestrictReal_one_add_real_smul (z : ℝ)
    {T : FiniteLp G ℂ p →L[ℂ] FiniteLp G ℂ p} (hT : FiniteLpPreservesReal hp T) :
    finiteLpRestrictReal hp (1 + (z : ℂ) • T) = 1 + z • finiteLpRestrictReal hp T := by
  ext1 f
  apply finiteLpOfReal_injective hp
  rw [finiteLpOfReal_restrictReal hp (FiniteLpPreservesReal.one_add_real_smul hp z hT)]
  change finiteLpOfReal hp f + (z : ℂ) • T (finiteLpOfReal hp f) =
    finiteLpOfReal hp (f + z • finiteLpRestrictReal hp T f)
  rw [map_add, map_smul, finiteLpOfReal_restrictReal hp hT]
  rfl

theorem finiteLpRestrictReal_cycleShift {G : Type*} [Fintype G] [AddGroup G]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 0 < p.toReal) (j : G)
    {T : FiniteLp G ℂ p →L[ℂ] FiniteLp G ℂ p} (hT : FiniteLpPreservesReal hp T)
    (h : Commute (cycleShift hp j).toContinuousLinearMap T) (f : FiniteLp G ℝ p) :
    finiteLpRestrictReal hp T (cycleShift hp j f) = cycleShift hp j (finiteLpRestrictReal hp T f) := by
  apply finiteLpOfReal_injective hp
  have he (g : FiniteLp G ℝ p) :
      finiteLpOfReal hp (cycleShift hp j g) = cycleShift hp j (finiteLpOfReal hp g) := rfl
  rw [finiteLpOfReal_restrictReal hp hT, he, he, finiteLpOfReal_restrictReal hp hT]
  exact (DFunLike.congr_fun h.eq (finiteLpOfReal hp f)).symm

end Real

end ShowcaseProofs.D
