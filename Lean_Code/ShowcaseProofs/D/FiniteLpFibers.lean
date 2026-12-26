module

public import Lean_Code.ShowcaseProofs.D.CyclicOperator

@[expose] public section

/-! Lift a counting-measure operator to independent finite fibers. -/

noncomputable section
open Finset
open scoped ENNReal

namespace ShowcaseProofs.D

section Finite

variable {G H V 𝕜 : Type*} [Fintype G] [Fintype H] [Fintype V]
  [NontriviallyNormedField 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

def finiteLpFiber (e : G ≃ H × V) (f : FiniteLp G 𝕜 p) (v : V) : FiniteLp H 𝕜 p :=
  ⟨fun h => f (e.symm (h, v)), Memℓp.all _⟩

def finiteLpFiberLiftLinear (e : G ≃ H × V) (T : FiniteLp H 𝕜 p →L[𝕜] FiniteLp H 𝕜 p) :
    FiniteLp G 𝕜 p →ₗ[𝕜] FiniteLp G 𝕜 p where
  toFun f := ⟨fun g => T (finiteLpFiber e f (e g).2) (e g).1, Memℓp.all _⟩
  map_add' f g := by
    apply lp.ext
    funext i
    have hf : finiteLpFiber e (f + g) (e i).2 =
        finiteLpFiber e f (e i).2 + finiteLpFiber e g (e i).2 := rfl
    change T (finiteLpFiber e (f + g) (e i).2) (e i).1 =
      T (finiteLpFiber e f (e i).2) (e i).1 + T (finiteLpFiber e g (e i).2) (e i).1
    rw [hf, map_add]
    rfl
  map_smul' c f := by
    apply lp.ext
    funext i
    have hf : finiteLpFiber e (c • f) (e i).2 = c • finiteLpFiber e f (e i).2 := rfl
    change T (finiteLpFiber e (c • f) (e i).2) (e i).1 = c • T (finiteLpFiber e f (e i).2) (e i).1
    rw [hf, map_smul]
    rfl

private theorem finiteLp_norm_power (hp : 0 < p.toReal) (f : FiniteLp G 𝕜 p) :
    ‖f‖ ^ p.toReal = ∑ g, ‖f g‖ ^ p.toReal := by
  rw [lp.norm_eq_tsum_rpow hp, tsum_fintype,
    ← Real.rpow_mul (sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _),
    one_div, inv_mul_cancel₀ hp.ne', Real.rpow_one]

theorem norm_finiteLpFiberLiftLinear_le (hp : 0 < p.toReal) (e : G ≃ H × V)
    (T : FiniteLp H 𝕜 p →L[𝕜] FiniteLp H 𝕜 p) (f : FiniteLp G 𝕜 p) :
    ‖finiteLpFiberLiftLinear e T f‖ ≤ ‖T‖ * ‖f‖ := by
  apply (Real.rpow_le_rpow_iff (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hp).mp
  rw [Real.mul_rpow (norm_nonneg _) (norm_nonneg _), finiteLp_norm_power hp,
    finiteLp_norm_power hp f]
  have hsum (u : G → ℝ) : (∑ g, u g) = ∑ v : V, ∑ h : H, u (e.symm (h, v)) := by
    calc
      _ = ∑ z : V × H, u (e.symm (z.2, z.1)) :=
        ((e.trans (Equiv.prodComm H V)).symm.sum_comp u).symm
      _ = _ := by rw [← univ_product_univ, sum_product]
  rw [hsum (fun g => ‖finiteLpFiberLiftLinear e T f g‖ ^ p.toReal),
    hsum (fun g => ‖f g‖ ^ p.toReal), mul_sum]
  apply sum_le_sum
  intro v _
  have he (h : H) :
      finiteLpFiberLiftLinear e T f (e.symm (h, v)) = T (finiteLpFiber e f v) h := by
    change T (finiteLpFiber e f (e (e.symm (h, v))).2) (e (e.symm (h, v))).1 = _
    rw [e.apply_symm_apply]
  simp_rw [he]
  rw [← finiteLp_norm_power hp (T (finiteLpFiber e f v))]
  change _ ≤ ‖T‖ ^ p.toReal * (∑ j, ‖finiteLpFiber e f v j‖ ^ p.toReal)
  rw [← finiteLp_norm_power hp (finiteLpFiber e f v), ← Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  exact Real.rpow_le_rpow (norm_nonneg _) (T.le_opNorm _) hp.le

def finiteLpFiberLift (hp : 0 < p.toReal) (e : G ≃ H × V)
    (T : FiniteLp H 𝕜 p →L[𝕜] FiniteLp H 𝕜 p) : FiniteLp G 𝕜 p →L[𝕜] FiniteLp G 𝕜 p :=
  (finiteLpFiberLiftLinear e T).mkContinuous ‖T‖ (norm_finiteLpFiberLiftLinear_le hp e T)

theorem finiteLpFiberLift_norm_le (hp : 0 < p.toReal) (e : G ≃ H × V)
    (T : FiniteLp H 𝕜 p →L[𝕜] FiniteLp H 𝕜 p) :
    ‖finiteLpFiberLift hp e T‖ ≤ ‖T‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _

@[simp] theorem finiteLpFiberLift_apply (hp : 0 < p.toReal) (e : G ≃ H × V)
    (T : FiniteLp H 𝕜 p →L[𝕜] FiniteLp H 𝕜 p) (f : FiniteLp G 𝕜 p) (g : G) :
    finiteLpFiberLift hp e T f g = T (finiteLpFiber e f (e g).2) (e g).1 := rfl

theorem finiteLpFiber_finiteLpFiberLift (hp : 0 < p.toReal) (e : G ≃ H × V)
    (T : FiniteLp H 𝕜 p →L[𝕜] FiniteLp H 𝕜 p) (f : FiniteLp G 𝕜 p) (v : V) :
    finiteLpFiber e (finiteLpFiberLift hp e T f) v = T (finiteLpFiber e f v) := by
  apply lp.ext
  funext h
  change (finiteLpFiberLift hp e T f) (e.symm (h, v)) = _
  rw [finiteLpFiberLift_apply, e.apply_symm_apply]

theorem finiteLpFiberLift_mul (hp : 0 < p.toReal) (e : G ≃ H × V)
    (T S : FiniteLp H 𝕜 p →L[𝕜] FiniteLp H 𝕜 p) :
    finiteLpFiberLift hp e (T * S) = finiteLpFiberLift hp e T * finiteLpFiberLift hp e S := by
  ext f j
  change finiteLpFiberLift hp e (T * S) f j = finiteLpFiberLift hp e T (finiteLpFiberLift hp e S f) j
  rw [finiteLpFiberLift_apply, finiteLpFiberLift_apply, finiteLpFiber_finiteLpFiberLift]
  rfl

end Finite

end ShowcaseProofs.D
