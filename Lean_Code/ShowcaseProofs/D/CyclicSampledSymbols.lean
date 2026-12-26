module

public import Lean_Code.ShowcaseProofs.D.CyclicTorusSymbols
public import Lean_Code.ShowcaseProofs.D.FiniteGridCycleMultiplier

@[expose] public section

/-! Identify the sampled cyclic symbols and their conjugation symmetry. -/

noncomputable section
open Finset
open scoped ComplexConjugate

namespace ShowcaseProofs.D

theorem cyclicSymbol_neg (N : ℕ) (v : ℝ) :
    cyclicSymbol N (-v) = conj (cyclicSymbol N v) := by
  simp only [cyclicSymbol, map_sub, map_one, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
    Complex.conj_I, map_neg, mul_neg, Complex.ofReal_neg, neg_mul, neg_neg]

theorem cyclicPhase_neg (N : ℕ) [NeZero N] (θ v : ℝ) :
    cyclicPhase N θ (-v) = conj (cyclicPhase N θ v) := by
  have ha : (cyclicSymbol N v).arg ≠ Real.pi := fun h =>
    (cyclicSymbol_re_pos N v).not_gt ((Complex.arg_eq_pi_iff.mp h).1)
  rw [conj_cyclicPhase]
  simp only [cyclicPhase, cyclicSymbolLog, cyclicSymbol_neg, Complex.log_conj _ ha, Complex.conj_im,
    Complex.ofReal_neg, neg_mul, mul_neg, neg_neg]

theorem cyclicPhase_mul_cpow (N : ℕ) [NeZero N] (θ v : ℝ) :
    cyclicPhase N θ v * cyclicSymbol N v ^ (θ : ℂ) =
      (‖cyclicSymbol N v‖ ^ θ : ℝ) := by
  let ζ := cyclicSymbol N v
  rw [Complex.cpow_def_of_ne_zero (cyclicSymbol_ne_zero N v)]
  unfold cyclicPhase cyclicSymbolLog
  rw [← Complex.exp_add, Real.rpow_def_of_pos (norm_pos_iff.mpr (cyclicSymbol_ne_zero N v)),
    Complex.ofReal_exp]
  congr 1
  push_cast
  have h := Complex.re_add_im (Complex.log ζ)
  rw [← Complex.log_re]
  change -(θ : ℂ) * Complex.I * ((Complex.log ζ).im : ℂ) + Complex.log ζ * (θ : ℂ) =
    (Complex.log ζ).re * (θ : ℂ)
  linear_combination -(θ : ℂ) * h

theorem cyclicSymbol_sample (N : ℕ) [NeZero N] (u : ZMod N) :
    cyclicSymbol N ((u.val : ℝ) / N) =
      1 - (cycleDamping N : ℂ) * ZMod.stdAddChar (-u) := by
  have hu : -u = ((-(u.val : ℤ) : ℤ) : ZMod N) := by
    rw [Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [hu, ZMod.stdAddChar_coe, cyclicSymbol]
  congr 2
  push_cast
  ring

theorem finiteGridTorusMap_surjective (k : ℕ) : Function.Surjective (finiteGridTorusMap (k := k)) := by
  intro t
  refine ⟨WithLp.toLp 2 (fun i => (AddCircle.equivIoc 1 0 (t i)).val), ?_⟩
  funext i
  exact AddCircle.coe_equivIoc

@[simp] theorem finiteGridTorusMap_neg {k : ℕ} (x : BandEuclidean k) :
    finiteGridTorusMap (-x) = -finiteGridTorusMap x := by
  funext i
  exact AddCircle.coe_neg (p := (1 : ℝ)) (x := x i)

theorem cyclicPhaseTorus_neg (N : ℕ) [NeZero N] (θ : ℝ) (t : UnitAddTorus (Fin 1)) :
    cyclicPhaseTorus N θ (-t) = conj (cyclicPhaseTorus N θ t) := by
  obtain ⟨x, rfl⟩ := finiteGridTorusMap_surjective 1 t
  rw [← finiteGridTorusMap_neg, cyclicPhaseTorus_pullback, cyclicPhaseTorus_pullback]
  exact cyclicPhase_neg N θ (x 0)

theorem conjCyclicPhaseTorus_neg (N : ℕ) [NeZero N] (θ : ℝ) (t : UnitAddTorus (Fin 1)) :
    conjCyclicPhaseTorus N θ (-t) = conj (conjCyclicPhaseTorus N θ t) := by
  change conj (cyclicPhaseTorus N θ (-t)) = conj (conj (cyclicPhaseTorus N θ t))
  rw [cyclicPhaseTorus_neg]

theorem cyclicReciprocalTorus_neg (k N : ℕ) [NeZero N] (θ : ℝ) {z : ℝ} (hz : 0 < z)
    (t : UnitAddTorus (Fin k)) :
    cyclicReciprocalTorus k N θ z (-t) = conj (cyclicReciprocalTorus k N θ z t) := by
  obtain ⟨x, rfl⟩ := finiteGridTorusMap_surjective k t
  rw [← finiteGridTorusMap_neg, cyclicReciprocalTorus_pullback k N θ hz,
    cyclicReciprocalTorus_pullback k N θ hz, Complex.conj_ofReal]
  simp [cyclicReciprocal, cyclicSymbol_neg]

end ShowcaseProofs.D
