module

public import Lean_Code.ShowcaseProofs.D.CyclicBoundaryFormula
public import Lean_Code.ShowcaseProofs.D.CyclicBoundarySum

@[expose] public section

/-! Absolute convergence permits regrouping by a periodized column. -/

noncomputable section

open Finset
open scoped ENNReal

namespace ShowcaseProofs.D

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {N : ℕ} [NeZero N]

private theorem summable_cyclicBoundary_pairs {q θ : ℝ} (hpq : p.toReal.HolderConjugate q)
    (hθ : 0 < θ) (hθp : θ < 1 / p.toReal) (b : ℤ) (v : FiniteLp (ZMod N) ℝ p) (x : ZMod N) :
    Summable (fun my : ℕ × ZMod N =>
      ‖∑ t ∈ range (my.1 + 1), cyclicBoundaryEntry θ b my.1 t x my.2 * v my.2‖) := by
  obtain ⟨C, hC, hbound⟩ := cyclicBoundaryAbs_bound hpq hθ hθp
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  let w (m : ℕ) := ((m : ℝ) + 1) * Real.exp (1 - (m : ℝ))
  let F (my : ℕ × ZMod N) := C * w my.1 * ‖v‖
  have hF : 0 ≤ F := fun my => by dsimp [F, w]; positivity
  have hsumF : Summable F := by
    apply (summable_prod_of_nonneg hF).mpr
    constructor
    · exact fun _ => (hasSum_fintype _).summable
    · simp only [F, tsum_fintype, sum_const, nsmul_eq_mul]
      exact ((summable_wraparound_weights.mul_left C).mul_right ‖v‖).mul_left _
  refine hsumF.of_nonneg_of_le (fun _ => norm_nonneg _) fun ⟨m, y⟩ => ?_
  have hterm (t : ℕ) : ‖cyclicBoundaryEntry θ b m t x y * v y‖ ≤
      C * Real.exp (1 - (m : ℝ)) * ‖v‖ := by
    have he := lp.norm_apply_le_norm hp0 (cyclicBoundaryAbs θ b m t v) x
    change ‖∑ z, |cyclicBoundaryEntry θ b m t x z * v z|‖ ≤ _ at he
    have hnn : 0 ≤ ∑ z, |cyclicBoundaryEntry θ b m t x z * v z| :=
      sum_nonneg fun _ _ => abs_nonneg _
    rw [Real.norm_of_nonneg hnn] at he
    rw [Real.norm_eq_abs]
    exact (single_le_sum (fun z _ => abs_nonneg (cyclicBoundaryEntry θ b m t x z * v z))
      (mem_univ y)).trans (he.trans (hbound N b m t v))
  calc
    _ ≤ ∑ t ∈ range (m + 1), ‖cyclicBoundaryEntry θ b m t x y * v y‖ := norm_sum_le _ _
    _ ≤ ∑ _t ∈ range (m + 1), C * Real.exp (1 - (m : ℝ)) * ‖v‖ :=
      sum_le_sum fun t _ => hterm t
    _ = F (m, y) := by
      simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, F, w]
      ring

set_option maxHeartbeats 650000 in
/-- Evaluating the boundary sum at a row produces the sum of the
boundary terms in order of total shift. -/
theorem hasSum_cyclicBoundary_byShift {q θ : ℝ} (hpq : p.toReal.HolderConjugate q)
    (hθ : 0 < θ) (hθp : θ < 1 / p.toReal) (b : ℤ) (v : FiniteLp (ZMod N) ℝ p) (x : ZMod N) :
    let F (n : ℕ) :=
      let ym := (cycleShiftIndex x).symm n
      ∑ t ∈ range (ym.val.2 + 1), cyclicBoundaryEntry θ b ym.val.2 t x ym.val.1 * v ym.val.1
    HasSum F ((∑' m, ∑ t ∈ range (m + 1), cyclicBoundaryApply θ b m t v) x) := by
  let F (my : ℕ × ZMod N) :=
    ∑ t ∈ range (my.1 + 1), cyclicBoundaryEntry θ b my.1 t x my.2 * v my.2
  let G (ym : ZMod N × ℕ) := F ym.swap
  let S : Set (ZMod N × ℕ) := {ym | cycleCopy ym.1 ym.2 ≤ cycleRep x}
  have hnormF : Summable (fun my => ‖F my‖) :=
    summable_cyclicBoundary_pairs hpq hθ hθp b v x
  have hF : Summable F := hnormF.of_norm
  have hG : Summable G := hF.prod_symm
  have hG₀ : Function.support G ⊆ S := by
    intro ym hy
    by_contra h
    apply hy
    have hn : cycleRep x < cycleCopy ym.1 ym.2 := lt_of_not_ge h
    change (∑ t ∈ range (ym.2 + 1), cyclicBoundaryEntry θ b ym.2 t x ym.1 * v ym.1) = 0
    refine sum_eq_zero fun t _ => ?_
    have he : cyclicBoundaryEntry θ b ym.2 t x ym.1 = 0 := by
      unfold cyclicBoundaryEntry
      apply ite_eq_right
      change ¬ (cycleCopy ym.1 ym.2 ≤ _ ∧ _ < cycleRep x)
      intro ⟨h₁, h₂⟩
      exact (not_lt_of_ge hn.le) (h₁.trans_lt h₂)
    simp [he]
  let e : S ≃ ℕ := cycleShiftIndex x
  let Gsub (ym : S) : ℝ := G ym.val
  have hsub : Summable Gsub := hG.subtype (fun ym => ym ∈ S)
  have hbyShift : Summable (Gsub ∘ e.symm) :=
    (Equiv.summable_iff (f := Gsub) e.symm).mpr hsub
  obtain ⟨C, hC, hseries⟩ := cyclicBoundarySeries_bound hpq hθ hθp
  have hvec := (hseries N b v).1.of_norm
  let E : FiniteLp (ZMod N) ℝ p →L[ℝ] ℝ := lp.evalCLM ℝ (fun _ : ZMod N => ℝ) p x
  have hmap := E.map_tsum hvec
  change HasSum (Gsub ∘ e.symm) _
  convert hbyShift.hasSum using 1
  calc
    _ = ∑' m, ∑ y, F (m, y) := by
      change E (∑' m, ∑ t ∈ range (m + 1), cyclicBoundaryApply θ b m t v) = _
      rw [hmap]
      apply tsum_congr
      intro m
      rw [map_sum]
      change (∑ t ∈ range (m + 1), ∑ y, cyclicBoundaryEntry θ b m t x y * v y) =
        ∑ y, ∑ t ∈ range (m + 1), cyclicBoundaryEntry θ b m t x y * v y
      rw [sum_comm]
    _ = ∑' my : ℕ × ZMod N, F my := by rw [hF.tsum_prod]; simp only [tsum_fintype]
    _ = ∑' ym : ZMod N × ℕ, G ym := ((Equiv.prodComm (ZMod N) ℕ).tsum_eq F).symm
    _ = ∑' ym : S, G ym := (tsum_subtype_eq_of_support_subset hG₀).symm
    _ = _ := (e.symm.tsum_eq Gsub).symm

end ShowcaseProofs.D
