module

public import Lean_Code.ShowcaseProofs.D.StageData

@[expose] public section

/-! Equal-weight signed approximation (Showcase-D, d:signed). -/

noncomputable section

open Filter MeasureTheory Finset
open scoped ENNReal Topology

namespace ShowcaseProofs.D

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Round a finite translate synthesis and replace integral coefficients by
repeated shifts. Repetitions are retained because the stage records their signs. -/
theorem roundTranslateSynthesis (v h : RealLp p) (hv : ‖v‖ ≤ 2) (hh : ‖h‖ = 1)
    {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ < 1) {m : ℕ}
    (a ν : Fin m → ℝ) (ha : ‖h - ∑ i, a i • translate (ν i) v‖ ≤ δ / 2) :
    ∃ (d : ℕ) (α : ℝ) (σ τ : Fin d → ℝ),
      0 < d ∧ 0 < α ∧ (∀ i, σ i = 1 ∨ σ i = -1) ∧
        ‖h - α • ∑ i, σ i • translate (τ i) v‖ ≤ δ := by
  classical
  let α := δ / (4 * ((m : ℝ) + 1))
  have hα : 0 < α := by dsimp [α]; positivity
  let s (i : Fin m) : ℝ := if 0 ≤ a i then 1 else -1
  let r (i : Fin m) : ℕ := ⌊|a i| / α⌋₊
  have hs (i : Fin m) : s i = 1 ∨ s i = -1 := by
    dsimp [s]
    split <;> simp_all
  have hsabs (i : Fin m) : s i * |a i| = a i := by
    dsimp [s]
    split
    · simp [abs_of_nonneg ‹0 ≤ a i›]
    · rw [abs_of_neg (lt_of_not_ge ‹¬ 0 ≤ a i›)]
      ring
  have hr (i : Fin m) : |a i - α * s i * (r i : ℝ)| ≤ α := by
    have h₁ := (le_div_iff₀ hα).mp (Nat.floor_le (div_nonneg (abs_nonneg (a i)) hα.le))
    have h₂ := (div_lt_iff₀ hα).mp (Nat.lt_floor_add_one (|a i| / α))
    change (r i : ℝ) * α ≤ |a i| at h₁
    change |a i| < ((r i : ℝ) + 1) * α at h₂
    have he : a i - α * s i * (r i : ℝ) = s i * (|a i| - (r i : ℝ) * α) := by
      calc
        _ = s i * |a i| - α * s i * (r i : ℝ) := by rw [hsabs]
        _ = _ := by ring
    rw [he, abs_mul, abs_of_nonneg (sub_nonneg.mpr h₁)]
    have habs : |s i| = 1 := by rcases hs i with he | he <;> simp [he]
    rw [habs, one_mul]
    linarith
  let R := Σ i : Fin m, Fin (r i)
  let d := Fintype.card R
  let e : Fin d ≃ R := (Fintype.equivFin R).symm
  let σ (i : Fin d) := s (e i).1
  let τ (i : Fin d) := ν (e i).1
  have hrep : α • (∑ i : Fin d, σ i • translate (τ i) v) =
      ∑ i : Fin m, (α * s i * (r i : ℝ)) • translate (ν i) v := by
    have he := e.sum_comp (fun j : R => s j.1 • translate (ν j.1) v)
    change α • (∑ i : Fin d, s (e i).1 • translate (ν (e i).1) v) = _
    rw [he, Fintype.sum_sigma, smul_sum]
    apply sum_congr rfl
    intro i _
    simp only [sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1
    ring
  have hdiff :
      ‖(∑ i, a i • translate (ν i) v) - α • (∑ i : Fin d, σ i • translate (τ i) v)‖ ≤ δ / 2 := by
    rw [hrep, ← sum_sub_distrib]
    calc
      _ ≤ ∑ i : Fin m, ‖a i • translate (ν i) v -
        (α * s i * (r i : ℝ)) • translate (ν i) v‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin m, 2 * α := by
        apply sum_le_sum
        intro i _
        rw [← sub_smul, norm_smul, Real.norm_eq_abs, norm_translate]
        calc
          _ ≤ α * 2 := mul_le_mul (hr i) hv (norm_nonneg _) hα.le
          _ = _ := by ring
      _ ≤ _ := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        dsimp [α]
        have hm : 0 < (m : ℝ) + 1 := by positivity
        field_simp
        linarith
  have hfinal : ‖h - α • (∑ i : Fin d, σ i • translate (τ i) v)‖ ≤ δ := by
    have ht := norm_sub_le (h - ∑ i, a i • translate (ν i) v)
      (α • (∑ i : Fin d, σ i • translate (τ i) v) - ∑ i, a i • translate (ν i) v)
    rw [sub_sub_sub_cancel_right, norm_sub_rev (α • _)] at ht
    linarith
  have hd : 0 < d := by
    by_contra! hd
    have hz : d = 0 := Nat.eq_zero_of_le_zero hd
    haveI : IsEmpty (Fin d) := by rw [hz]; infer_instance
    simp [hh] at hfinal
    linarith
  exact ⟨d, α, σ, τ, hd, hα, fun i => hs (e i).1, hfinal⟩

/-- Once cyclicity supplies a dense span, the manuscript's signed approximation follows. -/
theorem signedApproximation_of_dense {v h : RealLp p}
    (hv : ‖v‖ ≤ 2) (hh : ‖h‖ = 1)
    (hd : Dense (↑(Submodule.span ℝ (Set.range (fun a : ℝ => translate a v))) : Set (RealLp p)))
    {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ < 1) :
    ∃ (d : ℕ) (α : ℝ) (σ τ : Fin d → ℝ), 0 < d ∧ 0 < α ∧
      (∀ i, σ i = 1 ∨ σ i = -1) ∧ ‖h - α • ∑ i, σ i • translate (τ i) v‖ ≤ δ := by
  classical
  obtain ⟨f, hf, hdist⟩ := Metric.mem_closure_iff.mp (hd h) (δ / 2) (by positivity)
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hf
  let e := (Fintype.equivFin c.support).symm
  have he : (∑ i : Fin (Fintype.card c.support), c (e i).val • translate (e i).val v) = f := by
    rw [← hc, Finsupp.sum]
    calc
      _ = ∑ a : c.support, c a.val • translate a.val v :=
        e.sum_comp (fun a : c.support => c a.val • translate a.val v)
      _ = _ := Finset.sum_coe_sort c.support (fun a => c a • translate a v)
  have hfin : ‖h - ∑ i : Fin (Fintype.card c.support), c (e i).val • translate (e i).val v‖ ≤ δ / 2 := by
    rw [he, ← dist_eq_norm]
    exact hdist.le
  exact roundTranslateSynthesis v h hv hh hδ hδ₁ _ _ hfin

end ShowcaseProofs.D
