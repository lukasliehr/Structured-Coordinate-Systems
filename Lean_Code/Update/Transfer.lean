module

public import Lean_Code.Update.Family
public import Lean_Code.ShowcaseProofs.Basic

@[expose] public section

/-! B2, B3, H3. The error is measured against synthesis. All estimates are also
valid for blocks with one column, and at zero coefficient vectors. -/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace SCSUpdate
variable {p : ℝ≥0∞} [Fact (1 ≤ p)]
namespace Block
variable {F : Block p} {v v' h h' : L ℝ p} {e d η C : ℝ}

theorem Error.mono (hE : F.Error v h e) (hη : e ≤ η) : F.Error v h η :=
  fun c => (hE c).trans (mul_le_mul_of_nonneg_right hη (norm_nonneg _))

theorem Error.retarget (hE : F.Error v h e) (hF : F.FunctionalNorm d)
    (hC : d ≤ C) (h' : L ℝ p) : F.Error v h' (e + C * ‖h-h'‖) := by
  intro c
  let z := ∑ i, c i • translateClass (F.a i) (‖v‖⁻¹ • v)
  have he : |F.ell c| ≤ C * ‖F.synth c‖ :=
    (hF.1 c).trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _))
  calc
    _ ≤ ‖z - (F.synth c + F.ell c • h)‖ +
        ‖(F.synth c + F.ell c • h) - (F.synth c + F.ell c • h')‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ e * ‖F.synth c‖ + C * ‖F.synth c‖ * ‖h-h'‖ := by
      rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs]
      exact add_le_add (hE c) (mul_le_mul_of_nonneg_right he (norm_nonneg _))
    _ = _ := by ring

theorem Error.change_generator (hE : F.Error v h e) (hB : F.Coordinates C)
    (v' : L ℝ p) : F.Error v' h (e + C * ‖‖v'‖⁻¹ • v' - ‖v‖⁻¹ • v‖) := by
  intro c
  let u := ‖v‖⁻¹ • v
  let u' := ‖v'‖⁻¹ • v'
  let z := ∑ i, c i • translateClass (F.a i) u
  let z' := ∑ i, c i • translateClass (F.a i) u'
  have hz : ‖z'-z‖ ≤ C * ‖F.synth c‖ * ‖u'-u‖ := by
    unfold z' z
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hterm (i : Fin F.n) :
        ‖c i • translateClass (F.a i) u' - c i • translateClass (F.a i) u‖ = |c i| * ‖u'-u‖ := by
      rw [← smul_sub, norm_smul, Real.norm_eq_abs]
      change _ * ‖ShowcaseProofs.translate (F.a i) u' - ShowcaseProofs.translate (F.a i) u‖ = _
      rw [← ShowcaseProofs.translate_sub, ShowcaseProofs.norm_translate]
    simp_rw [hterm]
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hB c) (norm_nonneg _)
  calc
    _ ≤ ‖z'-z‖ + ‖z - (F.synth c + F.ell c • h)‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ C * ‖F.synth c‖ * ‖u'-u‖ + e * ‖F.synth c‖ := add_le_add hz (hE c)
    _ = _ := by unfold u' u; ring

/-- Turn a bounded decoder on the line into the shell projection contract. -/
theorem complemented_of_decoder (D : L ℝ p →ₗ[ℝ] (Fin F.n → ℝ))
    (inverse : ∀ c, D (F.synth c) = c) (bound : ∀ x, ‖F.synth (D x)‖ ≤ C * ‖x‖)
    (hC : 0 ≤ C) : F.Complemented C := by
  let P : L ℝ p →ₗ[ℝ] L ℝ p :=
    { toFun := fun x => F.synth (D x)
      map_add' := by
        intro x y
        simp only [synth, map_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        simp only [synth, map_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul,
          mul_smul, Finset.smul_sum] }
  refine ⟨P.mkContinuous C bound, LinearMap.mkContinuous_norm_le P hC bound, ?_, ?_⟩
  · intro i
    have hy : F.synth (Pi.single i (1 : ℝ)) = F.y i := by
      simp [synth, Pi.single_apply, ite_smul]
    change F.synth (D (F.y i)) = F.y i
    rw [← hy, inverse]
  · intro x
    exact (Submodule.mem_span_range_iff_exists_fun ℝ).mpr ⟨D x, rfl⟩
end Block

/-- The selected tests need only approximate a requested unit target.
The same constant must work for all radii, targets and precisions. -/
def ApproxSupply (v : L ℝ p) (S : Set ℝ) (C : ℝ) (pos : Bool) : Prop :=
  ∀ R : ℕ, 0 < R → ∀ h, Target (p := p) R h → (pos = true → ∀ᵐ x, 0 ≤ h x) →
    ∀ η : ℝ, 0 < η → ∃ (h₀ : L ℝ p) (F : Block p) (e : ℝ),
      F.Family v h₀ R S C e ∧ (pos = true → F.PositiveStep) ∧ e + C * ‖h₀-h‖ < η

theorem supply_of_approx {v : L ℝ p} {S : Set ℝ} {C : ℝ} {pos : Bool}
    (H : ApproxSupply v S C pos) : Supply v S C pos := by
  intro R hR h hT hpos η hη
  obtain ⟨h₀, F, e, ⟨geom, cuts, comp, err, d, hd, norm⟩, step, small⟩ :=
    H R hR h hT hpos η hη
  exact ⟨F, ⟨geom, cuts, comp, (err.retarget norm hd.2 h).mono small.le, d, hd, norm⟩, step⟩

theorem hilbert_retarget {F : Block 2} {v h : L ℝ 2} {R : ℕ} {c δ e η : ℝ}
    (hF : F.HilbertFamily v h R c δ e) (h' : L ℝ 2) (small : e + (4*c) * ‖h-h'‖ ≤ η) :
    F.HilbertFamily v h' R c δ η := by
  obtain ⟨geom, cut, err, d, hd, norm⟩ := hF
  exact ⟨geom, cut, (err.retarget norm hd.2.le h').mono small, d, hd, norm⟩

end SCSUpdate
