module

public import Lean_Code.Update.UpdateTargets
public import Lean_Code.Basis.Criterion
public import Lean_Code.ShowcaseProofs.Basic
public import Lean_Code.PositiveBiorthogonal.Basic

@[expose] public section

/-! Equivalences and non-vacuity checks for the public language. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology ComplexOrder
namespace SCSUpdate
variable {𝕜 : Type} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

theorem Shifts.memLp {b : B 𝕜 p} {g : ℝ → 𝕜} {a : ℕ → ℝ} (h : Shifts b g a) :
    MemLp g p volume := by
  have t := (Lp.memLp (b 0)).ae_eq (h 0)
  simpa only [Function.comp_def, add_sub_cancel_right] using
    t.comp_measurePreserving (measurePreserving_add_right volume (a 0))

theorem Shifts.congr {b : B 𝕜 p} {g g' : ℝ → 𝕜} {a : ℕ → ℝ}
    (h : Shifts b g a) (e : g =ᵐ[volume] g') : Shifts b g' a := by
  intro n
  exact (h n).trans ((measurePreserving_sub_right volume (a n)).quasiMeasurePreserving.ae_eq_comp e)

theorem spectrum_congr {f g : ℝ → ℂ} (e : f =ᵐ[volume] g) : Spectrum f = Spectrum g := by
  ext r
  constructor
  · rintro ⟨h, a, i, b, hb⟩
    exact ⟨h, a, i, b, hb.congr e⟩
  · rintro ⟨h, a, i, b, hb⟩
    exact ⟨h, a, i, b, hb.congr e.symm⟩

theorem spectrum_subset (f : ℝ → ℂ) : Spectrum f ⊆ Integrability f := by
  rintro r ⟨h, a, i, b, hb⟩
  exact ⟨h, hb.memLp⟩

theorem common_measurable_iff (P : Set ℝ) :
    (∃ g : ℝ → ℂ, AEMeasurable g volume ∧ P ⊆ Spectrum g) ↔
    (∃ g : ℝ → ℂ, Measurable g ∧ P ⊆ Spectrum g) := by
  constructor
  · rintro ⟨g, hg, sub⟩
    exact ⟨hg.mk g, hg.measurable_mk, by rwa [← spectrum_congr hg.ae_eq_mk]⟩
  · rintro ⟨g, hg, sub⟩
    exact ⟨g, hg.aemeasurable, sub⟩

theorem positive_iff (b : B 𝕜 p) :
    Positive b ↔ ∀ n, ∀ᵐ x, 0 ≤ RCLike.re (b n x) ∧ RCLike.im (b n x) = 0 := by
  exact forall_congr' fun n => PositiveBiorthogonal.Basic.positivity_means_real_nonnegative (b n)

theorem conjugate_one_iff (q : ℝ≥0∞) : 1 / (1 : ℝ≥0∞) + 1 / q = 1 ↔ q = ∞ := by
  constructor
  · intro h
    let := PositiveBiorthogonal.Basic.conjugate_instance h
    by_contra hn
    have := (ENNReal.HolderConjugate.lt_top_iff_one_lt q 1).mp (lt_top_iff_ne_top.mpr hn)
    exact lt_irrefl _ this
  · rintro rfl
    simp

theorem K_le_iff (b : B 𝕜 p) (C : ℝ) : K b ≤ C ↔ ∀ n, ‖b.proj n‖ ≤ C :=
  StructuredBases.nnnormProjBound_le_iff b

theorem qg_iff_paper (b : B 𝕜 p) :
    QG b ↔ ∃ Q : ℝ, ∀ (x : L 𝕜 p) (A : Finset ℕ),
      (∀ i ∈ A, ∀ j ∉ A, ‖b.coord j x‖ ≤ ‖b.coord i x‖) →
      ‖∑ i ∈ A, b.coord i x • b i‖ ≤ Q * ‖x‖ := by
  simp only [QG, GeneralSchauderBasis.proj_apply]
  constructor
  · rintro ⟨Q, -, h⟩
    exact ⟨Q, h⟩
  · rintro ⟨Q, h⟩
    exact ⟨max 1 Q, le_max_left _ _, fun x A ha =>
      (h x A ha).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩

/-- Each infimum is taken over a nonempty, bounded-below set of real distances. -/
def distances (a : ℕ → ℝ) (N : ℕ) : Set ℝ :=
  {z | ∃ i ≥ N, ∃ j ≥ N, i ≠ j ∧ z = |a i - a j|}

theorem gaps_iff (a : ℕ → ℝ) :
    Gaps a ↔ Tendsto (fun N => sInf (distances a N)) atTop atTop := by
  constructor
  · intro h
    refine tendsto_atTop.2 fun R => ?_
    obtain ⟨N, hN⟩ := h R
    filter_upwards [eventually_ge_atTop N] with n hn
    apply le_csInf
    · exact ⟨_, n, le_rfl, n+1, Nat.le_succ _, Nat.ne_of_lt (Nat.lt_succ_self _), rfl⟩
    · rintro x ⟨i, hi, j, hj, hij, rfl⟩
      exact (hN i (hn.trans hi) j (hn.trans hj) hij).le
  · intro h R
    obtain ⟨N, hN⟩ := (tendsto_atTop.1 h (R + 1)).exists
    have hl : BddBelow (distances a N) := by
      refine ⟨0, ?_⟩
      rintro x ⟨i, _, j, _, _, rfl⟩
      exact abs_nonneg _
    refine ⟨N, fun i hi j hj hij => ?_⟩
    exact (lt_add_one R).trans_le (hN.trans (csInf_le hl ⟨i, hi, j, hj, hij, rfl⟩))

theorem rationalShifts_iff (a : ℕ → ℝ) :
    RationalShifts a ↔ ∃ r : ℕ → ℚ, ∀ n, a n = (r n : ℝ) := by
  exact Classical.skolem

theorem enumeration_iff (a : ℕ → ℝ) (Λ : Set ℝ) :
    Function.Injective a ∧ Set.range a = Λ ↔ ∃ e : ℕ ≃ ↥Λ, ∀ n, a n = (e n).val := by
  constructor
  · rintro ⟨hinj, rfl⟩
    exact ⟨Equiv.ofInjective a hinj, fun _ => rfl⟩
  · rintro ⟨e, he⟩
    constructor
    · intro i j h
      rw [he, he] at h
      exact e.injective (Subtype.ext h)
    · ext t
      constructor
      · rintro ⟨i, rfl⟩
        rw [he]
        exact (e i).property
      · intro ht
        exact ⟨e.symm ⟨t, ht⟩, by rw [he, Equiv.apply_symm_apply]⟩

theorem powerSum_lt_top {u : ℕ → ℝ} (hu : ∀ i, 0 ≤ u i) (r : ℝ) :
    PowerSum r u < ∞ ↔ Summable (fun i => (u i)^r) := by
  rw [lt_top_iff_ne_top]
  constructor
  · intro h
    simpa only [ENNReal.toReal_ofReal (Real.rpow_nonneg (hu _) _)] using
      ENNReal.summable_toReal (f := fun i => ENNReal.ofReal ((u i)^r)) h
  · exact fun h => h.tsum_ofReal_ne_top

theorem powerSum_eq_top {u : ℕ → ℝ} (hu : ∀ i, 0 ≤ u i) (r : ℝ) :
    PowerSum r u = ∞ ↔ ¬ Summable (fun i => (u i)^r) := by
  rw [← powerSum_lt_top hu, not_lt, top_le_iff]

theorem limsup_ofReal_eq_top (u : ℕ → ℝ) :
    limsup (fun n => ENNReal.ofReal (u n)) atTop = ∞ ↔
      ∀ M : ℝ, ∀ N : ℕ, ∃ n ≥ N, M < u n := by
  rw [limsup_eq_iInf_iSup_of_nat, iInf_eq_top]
  constructor
  · intro h M N
    have ht : ENNReal.ofReal M < ⨆ i ≥ N, ENNReal.ofReal (u i) := by
      rw [h N]
      exact ENNReal.ofReal_lt_top
    obtain ⟨i, hi⟩ := lt_iSup_iff.mp ht
    obtain ⟨hiN, hu⟩ := lt_iSup_iff.mp hi
    exact ⟨i, hiN, lt_of_not_ge (fun hle => hu.not_ge (ENNReal.ofReal_le_ofReal hle))⟩
  · intro h N
    by_contra hn
    obtain ⟨i, hi, hu⟩ := h (⨆ i ≥ N, ENNReal.ofReal (u i)).toReal N
    exact ((ENNReal.lt_ofReal_iff_toReal_lt hn).mpr hu).not_ge
      (le_iSup_of_le i (le_iSup_of_le hi le_rfl))

end SCSUpdate
