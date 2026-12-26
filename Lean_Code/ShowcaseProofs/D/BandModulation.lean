module

public import Lean_Code.ShowcaseProofs.D.BandInverseFourier
public import Lean_Code.ShowcaseProofs.D.CyclicSymbolSize
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

/-! Uniform bounds on the first three derivatives of the modulated band. -/

noncomputable section
open MeasureTheory Set Finset
open scoped FourierTransform

namespace ShowcaseProofs.D

def bandModulation (d : ℝ) (ψ : ℝ → ℂ) (u : ℝ) : ℂ :=
  ψ u * Complex.exp ((d : ℂ) * Complex.I * (u : ℂ))

theorem contDiff_bandModulation (d : ℝ) {ψ : ℝ → ℂ} (j : ℕ)
    (hψ : ContDiff ℝ j ψ) : ContDiff ℝ j (bandModulation d ψ) := by
  have hcast : ContDiff ℝ j (fun u : ℝ => (u : ℂ)) := Complex.ofRealCLM.contDiff
  exact hψ.mul ((contDiff_const.mul hcast).cexp)

theorem tsupport_bandModulation_subset (d : ℝ) (ψ : ℝ → ℂ) :
    tsupport (bandModulation d ψ) ⊆ tsupport ψ := by
  apply closure_minimal _ isClosed_closure
  intro x hx
  apply subset_closure
  exact fun h => hx (by simp [bandModulation, h])

theorem hasCompactSupport_bandModulation (d : ℝ) {ψ : ℝ → ℂ} (hψ : HasCompactSupport ψ) :
    HasCompactSupport (bandModulation d ψ) :=
  hψ.mono' (subset_closure.trans (tsupport_bandModulation_subset d ψ))

theorem integral_norm_iteratedDeriv_bandModulation_le {ψ : ℝ → ℂ} (hψ : HasCompactSupport ψ)
    (hdiff : ∀ j : ℕ, ContDiff ℝ j ψ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℝ) (j : ℕ), j ≤ 3 →
      (∫ u, ‖iteratedDeriv j (bandModulation d ψ) u‖) ≤ C * (1 + |d|) ^ (3 : ℕ) := by
  have ht (i : ℕ) : tsupport (iteratedDeriv i ψ) ⊆ tsupport ψ := by
    induction i with
    | zero => rw [iteratedDeriv_zero]
    | succ i hi => rw [iteratedDeriv_succ]; exact tsupport_deriv_subset.trans hi
  have hc (i : ℕ) : HasCompactSupport (iteratedDeriv i ψ) :=
    hψ.mono' (subset_closure.trans (ht i))
  choose B hB using fun i => (hc i).exists_bound_of_continuous
    ((contDiff_nat_iff_iteratedDeriv.mp (hdiff i)).1 i le_rfl)
  have hB₀ (i : ℕ) : 0 ≤ B i := (norm_nonneg _).trans (hB i 0)
  let D (j : ℕ) := ∑ i ∈ range (j + 1), (j.choose i : ℝ) * B i
  have hD₀ (j : ℕ) : 0 ≤ D j := sum_nonneg fun i _ => by positivity [hB₀ i]
  let M := ∑ j ∈ range 4, D j
  have hM₀ : 0 ≤ M := sum_nonneg fun j _ => hD₀ j
  refine ⟨volume.real (tsupport ψ) * M, mul_nonneg measureReal_nonneg hM₀, ?_⟩
  intro d j hj
  let e := fun u : ℝ => Complex.exp ((d : ℂ) * Complex.I * (u : ℂ))
  have he : ContDiff ℝ j e := by
    have hcast : ContDiff ℝ j (fun u : ℝ => (u : ℂ)) := Complex.ofRealCLM.contDiff
    exact (contDiff_const.mul hcast).cexp
  have hE (i : ℕ) (u : ℝ) : ‖iteratedDeriv i e u‖ = |d| ^ i := by
    dsimp only [e]
    rw [iteratedDeriv_complex_exp_mul_real, norm_mul, norm_pow, norm_mul, Complex.norm_real,
      Complex.norm_I, mul_one, Real.norm_eq_abs,
      show (d : ℂ) * Complex.I * (u : ℂ) = ((d * u : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hder (u : ℝ) : ‖iteratedDeriv j (bandModulation d ψ) u‖ ≤ M * (1 + |d|) ^ (3 : ℕ) := by
    change ‖iteratedDeriv j (fun u => ψ u * e u) u‖ ≤ _
    rw [iteratedDeriv_fun_mul (hdiff j).contDiffAt he.contDiffAt]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ i ∈ range (j + 1), ((j.choose i : ℝ) * B i) * (1 + |d|) ^ (3 : ℕ) := by
        apply sum_le_sum
        intro i _
        rw [norm_mul, norm_mul, Complex.norm_natCast, hE]
        refine mul_le_mul (mul_le_mul_of_nonneg_left (hB i u) (by positivity)) ?_
          (by positivity) (by positivity [hB₀ i])
        exact (pow_le_pow_left₀ (abs_nonneg _) (by linarith) _).trans
          (pow_le_pow_right₀ (by linarith [abs_nonneg d]) ((Nat.sub_le _ _).trans hj))
      _ = D j * (1 + |d|) ^ (3 : ℕ) := by rw [← sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (single_le_sum (fun i _ => hD₀ i) (mem_range.mpr (by omega))) (by positivity)
  have hts (i : ℕ) : tsupport (iteratedDeriv i (bandModulation d ψ)) ⊆ tsupport ψ := by
    induction i with
    | zero => simpa only [iteratedDeriv_zero] using tsupport_bandModulation_subset d ψ
    | succ i hi => rw [iteratedDeriv_succ]; exact tsupport_deriv_subset.trans hi
  have hres : (∫ u in tsupport ψ, ‖iteratedDeriv j (bandModulation d ψ) u‖) =
      ∫ u, ‖iteratedDeriv j (bandModulation d ψ) u‖ := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro u hu
    rw [norm_eq_zero]
    exact image_eq_zero_of_notMem_tsupport (fun h => hu (hts j h))
  have hi := integrable_iteratedDeriv_of_compact (hasCompactSupport_bandModulation d hψ)
    (fun i => contDiff_bandModulation d i (hdiff i)) j
  have hvol : volume (tsupport ψ) < ⊤ := hψ.measure_lt_top
  rw [← hres]
  calc
    _ ≤ ∫ _ in tsupport ψ, M * (1 + |d|) ^ (3 : ℕ) := by
      apply setIntegral_mono_on hi.norm.integrableOn
        (integrableOn_const hvol.ne) isClosed_closure.measurableSet
      exact fun u _ => hder u
    _ = _ := by rw [setIntegral_const, smul_eq_mul, mul_assoc]

end ShowcaseProofs.D
