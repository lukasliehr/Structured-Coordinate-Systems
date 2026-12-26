module

public import Lean_Code.ShowcaseProofs.D.FiniteGridEncoding
public import Lean_Code.ShowcaseProofs.D.FiniteGridPartitionProduct

@[expose] public section

/-! Cut off the periodic symbol and compensate for the Fourier transform of the encoding bump. -/

noncomputable section
open Set Filter
open scoped FourierTransform SchwartzMap ComplexConjugate Topology

namespace ShowcaseProofs.D

def finiteGridCompensator {k : ℕ} [NeZero k] (x : BandEuclidean k) : ℂ :=
  (finiteGridPartitionProduct x : ℂ) / (Complex.normSq ((𝓕 (finiteGridBumpSchwartz k)) x) : ℂ)

theorem finiteGridFourier_nonzero {k : ℕ} [NeZero k] {x : BandEuclidean k}
    (hx : ∀ i, |x i| ≤ 3 / 4) : (𝓕 (finiteGridBumpSchwartz k)) x ≠ 0 := by
  rw [SchwartzMap.fourier_coe]
  exact norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans
    (norm_finiteGridBump_fourier_gt_half hx))

theorem finiteGridCompensator_hasCompactSupport (k : ℕ) [NeZero k] :
    HasCompactSupport (finiteGridCompensator (k := k)) := by
  apply HasCompactSupport.of_support_subset_isCompact (finiteGridPartitionProduct_hasCompactSupport k)
  intro x hx
  apply subset_closure
  intro h
  exact hx (by simp [finiteGridCompensator, h])

theorem finiteGridCompensator_smooth (k : ℕ) [NeZero k] :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (finiteGridCompensator (k := k)) := by
  let F := 𝓕 (finiteGridBumpSchwartz k)
  have hf := F.smooth'
  have hn : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => Complex.normSq (F x)) := by
    have hr := Complex.reCLM.contDiff.comp hf
    have hi := Complex.imCLM.contDiff.comp hf
    exact (hr.mul hr).add (hi.mul hi)
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : ∀ i, |x i| ≤ (3 : ℝ) / 4
  · have hd : Complex.normSq (F x) ≠ 0 :=
      mt Complex.normSq_eq_zero.mp (finiteGridFourier_nonzero hx)
    have hdiv := (finiteGridPartitionProduct_smooth k).contDiffAt.div hn.contDiffAt hd
    have he : finiteGridCompensator (k := k) =
        Complex.ofRealCLM ∘ (fun y => finiteGridPartitionProduct y / Complex.normSq (F y)) := by
      funext y
      exact (Complex.ofReal_div _ _).symm
    rw [he]
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp x hdiv
  · push Not at hx
    obtain ⟨i, hi⟩ := hx
    have ho : IsOpen {y : BandEuclidean k | (2 : ℝ) / 3 < |y i|} :=
      isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.abs
    have he : (fun _ : BandEuclidean k => (0 : ℂ)) =ᶠ[𝓝 x] finiteGridCompensator := by
      filter_upwards [ho.mem_nhds (show (2 : ℝ) / 3 < |x i| by linarith)] with y hy
      have hy' : (2 : ℝ) / 3 < |y i| := hy
      simp [finiteGridCompensator, finiteGridPartitionProduct_zero i hy'.le]
    exact contDiffAt_const.congr_of_eventuallyEq he.symm

def finiteGridCompensatorSchwartz (k : ℕ) [NeZero k] : 𝓢(BandEuclidean k, ℂ) :=
  (finiteGridCompensator_hasCompactSupport k).toSchwartzMap (finiteGridCompensator_smooth k)

def finiteGridSymbol {k : ℕ} [NeZero k] (m : BandEuclidean k → ℂ)
    (hm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) m) : 𝓢(BandEuclidean k, ℂ) :=
  (show HasCompactSupport (fun x => m x * finiteGridCompensator x) from
    (finiteGridCompensator_hasCompactSupport k).mul_left).toSchwartzMap
      (hm.mul (finiteGridCompensator_smooth k))

theorem finiteGridSymbol_cancel {k : ℕ} [NeZero k] (m : BandEuclidean k → ℂ)
    (hm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) m) (x : BandEuclidean k) :
    finiteGridSymbol m hm x * ((𝓕 (finiteGridBumpSchwartz k)) x *
      conj ((𝓕 (finiteGridBumpSchwartz k)) x)) = m x * (finiteGridPartitionProduct x : ℂ) := by
  let f := (𝓕 (finiteGridBumpSchwartz k)) x
  change (m x * ((finiteGridPartitionProduct x : ℂ) / (Complex.normSq f : ℂ))) *
    (f * conj f) = _
  rw [mul_comm f, ← Complex.normSq_eq_conj_mul_self, mul_assoc]
  by_cases hp : finiteGridPartitionProduct x = 0
  · simp [hp]
  · have hx (i : Fin k) : |x i| ≤ (3 : ℝ) / 4 := by
      by_contra! hn
      exact hp (finiteGridPartitionProduct_zero i (by linarith))
    have hd : (Complex.normSq f : ℂ) ≠ 0 := by
      exact_mod_cast (mt Complex.normSq_eq_zero.mp (finiteGridFourier_nonzero hx))
    rw [div_mul_cancel₀ _ hd]

end ShowcaseProofs.D
