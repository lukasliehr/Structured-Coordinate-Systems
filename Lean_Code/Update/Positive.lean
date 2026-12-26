module

public import Lean_Code.Update.Semantics
public import Lean_Code.Update.Integration

@[expose] public section

/-! Positive-vector and positive-coordinate reductions. All estimates are for individual
cuts. A strict bound for each cut, with no common margin, would not suffice. -/
noncomputable section
open MeasureTheory Filter StructuredBases
open scoped ENNReal Topology ComplexOrder
namespace SCSUpdate
variable {𝕜 : Type} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

def PrefixControl (b : B 𝕜 p) (ε : ℝ) : Prop :=
  ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
    ∀ n : ℕ, 0 < n → ‖b.proj n‖ ≤ 1 + e n ∧ e n ≤ ε/2

theorem PrefixControl.finish {b : B 𝕜 p} {ε : ℝ} (he : 0 < ε) (h : PrefixControl b ε) :
    AM b ∧ K b < 1+ε := by
  obtain ⟨e, lim, cut⟩ := h
  constructor
  · have top : Tendsto (fun n => 1 + e n) atTop (𝓝 1) := by
      simpa using lim.const_add 1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds top
      ((eventually_gt_atTop 0).mono fun _ hn => one_le_norm_proj b hn)
      ((eventually_gt_atTop 0).mono fun n hn => (cut n hn).1)
  · refine lt_of_le_of_lt ((K_le_iff b (1 + ε/2)).mpr ?_) (by linarith)
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [SchauderBasis.proj_zero, norm_zero]; positivity
    · exact (cut n hn).1.trans (by linarith [(cut n hn).2])

/-- P1 and P2. The finite exponent r is on the basis with positive coordinates.
The additional norm basis is only requested when its own exponent is finite. -/
def PairedConstruction : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (r q : ℝ≥0∞) [Fact (1 ≤ r)] [Fact (1 ≤ q)],
    r < ∞ → 1/r + 1/q = 1 → ∀ ε : ℝ, 0 < ε →
    ∃ (b : B 𝕜 r) (γ : ℕ → L 𝕜 q), Represents b γ ∧ (∀ n, ∀ᵐ x, 0 ≤ γ n x) ∧
      PrefixControl b ε ∧
      (q < ∞ → ∃ d : B 𝕜 q, (∀ n, d n = γ n) ∧ ∀ n, ‖d.proj n‖ = ‖b.proj n‖)

def OneConstruction : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (ε : ℝ), 0 < ε →
    ∃ b : B 𝕜 1, Positive b ∧ PrefixControl b ε

theorem positive_biorthogonal_basis_of (H : PairedConstruction) :
    Goal.positive_biorthogonal_basis := by
  intro 𝕜 i p inst hp ε he
  obtain ⟨q, hq⟩ := PositiveBiorthogonal.Basic.conjugate_exists (Fact.out : 1 ≤ p)
  let : Fact (1 ≤ q) := ⟨(PositiveBiorthogonal.Basic.conjugate_range hq).2.1⟩
  obtain ⟨b, γ, hγ, hpos, cut, -⟩ := H 𝕜 p q hp hq ε he
  exact ⟨⟨b, ⟨q, hq, γ, hγ, hpos⟩, cut.finish he⟩, positiveCoords_ne_one hp⟩

theorem nonneg_basis_of (H : PairedConstruction) (H1 : OneConstruction) : Goal.nonneg_basis := by
  intro 𝕜 i p inst hp ε he
  refine ⟨?_, positive_ne_one hp⟩
  rcases (Fact.out : 1 ≤ p).eq_or_lt with h | h
  · subst p
    obtain ⟨b, hpos, cut⟩ := H1 𝕜 ε he
    exact ⟨b, hpos, cut.finish he⟩
  · obtain ⟨q, hq⟩ := PositiveBiorthogonal.Basic.conjugate_exists h.le
    obtain ⟨-, hq1, -, hqf⟩ := PositiveBiorthogonal.Basic.conjugate_range hq
    let : Fact (1 ≤ q) := ⟨hq1⟩
    obtain ⟨b, γ, -, hpos, ⟨e, lim, cut⟩, hdual⟩ :=
      H 𝕜 q p (hqf.mpr h) (by rwa [add_comm]) ε he
    obtain ⟨d, hv, hn⟩ := hdual hp
    have hc : PrefixControl d ε := ⟨e, lim, fun n hN => by rw [hn]; exact cut n hN⟩
    exact ⟨d, fun n => by rw [hv]; exact hpos n, hc.finish he⟩

end SCSUpdate
