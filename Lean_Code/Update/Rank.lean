module

public import Lean_Code.Update.Projection
public import Lean_Code.Update.Family

@[expose] public section

/-! The two independent directions of 1.7. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
namespace SCSUpdate
variable {𝕜 : Type} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

def AlmostFixed (T : L 𝕜 p →L[𝕜] L 𝕜 p) (e : ℝ) (N : ℕ) : Prop :=
  ∃ z : Fin (N+1) → L 𝕜 p,
    (∀ i, ‖z i‖ = 1) ∧
    (∀ i j, i ≠ j → ∀ᵐ x, z i x = 0 ∨ z j x = 0) ∧
    ∀ i, ‖T (z i) - z i‖ ≤ e

/-- N1. A strictly positive rank avoids the zero convention for finrank of an
infinite-dimensional space. The argument works even without idempotence. -/
def RankTest (𝕜 : Type) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] : Prop :=
  ∃ D : ℝ, 1 < D ∧ ∀ (N : ℕ), 0 < N → ∀ T : L 𝕜 p →L[𝕜] L 𝕜 p,
    Module.finrank 𝕜 T.toLinearMap.range = N → ∀ e : ℝ, 0 < e →
      AlmostFixed T e N → D * (1-e) ≤ ‖T‖

/-- N2–N5. The quantifier over N₀ ensures arbitrarily late cuts. -/
def LatePieces (b : B 𝕜 p) : Prop :=
  ∀ e : ℝ, 0 < e → ∀ N₀ : ℕ, ∃ N ≥ N₀, AlmostFixed (b.proj N) e N

theorem RankTest.excludes {b : B 𝕜 p} (R : RankTest 𝕜 p) (H : LatePieces b) : ¬ AM b := by
  intro am
  obtain ⟨D, hD, test⟩ := R
  let e := (D-1)/(2*D)
  have he : 0 < e := div_pos (by linarith) (by linarith)
  have hmargin : 1 < D*(1-e) := by
    have hpos : 0 < D := by linarith
    unfold e
    field_simp
    linarith
  obtain ⟨M, hM⟩ := eventually_atTop.1 ((tendsto_order.mp am).2 _ hmargin)
  obtain ⟨N, hN, hz⟩ := H e he (M+1)
  exact (hM N (by omega)).not_ge (test N (by omega) _ (b.finrank_range_proj N) e he hz)

def RankInputs (𝕜 : Type) [RCLike 𝕜] : Prop :=
  ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], 1 < p → p < ∞ → p ≠ 2 →
    RankTest 𝕜 p ∧
    ∀ (g : ℝ → 𝕜) (a : ℕ → ℝ) (b : B 𝕜 p),
      Shifts b g a → Separated a → AM b → LatePieces b

theorem RankInputs.only_two (H : RankInputs 𝕜) (hp : 1 < p) (hf : p < ∞)
    (h : HasAM 𝕜 p) : p = 2 := by
  by_contra hn
  obtain ⟨g, a, b, -, hb, ha⟩ := h
  obtain ⟨ht, hl⟩ := H p hp hf hn
  exact ht.excludes (hl g a b hb (hb.separated hf) ha) ha

/-- H3 in the even template space. Equality with the L² representative is a.e.
Positivity and evenness of the entire witness are pointwise. -/
def EvenSelection : Prop :=
  ∃ (F : ℂ → ℂ) (g : ℝ → ℝ) (v : L ℝ 2),
    Function.Even F ∧ EntireOnReal F g ∧ v =ᵐ[volume] g ∧ v ≠ 0 ∧ HilbertSupply v

theorem Sharp.congr {f g : ℝ → ℝ} (h : Sharp f) (he : f =ᵐ[volume] g) : Sharp g := by
  intro ε hε
  obtain ⟨a, hq, ha, ⟨b, hb, h1⟩, ⟨c, hc, h2⟩⟩ := h ε hε
  exact ⟨a, hq, ha, ⟨b, hb.congr he, h1⟩, c,
    hc.congr (he.mono fun _ eq => congrArg Complex.ofReal eq), h2⟩

theorem asymptotically_monotone_iff_of (R : RankInputs ℝ) (C : RankInputs ℂ)
    (H : HilbertAssembly) (S : EvenSelection) : Goal.asymptotically_monotone_iff := by
  obtain ⟨F, g, v, hF, hg, he, hv, hs⟩ := S
  have E := (H v hv hs).congr he
  refine ⟨?_, F, g, hF, hg, E⟩
  intro p i hp hf
  obtain ⟨a, -, -, ⟨b, hb, hbr, -⟩, ⟨c, hc, hbc, -⟩⟩ := E 1 one_pos
  refine ⟨⟨R.only_two hp hf, ?_⟩, C.only_two hp hf, ?_⟩
  · intro hn
    subst p
    exact ⟨_, a, b, hb.memLp, hb, hbr⟩
  · intro hn
    subst p
    exact ⟨_, a, c, hc.memLp, hc, hbc⟩

end SCSUpdate
