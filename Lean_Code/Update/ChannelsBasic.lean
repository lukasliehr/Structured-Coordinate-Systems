module

public import Lean_Code.Update.Family

@[expose] public section

/-! Channels on finite abelian groups and their joint realization contract.
The coefficient spaces are unbundled arrays. The norm is always the counting
ℓᵖ norm, never the default Pi or product norm. -/
noncomputable section
set_option autoImplicit false

open MeasureTheory
open scoped ENNReal
namespace SCSUpdate.Channels

structure Channel (ι : Type) where
  G : Type
  [grp : AddCommGroup G]
  [fin : Fintype G]
  f : G → ℂ
  env : G → ℝ
  dom : ∀ g, ‖f g‖ ≤ env g
  mass : ℝ
  pos : 0 < mass
  a : ι → G
  phase : ι → ℂ
  unit : ∀ i, ‖phase i‖ = 1

attribute [instance] Channel.grp Channel.fin

variable {ι κ : Type} [Fintype ι] [Fintype κ] (C : κ → Channel ι)

abbrev Data := ∀ k, (C k).G → ℂ × ℝ

def dataNorm (r : ℝ) (y : Data C) : ℝ :=
  (∑ k, ∑ g, (‖(y k g).1‖ ^ r + |(y k g).2| ^ r)) ^ r⁻¹

def cost (r : ℝ) : ℝ :=
  (∑ k, (C k).mass * ∑ g, (C k).env g ^ r) ^ r⁻¹

def column (σ : ι → ℝ) (r : ℝ) (i : ι) : Data C := fun k g =>
  (C k).mass ^ r⁻¹ • ((C k).phase i * (C k).f (g - (C k).a i),
    σ i * (C k).env (g - (C k).a i))

def output (σ : ι → ℝ) (r : ℝ) : (ι → ℝ) →ₗ[ℝ] Data C where
  toFun x := ∑ i, x i • column C σ r i
  map_add' x y := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' t x := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

def Step (w : ℝ → ℝ) : Prop :=
  w ∈ Submodule.span ℝ (Set.range fun d : ℝ × ℝ => (Set.Ico d.1 d.2).indicator fun _ => (1 : ℝ))

structure Realization (σ lam : ι → ℝ) (J : Set ℝ) (τ B : ℝ) (w : ℝ → ℝ) (T : ℝ) : Prop where
  top : B < T
  step : Step w
  nonneg : ∀ x, 0 ≤ w x
  support : ∀ x, w x ≠ 0 → x ∈ Set.Icc B T
  translates : ∀ i x, w (x - lam i) ≠ 0 → x ∈ Set.Icc B T
  mem : ∀ t : ℝ≥0∞, 1 ≤ t → MemLp w t volume
  finite : ∀ r : ℝ, 1 ≤ r → eLpNorm w (.ofReal r) volume ≤ .ofReal (2 * cost C r)
  sup : ∀ M : ℝ, 0 ≤ M → (∀ k g, (C k).env g ≤ M) → eLpNorm w ∞ volume ≤ .ofReal (2*M)
  maps : ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], p.toReal ∈ J →
    ∃ (U : Data C →ₗ[ℝ] L ℝ p) (D : L ℝ p →ₗ[ℝ] Data C),
      (∀ y, D (U y) = y) ∧
      (∀ y, ‖U y‖ ≤ 3 * dataNorm C p.toReal y) ∧
      (∀ x, dataNorm C p.toReal (D x) ≤ 3 * ‖x‖) ∧
      (∀ y, ∀ᵐ t : ℝ, U y t ≠ 0 → t ∈ Set.Icc B T) ∧
      (∀ x z, (∀ᵐ t : ℝ, t ∈ Set.Icc B T → x t = z t) → D x = D z) ∧
      (∀ (v : L ℝ p), v =ᵐ[volume] w → ∀ x : ι → ℝ,
        ‖(∑ i, (σ i * x i) • translateClass (lam i) v) - U (output C σ p.toReal x)‖ ≤
          τ * ∑ i, |x i|) ∧
      (p.toReal = 2 → ∀ y, ‖U y‖^2 =
        ∑ k, ∑ g, (‖(y k g).1‖^2 / 2 + |(y k g).2|^2))

/-- The uniform channel realization lemma for a compact range of exponents. -/
def Tags : Prop :=
  ∀ (σ lam : ι → ℝ), (∀ i, σ i = 1 ∨ σ i = -1) → LinearIndependent ℚ lam →
    ∀ J : Set ℝ, IsCompact J → J ⊆ Set.Ioi 1 →
    ∀ τ B : ℝ, 0 < τ → ∃ w T, Realization C σ lam J τ B w T

end SCSUpdate.Channels
