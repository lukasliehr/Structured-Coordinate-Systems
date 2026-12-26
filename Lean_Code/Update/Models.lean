module

public import Lean_Code.Update.Transfer

@[expose] public section

/-! Common discharge lemmas for the two finite models. Work in final column
order, after signs and normalization. No typeclass norm on coefficient functions
appears in these bounds. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace SCSUpdate
variable {p : ℝ≥0∞} [Fact (1 ≤ p)]
namespace Block

omit [Fact (1 ≤ p)] in
theorem independent_of_decoder {n : ℕ} (y : Fin n → L ℝ p)
    (D : L ℝ p →ₗ[ℝ] (Fin n → ℝ)) (h : ∀ c : Fin n → ℝ, D (∑ i, c i • y i) = c) :
    LinearIndependent ℝ y := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have he := h c
  rw [hc, map_zero] at he
  exact congrFun he.symm i

def trunc {n : ℕ} (k : ℕ) (c : Fin n → ℝ) (i : Fin n) : ℝ :=
  if i.val < k then c i else 0

/-- A common inequality for W and V. U, L are forward and reverse comparison
constants. Coordinate loss B can depend on the block size. -/
structure Comparison (F : Block p) (W : (Fin F.n → ℝ) → ℝ) (U L K B : ℝ) : Prop where
  nonneg : 0 ≤ U ∧ 0 ≤ L ∧ 0 ≤ K ∧ 0 ≤ B
  upper : ∀ c, ‖F.synth c‖ ≤ U * W c
  lower : ∀ c, W c ≤ L * ‖F.synth c‖
  cuts : ∀ k c, W (trunc k c) ≤ K * W c
  coords : ∀ c, ∑ i, |c i| ≤ B * W c

variable {F : Block p} {W : (Fin F.n → ℝ) → ℝ} {U L K B : ℝ}

theorem Comparison.transfer (h : F.Comparison W U L K B) :
    F.Cuts (U*K*L) ∧ F.Coordinates (B*L) := by
  obtain ⟨hu, hl, hk, hb⟩ := h.nonneg
  constructor
  · intro k c
    calc
      _ ≤ U * W (trunc k c) := h.upper _
      _ ≤ U * (K * (L * ‖F.synth c‖)) :=
        mul_le_mul_of_nonneg_left ((h.cuts k c).trans
          (mul_le_mul_of_nonneg_left (h.lower c) hk)) hu
      _ = _ := by ring
  · intro c
    exact (h.coords c).trans ((mul_le_mul_of_nonneg_left (h.lower c) hb).trans_eq
      (mul_assoc _ _ _).symm)

theorem Comparison.family (h : F.Comparison W U L K B)
    {g h₀ : SCSUpdate.L ℝ p} {R : ℕ} {S : Set ℝ} {C e d : ℝ}
    (geo : F.Geometry R S) (err : F.Error g h₀ e)
    (D : SCSUpdate.L ℝ p →ₗ[ℝ] (Fin F.n → ℝ)) (inv : ∀ c, D (F.synth c) = c)
    (read : ∀ v, W (D v) ≤ L * ‖v‖) (func : F.FunctionalNorm d)
    (hd : d ∈ Set.Icc (2 : ℝ) C) (hcut : U*K*L ≤ C) (hproj : U*L ≤ C) :
    F.Family g h₀ R S C e ∧ F.Coordinates (B*L) := by
  have hc : F.Cuts C := fun k c => (h.transfer.1 k c).trans
    (mul_le_mul_of_nonneg_right hcut (norm_nonneg _))
  have hcomp : F.Complemented C := by
    refine complemented_of_decoder D inv ?_ ((by norm_num : (0 : ℝ) ≤ 2).trans (hd.1.trans hd.2))
    intro v
    exact (h.upper _).trans ((mul_le_mul_of_nonneg_left (read v) h.nonneg.1).trans
      ((mul_assoc _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right hproj (norm_nonneg _))))
  exact ⟨⟨geo, hc, hcomp, err, d, hd, func⟩, h.transfer.2⟩

theorem hilbert_of_comparison {F : Block 2} {V : (Fin F.n → ℝ) → ℝ}
    (h : F.Comparison V U L K B) {g h₀ : SCSUpdate.L ℝ 2} {R : ℕ} {c δ e d : ℝ}
    (geo : F.Geometry R Set.univ) (err : F.Error g h₀ e)
    (func : F.FunctionalNorm d) (hd : d ∈ Set.Ioo (c/2) (4*c))
    (hcut : U*K*L < 1+δ) :
    F.HilbertFamily g h₀ R c δ e ∧ F.Coordinates (B*L) :=
  ⟨⟨geo, ⟨_, hcut, h.transfer.1⟩, err, d, hd, func⟩, h.transfer.2⟩

end Block

/-- Use a countable index of test requests, never the uncountable set of exponents.
O i is the norm window, G i is its open test. -/
theorem residual_windows {X I : Type} [TopologicalSpace X] [Countable I]
    (O G : I → Set X) (op : ∀ i, IsOpen (G i)) (den : ∀ i, O i ⊆ closure (G i)) :
    {x | ∀ i, x ∈ O i → x ∈ G i} ∈ residual X := by
  let U := fun i => G i ∪ (closure (O i))ᶜ
  refine mem_residual_iff.mpr ⟨Set.range U, ?_, ?_, Set.countable_range _, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact (op i).union isClosed_closure.isOpen_compl
  · rintro _ ⟨i, rfl⟩ x
    by_cases h : x ∈ closure (O i)
    · have h' : x ∈ closure (G i) := closure_minimal (den i) isClosed_closure h
      exact closure_mono Set.subset_union_left h'
    · exact subset_closure (Or.inr h)
  · intro x hx i hi
    have hu : x ∈ U i := Set.mem_sInter.mp hx _ (Set.mem_range_self i)
    exact hu.resolve_right (fun hc => hc (subset_closure hi))

end SCSUpdate
