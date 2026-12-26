module

public import Lean_Code.Update.Generic

@[expose] public section

/-! Any ordering of a basic family has the finite-order property with a uniform
integer bound. The closed tests are independent of the order on the infinite family. -/
noncomputable section
open MeasureTheory Filter StructuredBases
open scoped ENNReal Topology
namespace SCSUpdate
namespace Fixed
variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {𝕜 : Type} [RCLike 𝕜]

def shift (a : ℝ) : L ℝ p →ₗᵢ[ℝ] L ℝ p :=
  Lp.compMeasurePreservingₗᵢ ℝ (fun x : ℝ => x-a) (measurePreserving_sub_right volume a)

theorem shift_eq (a : ℝ) (x : L ℝ p) : shift a x = translateClass a x := rfl
theorem shift_ae (a : ℝ) (x : L ℝ p) :
    shift a x =ᵐ[volume] fun t => x (t-a) := ShowcaseProofs.translate_ae _ _
theorem shift_norm (a : ℝ) (x : L ℝ p) : ‖shift a x‖ = ‖x‖ := (shift a).norm_map _

def embed (𝕜 : Type) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] : L ℝ p →L[ℝ] L 𝕜 p :=
  RCLike.ofRealCLM.compLpL p volume

theorem embed_ae (x : L ℝ p) :
    embed 𝕜 p x =ᵐ[volume] fun t => (x t : 𝕜) :=
  (RCLike.ofRealCLM : ℝ →L[ℝ] 𝕜).coeFn_compLpL x

theorem embed_norm (x : L ℝ p) : ‖embed 𝕜 p x‖ = ‖x‖ := by
  rw [Lp.norm_def, eLpNorm_congr_ae (embed_ae x), Lp.norm_def]
  congr 1
  exact eLpNorm_congr_norm_ae
    ((Lp.aestronglyMeasurable (embed 𝕜 p x)).congr (embed_ae x))
    (Lp.aestronglyMeasurable x) (Filter.Eventually.of_forall fun t => by simp)

theorem enumerate {a : ℕ → ℝ} {s : Finset ℝ} (h : (s : Set ℝ) ⊆ Set.range a) :
    ∃ (e : Fin s.card ≃ ↥s) (k : Fin s.card → ℕ), StrictMono k ∧
      ∀ j, a (k j) = (e j).val := by
  classical
  have he (x : s) : ∃ n, a n = x.val := h x.property
  choose f hf using he
  have hfi : Function.Injective f := by
    intro x y heq
    apply Subtype.ext
    rw [← hf, ← hf, heq]
  let T := Finset.univ.image f
  have hc : T.card = s.card := by
    simp [T, Finset.card_image_of_injective _ hfi]
  let k := T.orderEmbOfFin hc
  have hex (i : Fin s.card) : ∃ t : s, f t = k i := by
    obtain ⟨t, -, ht⟩ := Finset.mem_image.mp (T.orderEmbOfFin_mem hc i)
    exact ⟨t, ht⟩
  choose e he using hex
  have hi : Function.Injective e := fun i j h => k.injective (by rw [← he, ← he, h])
  have hs : Function.Surjective e := (Fintype.bijective_iff_injective_and_card e).mpr
    ⟨hi, by simp⟩ |>.2
  exact ⟨Equiv.ofBijective e ⟨hi, hs⟩, k, k.strictMono, fun j => by
    change a (k j) = (e j).val
    rw [← he, hf]⟩

theorem prefix_index {n : ℕ} (a : Fin n → ℕ) (ha : StrictMono a) (k : ℕ) :
    ∃ m : ℕ, ∀ i, i.val < k ↔ a i < m := by
  by_cases hk : k < n
  · exact ⟨a ⟨k,hk⟩, fun i => (ha.lt_iff_lt (a := i) (b := ⟨k,hk⟩)).symm⟩
  · refine ⟨Finset.univ.sup a + 1, fun i => iff_of_true (by omega) ?_⟩
    exact Nat.lt_succ_of_le (Finset.le_sup (f := a) (Finset.mem_univ _))

theorem prefix_subsequence {X : Type} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    (b : SchauderBasis 𝕜 X) {K : ℕ} (hb : (b.nnnormProjBound : ℝ) ≤ K) {n : ℕ}
    (a : Fin n → ℕ) (ha : StrictMono a) (c : Fin n → 𝕜) (k : ℕ) :
    ‖∑ i, if i.val < k then c i • b (a i) else 0‖ ≤ (K : ℝ) * ‖∑ i, c i • b (a i)‖ := by
  obtain ⟨m, hm⟩ := prefix_index a ha k
  have he : b.proj m (∑ i, c i • b (a i)) =
      ∑ i, if i.val < k then c i • b (a i) else 0 := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, SchauderBasis.proj_apply_basis_mem]
    simp only [hm i, smul_ite, smul_zero]
  rw [← he]
  exact ((b.proj m).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right ((b.norm_proj_le_nnnormProjBound _).trans hb) (norm_nonneg _))

theorem passes_finite {v : L ℝ p} {Λ : Set ℝ} (h : PassesOrder 𝕜 v Λ) :
    ∃ K : ℕ, FiniteOrder v Λ K := by
  classical
  obtain ⟨a, -, hr, x, hx, b, hb⟩ := h
  let V := (Submodule.span 𝕜 (Set.range x)).topologicalClosure
  have hE (i : ℕ) : embed 𝕜 p (translateClass (a i) v) = x i := by
    apply Lp.ext
    filter_upwards [embed_ae (𝕜 := 𝕜) (translateClass (a i) v), ShowcaseProofs.translate_ae (a i) v, hx i] with t he ht hs
    change translateClass (a i) v t = _ at ht
    rw [he, ht, hs]
  obtain ⟨K, hK⟩ := exists_nat_ge (b.nnnormProjBound : ℝ)
  refine ⟨K, ?_⟩
  intro s hs
  obtain ⟨e, idx, hm, ha⟩ := enumerate (s := s) (a := a) (by rwa [hr])
  refine ⟨e, ?_⟩
  intro c k
  have eq (i : Fin s.card) : embed 𝕜 p (c i • translateClass (e i).val v) =
      V.subtype ((c i : 𝕜) • b (idx i)) := by
    rw [map_smul, ← ha, hE, RCLike.real_smul_eq_coe_smul (K := 𝕜), map_smul]
    exact congrArg (fun y : L 𝕜 p => (c i : 𝕜) • y) (hb _).symm
  have hpref := prefix_subsequence b hK idx hm (fun i => (c i : 𝕜)) k
  rw [← embed_norm (𝕜 := 𝕜), ← embed_norm (𝕜 := 𝕜)
    (∑ i, c i • translateClass (e i).val v), map_sum, map_sum]
  have ecut (i : Fin s.card) : embed 𝕜 p (if i.val < k then c i • translateClass (e i).val v else 0) =
      V.subtype (if i.val < k then (c i : 𝕜) • b (idx i) else 0) := by
    by_cases h : i.val < k
    · simpa only [h, ite_true] using eq i
    · simp [h]
  simp only [ecut, eq]
  rw [← map_sum, ← map_sum]
  exact hpref

theorem closed_forall {X : Type} [TopologicalSpace X] {I : Sort*} (P : I → X → Prop)
    (h : ∀ i, IsClosed {x | P i x}) : IsClosed {x | ∀ i, P i x} := by
  rw [Set.ofPred_forall]
  exact isClosed_iInter h

theorem closed_exists {X : Type} [TopologicalSpace X] {I : Type*} [Finite I]
    (P : I → X → Prop) (h : ∀ i, IsClosed {x | P i x}) : IsClosed {x | ∃ i, P i x} := by
  rw [Set.ofPred_exists]
  exact isClosed_iUnion_of_finite h

theorem closed_order (Λ : Set ℝ) (K : ℕ) :
    IsClosed {v : L ℝ p | FiniteOrder v Λ K} := by
  classical
  unfold FiniteOrder
  apply closed_forall
  intro s
  apply closed_forall
  intro _
  apply closed_exists
  intro σ
  apply closed_forall
  intro c
  apply closed_forall
  intro k
  simp only [← shift_eq]
  apply isClosed_le
  · apply Continuous.norm
    apply continuous_finsetSum
    intro i _
    by_cases hi : i.val < k
    · simp only [hi, ite_true]
      exact (continuous_const (y := c i)).smul (shift (p := p) (σ i).val).continuous
    · simp only [hi, ite_false]
      exact continuous_const
  · apply Continuous.mul continuous_const
    apply Continuous.norm
    apply continuous_finsetSum
    intro i _
    exact (continuous_const (y := c i)).smul (shift (p := p) (σ i).val).continuous

end Fixed
end SCSUpdate
