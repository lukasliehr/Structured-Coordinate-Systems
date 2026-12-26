module

public import Lean_Code.Update.GapSmooth
public import Lean_Code.Update.Projection

@[expose] public section

/-!
# Dyadic coefficient estimates on a Schauder basis

At a cut k, reflection in the first k coordinates has uniformly bounded norm.
For an input x the symmetric perturbations by this reflection enlarge respectively
the coefficients before and after the cut by the same factor. The uniform
smoothness estimate makes the cost of combining the two blocks strictly below two.
-/
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter StructuredBases
open scoped ENNReal Topology
namespace SCSUpdate.Gap

theorem split_card {s : Finset ℕ} {m : ℕ} (hs : s.card ≤ 2 * m) :
    ∃ k, (s.filter (· < k)).card ≤ m ∧ (s.filter (fun i => ¬ i < k)).card ≤ m := by
  by_cases h : s.card ≤ m
  · exact ⟨0, by simp, (Finset.card_filter_le _ _).trans h⟩
  let e := s.orderEmbOfFin rfl
  let j : Fin s.card := ⟨m, lt_of_not_ge h⟩
  have he : Finset.univ.image e = s := s.image_orderEmbOfFin_univ rfl
  have hk : (s.filter (· < e j)).card = m := by
    calc
      _ = ((Finset.univ.image e).filter (· < e j)).card := by rw [he]
      _ = m := by
        rw [Finset.filter_image, Finset.card_image_of_injective _ e.injective]
        simp only [OrderEmbedding.lt_iff_lt, Fin.lt_def]
        exact Fin.card_filter_val_lt.trans (min_eq_right j.isLt.le)
  refine ⟨e j, hk.le, ?_⟩
  have := Finset.card_filter_add_card_filter_not (s := s) (· < e j)
  omega

variable {𝕜 : Type} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
variable (b : B 𝕜 p)

/-- Change sign on the part after a cut. -/
def reflectAt (k : ℕ) (x : L 𝕜 p) : L 𝕜 p := b.proj k x + b.proj k x - x

theorem reflectAt_norm (k : ℕ) (x : L 𝕜 p) :
    ‖reflectAt b k x‖ ≤ (2 * K b + 1) * ‖x‖ := by
  have h := ((b.proj k).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (norm_proj_le_nnnormProjBound b k) (norm_nonneg x))
  refine (norm_sub_le _ _).trans ?_
  unfold K
  linarith [norm_add_le (b.proj k x) (b.proj k x)]

theorem reflectAt_coord (k i : ℕ) (x : L 𝕜 p) :
    b.coord i (reflectAt b k x) = if i < k then b.coord i x else - b.coord i x := by
  have h : b.coord i (b.proj k x) = if i < k then b.coord i x else 0 := by
    simp [SchauderBasis.proj_apply, map_sum, coord_apply_basis, Finset.mem_range]
  rw [reflectAt, map_sub, map_add, h]
  split <;> abel

theorem symmetric_reflection (hp : 1 < p) (hf : p < ∞) :
    ∃ t : ℝ, 0 < t ∧ ∀ k (x : L 𝕜 p),
      ‖x + t • reflectAt b k x‖ + ‖x - t • reflectAt b k x‖ ≤ (2 + t) * ‖x‖ := by
  let D := 2 * K b + 1
  have hK : 1 ≤ K b := one_le_nnnormProjBound b
  have hD : 0 < D := by unfold D; linarith
  obtain ⟨s, hs, hu⟩ := lp_smooth (𝕜 := 𝕜) hp hf (inv_pos.mpr hD)
  refine ⟨s * D⁻¹, mul_pos hs (inv_pos.mpr hD), ?_⟩
  intro k x
  by_cases hx : x = 0
  · simp [hx, reflectAt]
  have hx' := norm_pos_iff.mpr hx
  have h₁ : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hx'.ne']
  have h₂ : ‖‖x‖⁻¹ • (D⁻¹ • reflectAt b k x)‖ ≤ 1 := by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hx').le,
      Real.norm_of_nonneg (inv_pos.mpr hD).le, inv_mul_le_iff₀ hx', mul_one, inv_mul_le_iff₀ hD]
    exact reflectAt_norm b _ _
  have h := hu _ _ h₁ h₂
  rw [smul_comm s ‖x‖⁻¹, smul_smul s, ← smul_add, ← smul_sub, norm_smul, norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr hx').le, ← mul_add, inv_mul_le_iff₀ hx',
    mul_comm D⁻¹ s, mul_comm ‖x‖] at h
  exact h

def DyadicBound (C R : ℝ) : Prop :=
  ∀ (n : ℕ) (s : Finset ℕ), s.card ≤ 2 ^ n → ∀ x : L 𝕜 p,
    ∑ i ∈ s, ‖b.coord i x‖ ≤ (C * R ^ n) * ‖x‖

theorem dyadic_bound (hp : 1 < p) (hf : p < ∞) (heq : ∀ i, ‖b i‖ = ‖b 0‖) :
    ∃ C R : ℝ, 0 < C ∧ 1 < R ∧ R < 2 ∧ DyadicBound b C R := by
  obtain ⟨t, ht, hsym⟩ := symmetric_reflection b hp hf
  let C := 2 * K b / ‖b 0‖
  let R := (2 + t) / (1 + t)
  have hc := norm_pos_iff.mpr (basis_ne_zero b 0)
  have hK : 0 < K b := zero_lt_one.trans_le (one_le_nnnormProjBound b)
  have hC : 0 < C := by unfold C; positivity
  have hR : 1 < R := (lt_div_iff₀ (by positivity : 0 < 1 + t)).mpr (by linarith)
  refine ⟨C, R, hC, hR, (div_lt_iff₀ (by positivity : 0 < 1 + t)).mpr (by linarith), ?_⟩
  intro n
  induction n with
  | zero =>
    intro s hs x
    have hu (i : ℕ) : ‖b.coord i x‖ ≤ C * ‖x‖ :=
      ((b.coord i).le_opNorm _).trans (mul_le_mul_of_nonneg_right
        (norm_coord_le b hc (fun j => (heq j).ge) ((K_le_iff b _).mp le_rfl) i) (norm_nonneg _))
    refine (Finset.sum_le_card_nsmul s _ (C * ‖x‖) (fun i _ => hu i)).trans ?_
    rw [nsmul_eq_mul, pow_zero, mul_one]
    exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast (show s.card ≤ 1 by simpa using hs))
  | succ n ih =>
    intro s hs x
    rw [pow_succ'] at hs
    obtain ⟨k, hleft, hright⟩ := split_card hs
    have h₁ := ih _ hleft (x + t • reflectAt b k x)
    have h₂ := ih _ hright (x - t • reflectAt b k x)
    have hplus (z : 𝕜) : z + t • z = (1 + t) • z := by rw [add_smul, one_smul]
    have hscale : (1 + t) * (∑ i ∈ s, ‖b.coord i x‖) =
        (∑ i ∈ s with i < k, ‖b.coord i (x + t • reflectAt b k x)‖) +
        (∑ i ∈ s with ¬ i < k, ‖b.coord i (x - t • reflectAt b k x)‖) := by
      rw [← Finset.sum_filter_add_sum_filter_not s (· < k) (fun i => ‖b.coord i x‖),
        mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · apply Finset.sum_congr rfl
        intro i hi
        rw [map_add, ContinuousLinearMap.map_smul_of_tower, reflectAt_coord, ite_eq_left (Finset.mem_filter.mp hi).2,
          hplus, norm_smul, Real.norm_of_nonneg (by positivity)]
      · apply Finset.sum_congr rfl
        intro i hi
        rw [map_sub, ContinuousLinearMap.map_smul_of_tower, reflectAt_coord, ite_eq_right (Finset.mem_filter.mp hi).2,
          smul_neg, sub_neg_eq_add, hplus, norm_smul, Real.norm_of_nonneg (by positivity)]
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 1 + t)
    rw [hscale]
    refine (add_le_add h₁ h₂).trans ?_
    rw [← mul_add]
    refine (mul_le_mul_of_nonneg_left (hsym k x) (by positivity : 0 ≤ C * R ^ n)).trans_eq ?_
    rw [pow_succ]
    unfold R
    field_simp
end SCSUpdate.Gap
