module

public import Lean_Code.Update.Projection

@[expose] public section

/-!
# Projection bounds on consecutive intervals

We only need the lower Riesz inequality. Varying the real scalar in `x + s • y`
gives two useful bounds. Its quadratic discriminant controls the cost of a
binary split. The single choice `s = 1/2` gives a bound for adjoining a block
to an initial segment, in which the error is linear in the projection excess.
-/

noncomputable section
open StructuredBases
namespace SCSUpdate.Rate
variable {𝕜 : Type} [RCLike 𝕜]

section Cut
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- A nonnegative upper bound on the relative error, including for the zero cut. -/
def error (P : E →L[𝕜] E) : ℝ := Real.sqrt (‖P‖ ^ 2 - 1)

lemma error_nonneg (P : E →L[𝕜] E) : 0 ≤ error P := Real.sqrt_nonneg _

private lemma error_bound {P : E →L[𝕜] E} {x z : E} (h : P z = x) :
    ‖x‖ ^ 2 ≤ ‖z‖ ^ 2 + error P ^ 2 * ‖x‖ ^ 2 := by
  rcases le_total ‖x‖ ‖z‖ with hx | hx
  · exact (pow_le_pow_left₀ (norm_nonneg _) hx 2).trans (le_add_of_nonneg_right (by positivity))
  have hP : ‖P‖ ^ 2 - 1 ≤ error P ^ 2 := by
    unfold error
    by_cases h0 : 0 ≤ ‖P‖ ^ 2 - 1
    · exact (Real.sq_sqrt h0).ge
    · exact (not_le.mp h0).le.trans (sq_nonneg _)
  have hw : ‖P‖ ^ 2 ≤ 1 + error P ^ 2 := by linarith
  calc
    ‖x‖ ^ 2 ≤ (‖P‖ * ‖z‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (h ▸ P.le_opNorm z) _
    _ ≤ (1 + error P ^ 2) * ‖z‖ ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hw (sq_nonneg _)
    _ ≤ ‖z‖ ^ 2 + error P ^ 2 * ‖x‖ ^ 2 := by
      rw [add_mul, one_mul]
      exact add_le_add_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx _) (sq_nonneg _)) _

private lemma quadratic {P : E →L[𝕜] E} {x y : E} (hx : P x = x) (hy : P y = 0)
    (s : ℝ) :
    0 ≤ ‖y‖ ^ 2 * (s * s) + (‖x + y‖ ^ 2 - ‖x‖ ^ 2 - ‖y‖ ^ 2) * s +
      error P ^ 2 * ‖x‖ ^ 2 := by
  have he := error_bound (show P (x + (s : 𝕜) • y) = x by rw [map_add, map_smul, hx, hy,
    smul_zero, add_zero])
  rw [norm_add_sq (𝕜 := 𝕜), inner_smul_right, RCLike.re_ofReal_mul, norm_smul,
    RCLike.norm_ofReal, mul_pow, sq_abs] at he
  rw [norm_add_sq (𝕜 := 𝕜)]
  linarith

lemma split {P : E →L[𝕜] E} {x y : E} (hx : P x = x) (hy : P y = 0) :
    ‖x‖ ^ 2 + ‖y‖ ^ 2 - ‖x + y‖ ^ 2 ≤ error P * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  have h := discrim_le_zero (quadratic hx hy)
  unfold discrim at h
  have hn := error_nonneg P
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [h, mul_nonneg (sq_nonneg (error P)) (sq_nonneg (‖x‖ ^ 2 - ‖y‖ ^ 2))]

lemma join {P : E →L[𝕜] E} {x y : E} (hx : P x = x) (hy : P y = 0) :
    ‖x‖ ^ 2 + ‖y‖ ^ 2 / 2 ≤ ‖x + y‖ ^ 2 + 2 * error P ^ 2 * ‖x‖ ^ 2 := by
  linarith only [quadratic hx hy (1/2)]

end Cut

variable (b : B 𝕜 2)

/-- The coefficient energy, with the original vector norms included. -/
def energy (z : ℕ → 𝕜) (l r : ℕ) : ℝ :=
  ∑ i ∈ Finset.Ico l r, ‖z i • b i‖ ^ 2

def vec (z : ℕ → 𝕜) (l r : ℕ) : L 𝕜 2 :=
  ∑ i ∈ Finset.Ico l r, z i • b i

lemma vec_split (z : ℕ → 𝕜) {l k r : ℕ} (hl : l ≤ k) (hr : k ≤ r) :
    vec b z l k + vec b z k r = vec b z l r :=
  Finset.sum_Ico_consecutive _ hl hr

lemma energy_split (z : ℕ → 𝕜) {l k r : ℕ} (hl : l ≤ k) (hr : k ≤ r) :
    energy b z l k + energy b z k r = energy b z l r :=
  Finset.sum_Ico_consecutive _ hl hr

lemma proj_left (z : ℕ → 𝕜) (l k : ℕ) : b.proj k (vec b z l k) = vec b z l k := by
  unfold vec
  rw [map_sum]
  exact Finset.sum_congr rfl fun i hi => by
    rw [map_smul, proj_apply_basis_of_lt b (Finset.mem_Ico.mp hi).2]

lemma proj_right (z : ℕ → 𝕜) (k r : ℕ) : b.proj k (vec b z k r) = 0 := by
  unfold vec
  rw [map_sum]
  exact Finset.sum_eq_zero fun i hi => by
    rw [map_smul, proj_apply_basis_of_le b (Finset.mem_Ico.mp hi).1, smul_zero]

lemma K_nonneg : 0 ≤ K b := zero_le_one.trans (one_le_nnnormProjBound b)

lemma norm_left_le (z : ℕ → 𝕜) {l k r : ℕ} (hl : l ≤ k) (hr : k ≤ r) :
    ‖vec b z l k‖ ≤ K b * ‖vec b z l r‖ := by
  have hp : b.proj k (vec b z l r) = vec b z l k := by
    rw [← vec_split b z hl hr, map_add, proj_left, proj_right, add_zero]
  exact (hp ▸ (b.proj k).le_opNorm (vec b z l r)).trans
    (mul_le_mul_of_nonneg_right (norm_proj_le_nnnormProjBound b k) (norm_nonneg _))

/-- Uniform coarse bound for every binary split. -/
def factor : ℝ := K b ^ 2 + (1 + K b) ^ 2

lemma factor_nonneg : 0 ≤ factor b := by unfold factor; positivity

lemma coarse (z : ℕ → 𝕜) {l k r : ℕ} (hl : l ≤ k) (hr : k ≤ r) :
    ‖vec b z l k‖ ^ 2 + ‖vec b z k r‖ ^ 2 ≤ factor b * ‖vec b z l r‖ ^ 2 := by
  have hx := norm_left_le b z hl hr
  have hy : ‖vec b z k r‖ ≤ (1 + K b) * ‖vec b z l r‖ := by
    have he : vec b z l r - vec b z l k = vec b z k r := by
      rw [← vec_split b z hl hr, add_sub_cancel_left]
    rw [← he, add_mul, one_mul]
    exact (norm_sub_le _ _).trans (add_le_add_right hx _)
  unfold factor
  rw [add_mul, ← mul_pow, ← mul_pow]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hx _) (pow_le_pow_left₀ (norm_nonneg _) hy _)

lemma error_sq_le {k : ℕ} (hk : 0 < k) :
    error (b.proj k) ^ 2 ≤ (K b + 1) * (‖b.proj k‖ - 1) := by
  have h1 := one_le_norm_proj b hk
  unfold error
  rw [Real.sq_sqrt (by nlinarith)]
  have hK : ‖b.proj k‖ ≤ K b := norm_proj_le_nnnormProjBound b k
  nlinarith

lemma fine (z : ℕ → 𝕜) {l k r : ℕ} (hl : l ≤ k) (hr : k ≤ r) {u : ℝ}
    (hu : error (b.proj k) ≤ u) :
    ‖vec b z l k‖ ^ 2 + ‖vec b z k r‖ ^ 2 ≤ Real.exp (factor b * u) * ‖vec b z l r‖ ^ 2 := by
  have hs := split (proj_left b z l k) (proj_right b z k r)
  rw [vec_split b z hl hr] at hs
  have hu0 := (error_nonneg _).trans hu
  have hstep := hs.trans (mul_le_mul hu (coarse b z hl hr) (by positivity) hu0)
  calc
    _ ≤ (factor b * u + 1) * ‖vec b z l r‖ ^ 2 := by linarith only [hstep]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (sq_nonneg _)

/-- The logarithm of a sufficient lower Riesz constant on `[l,r)`. -/
def Bound (c : ℝ) (l r : ℕ) : Prop :=
  ∀ z, energy b z l r ≤ Real.exp c * ‖vec b z l r‖ ^ 2

variable {b} {l k r : ℕ} {c d u : ℝ}

lemma Bound.mono (h : Bound b c l r) (hc : c ≤ d) : Bound b d l r :=
  fun z => (h z).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hc) (sq_nonneg _))

lemma bound_empty (b : B 𝕜 2) (l : ℕ) (c : ℝ) : Bound b c l l := by
  intro z
  simp [energy, vec]

lemma bound_one (b : B 𝕜 2) (l : ℕ) : Bound b 0 l (l+1) := by
  intro z
  simp [energy, vec, Nat.Ico_succ_singleton]

lemma Bound.combine (hx : Bound b c l k) (hy : Bound b c k r)
    (hl : l ≤ k) (hr : k ≤ r) (hu : error (b.proj k) ≤ u) : Bound b (c + factor b * u) l r := by
  intro z
  rw [← energy_split b z hl hr, Real.exp_add, mul_assoc]
  refine (add_le_add (hx z) (hy z)).trans ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (fine b z hl hr hu) (Real.exp_pos _).le

/-- Pad an arbitrary finite support by zeros inside a controlled initial segment. -/
lemma lower_of_energy (heq : ∀ i, ‖b i‖ = ‖b 0‖) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ n : ℕ, ∃ r ≥ n, ∀ z, energy b z 0 r ≤ C * ‖vec b z 0 r‖ ^ 2) :
    LowerTwo b := by
  have hb : 0 < ‖b 0‖ := norm_pos_iff.mpr (basis_ne_zero b 0)
  refine ⟨C / ‖b 0‖ ^ 2, by positivity, ?_⟩
  intro s z
  obtain ⟨r, hr, hbound⟩ := h (s.sup id + 1)
  have hs : s ⊆ Finset.Ico 0 r := by
    intro i hi
    have hi' : i ≤ s.sup id := Finset.le_sup (f := id) hi
    exact Finset.mem_Ico.mpr ⟨Nat.zero_le _, by omega⟩
  let z' : ℕ → 𝕜 := fun i => if i ∈ s then z i else 0
  have hv : ∑ i ∈ s, z i • b i = vec b z' 0 r := by
    apply Finset.sum_subset_zero_on_sdiff hs
    · intro i hi
      simp [z', (Finset.mem_sdiff.mp hi).2]
    · intro i hi
      simp [z', hi]
  have hw : (∑ i ∈ s, ‖z i‖ ^ 2) * ‖b 0‖ ^ 2 = energy b z' 0 r := by
    rw [Finset.sum_mul]
    apply Finset.sum_subset_zero_on_sdiff hs
    · intro i hi
      simp [z', (Finset.mem_sdiff.mp hi).2]
    · intro i hi
      simp only [z', ite_eq_left hi, norm_smul, heq i, mul_pow]
  rw [hv, div_mul_eq_mul_div, le_div_iff₀ (by positivity), hw]
  exact hbound z'

end SCSUpdate.Rate
