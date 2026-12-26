module

public import Lean_Code.Update.Semantics
public import Lean_Code.Basis.Perturbation
public import Lean_Code.ShowcaseProofs.A.Obstruction

@[expose] public section

/-! No lower ℓ² bound for a basis of translates. Only the abstract Hilbert estimate
for consecutive cuts is needed to deduce the two rate assertions. -/
noncomputable section
open MeasureTheory Filter StructuredBases ShowcaseProofs
open scoped ENNReal Topology
namespace SCSUpdate
variable {𝕜 : Type} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

def Separated (a : ℕ → ℝ) : Prop := ∃ d > 0, ∀ i j, i ≠ j → d ≤ |a i - a j|

theorem Shifts.separated {b : B 𝕜 p} {a : ℕ → ℝ} {g : ℝ → 𝕜}
    (h : Shifts b g a) (hf : p < ∞) : Separated a := by
  let v := h.memLp.toLp g
  have he : (v : ℝ → 𝕜) =ᵐ[volume] g := h.memLp.coeFn_toLp
  have hv := (isTranslateBasis_iff (g := v)).mp (h.congr he.symm)
  have heq (i : ℕ) : ‖b i‖ = ‖v‖ := by rw [hv, norm_translate]
  have hc : 0 < ‖v‖ := by rw [← heq 0]; exact norm_pos_iff.mpr (basis_ne_zero b 0)
  have hK : 0 < K b := lt_of_lt_of_le zero_lt_one (one_le_nnnormProjBound b)
  let C := 2*K b / ‖v‖
  have hC : 0 < C := by unfold C; positivity
  obtain ⟨d, hd, hsmall⟩ := Metric.continuousAt_iff.mp
    (show ContinuousAt (fun t => ShowcaseProofs.translate t v) 0 from
      (continuous_translate hf.ne v).continuousAt) (1/C) (by positivity)
  refine ⟨d, hd, fun i j hij => le_of_not_gt fun hnear => ?_⟩
  have lower : (1 : ℝ) ≤ C * ‖b i - b j‖ := by
    have hc' : ‖b.coord i‖ ≤ C := norm_coord_le b hc (fun k => (heq k).ge)
      ((K_le_iff b _).mp le_rfl) i
    have hi := ((b.coord i).le_opNorm (b i - b j)).trans
      (mul_le_mul_of_nonneg_right hc' (norm_nonneg _))
    simpa [map_sub, coord_apply_basis, hij] using hi
  rw [← norm_translate (-a j), ShowcaseProofs.translate_sub, hv i, hv j, ShowcaseProofs.translate_add, ShowcaseProofs.translate_add,
    neg_add_cancel, ShowcaseProofs.translate_zero, ← dist_eq_norm, ← sub_eq_neg_add] at lower
  have upper := hsmall (show dist (a i - a j) 0 < d by simpa [Real.dist_eq] using hnear)
  rw [ShowcaseProofs.translate_zero] at upper
  exact ((lt_div_iff₀ hC).mp upper).not_ge (by rwa [mul_comm])

/-- This lower Riesz inequality allows arbitrary common norm and arbitrary order. -/
def LowerTwo (b : B 𝕜 2) : Prop :=
  ∃ D : ℝ, 0 ≤ D ∧ ∀ (s : Finset ℕ) (z : ℕ → 𝕜),
    ∑ i ∈ s, ‖z i‖^2 ≤ D * ‖∑ i ∈ s, z i • b i‖^2

private theorem finite_tail {f : ℕ → ℝ} (hf : Summable f) (h0 : ∀ i, 0 ≤ f i)
    {s : Finset ℕ} {N : ℕ} (hs : ∀ i ∈ s, N ≤ i) :
    ∑ i ∈ s, f i ≤ ∑' k, f (k+N) := by
  let I := s.image (fun i => i-N)
  have hi : Set.InjOn (fun i => i-N) (↑s : Set ℕ) := by
    intro i hu j hv he
    have hi := hs i hu
    have hj := hs j hv
    change i - N = j - N at he
    omega
  refine le_trans ?_ (((summable_nat_add_iff N).mpr hf).sum_le_tsum I (fun i _ => h0 _))
  unfold I
  rw [Finset.sum_image hi]
  exact Finset.sum_le_sum (fun i hit => by rw [Nat.sub_add_cancel (hs i hit)])

theorem Shifts.noLowerTwo {b : B 𝕜 2} {a : ℕ → ℝ} {g : ℝ → 𝕜}
    (h : Shifts b g a) : ¬ LowerTwo b := by
  rintro ⟨D, hD, hbound⟩
  obtain ⟨d, hd, hsep⟩ := h.separated (by norm_num)
  let I := Set.Ico 0 (0+d/2)
  let R := restrictLp (𝕜 := 𝕜) (p := 2) I
  let f (i : ℕ) := ‖R (b i)‖^2
  have hs : Summable f := by
    have ht := summable_localMass (p := 2) (by norm_num) (by norm_num) (h.memLp.toLp g)
      a b (h.congr h.memLp.coeFn_toLp.symm) hsep 0
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using ht
  have hlim := (tendsto_sum_nat_add f).const_mul D
  rw [mul_zero] at hlim
  obtain ⟨N, hN⟩ := ((tendsto_order.mp hlim).2 (1/4) (by norm_num)).exists
  refine no_contracting_restriction_tail (by norm_num) (by norm_num) b N
    (show (0 : ℝ) < 0+d/2 by linarith) (show (1:ℝ)/2 < 1 by norm_num) ?_
  intro s z hsz
  let x := ∑ i ∈ s, z i • b i
  have hsum : ‖R x‖ ≤ ∑ i ∈ s, ‖z i‖ * ‖R (b i)‖ := by
    unfold x
    rw [map_sum]
    simpa only [map_smul, norm_smul] using norm_sum_le s (fun i => R (z i • b i))
  have small : D * (∑ i ∈ s, f i) ≤ 1/4 :=
    (mul_le_mul_of_nonneg_left (finite_tail hs (fun i => sq_nonneg _) hsz) hD).trans hN.le
  apply le_of_sq_le_sq _ (by positivity)
  calc
    ‖R x‖^2 ≤ (∑ i ∈ s, ‖z i‖ * ‖R (b i)‖)^2 := pow_le_pow_left₀ (norm_nonneg _) hsum _
    _ ≤ (∑ i ∈ s, ‖z i‖^2) * (∑ i ∈ s, f i) :=
      Finset.sum_mul_sq_le_sq_mul_sq s _ (fun i => ‖R (b i)‖)
    _ ≤ (D * ‖x‖^2) * (∑ i ∈ s, f i) :=
      mul_le_mul_of_nonneg_right (hbound s z) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    _ = D * (∑ i ∈ s, f i) * ‖x‖^2 := by ring
    _ ≤ 1/4 * ‖x‖^2 := mul_le_mul_of_nonneg_right small (sq_nonneg _)
    _ = (1/2 * ‖x‖)^2 := by ring

/-- T1–T2. Only a lower estimate is needed. No hypothesis about translations. -/
def CutEstimate : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (b : B 𝕜 2), (∀ i, ‖b i‖ = ‖b 0‖) →
    ((∃ (M : ℝ) (N : ℕ), ∀ n ≥ N,
      (Real.log ((n : ℝ)+2))^2 * (‖b.proj (n+1)‖-1) ≤ M) ∨
     (∃ t : ℝ, 0 < t ∧ Summable (fun n : ℕ => (‖b.proj (n+1)‖-1)^t))) →
    LowerTwo b

theorem projection_rate_of (cut : CutEstimate) : Goal.projection_rate := by
  intro 𝕜 i g a b h
  have heq : ∀ i, ‖b i‖ = ‖b 0‖ := by
    have hv := (isTranslateBasis_iff (g := h.memLp.toLp g)).mp (h.congr h.memLp.coeFn_toLp.symm)
    intro i
    rw [hv i, hv 0, norm_translate, norm_translate]
  have bad := fun hcut => h.noLowerTwo (cut 𝕜 b heq hcut)
  constructor
  · apply (limsup_ofReal_eq_top _).mpr
    intro M N
    by_contra! hbounded
    exact bad (Or.inl ⟨M, N, hbounded⟩)
  · intro t ht
    refine (powerSum_eq_top (fun n => sub_nonneg.mpr (one_le_norm_proj b (Nat.succ_pos n))) t).mpr ?_
    exact fun hs => bad (Or.inr ⟨t, ht, hs⟩)

end SCSUpdate
