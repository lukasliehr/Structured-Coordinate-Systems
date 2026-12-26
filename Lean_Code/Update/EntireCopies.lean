module

public import Lean_Code.Update.EntireSeed

@[expose] public section

/-! Estimates for a positive sum of separated translates. The unweighted
sum is uniformly bounded because at most one translate is near its center.
Jensen's inequality then controls the weighted Lᵗ norm by the coefficient
ℓᵗ norm, using only the integral of the center. -/

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace SCSUpdate.Density.Entire
variable {even : Bool} {N n : ℕ} {a t p B ε : ℝ} {c z : Fin N → ℝ}

theorem jensen_bound (ht : 1 ≤ t) (u : Fin N → ℝ) (hu : ∀ i, 0 < u i)
    (huB : ∑ i, u i ≤ B) (hc : ∀ i, 0 ≤ c i) :
    (∑ i, c i * u i) ^ t ≤ (∑ i, c i ^ t * u i) * B ^ (t-1) := by
  have ht0 := zero_lt_one.trans_le ht
  cases isEmpty_or_nonempty (Fin N) with
  | inl he => simp [Real.zero_rpow ht0.ne']
  | inr hne =>
    let S := ∑ i, u i
    have hs : 0 < S := Finset.sum_pos (fun i _ => hu i) Finset.univ_nonempty
    have h := (convexOn_rpow ht).map_sum_le (t := Finset.univ)
      (w := fun i => u i / S) (p := c) (fun i _ => div_nonneg (hu i).le hs.le)
      (by rw [← Finset.sum_div]; exact div_self hs.ne') (fun i _ => hc i)
    have h' : ((∑ i, c i * u i) / S) ^ t ≤ (∑ i, c i ^ t * u i) / S := by
      simpa only [smul_eq_mul, div_mul_eq_mul_div, mul_comm (u _), ← Finset.sum_div] using h
    have hcu := Finset.sum_nonneg (s := Finset.univ) fun i _ => mul_nonneg (hc i) (hu i).le
    rw [Real.div_rpow hcu hs.le] at h'
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hs.le huB (sub_nonneg.mpr ht))
      (Finset.sum_nonneg fun i _ => mul_nonneg (Real.rpow_nonneg (hc i) _) (hu i).le))
    rw [Real.rpow_sub_one hs.ne', ← mul_div_assoc]
    exact (div_le_div_iff₀ (by positivity) hs).mp h' |> fun h => (le_div_iff₀ hs).mpr h

namespace Seed
variable (T : Seed even)

def copies (c z : Fin N → ℝ) : Raw := fun x => ∑ i, c i * T.v (x - z i)
def copiesF (c z : Fin N → ℝ) : ℂ → ℂ := fun x => ∑ i, (c i : ℂ) * T.F (x - z i)

theorem regular_copies (hc : ∀ i, 0 ≤ c i) (z : Fin N → ℝ) :
    Regular (T.copiesF c z) (T.copies c z) := by
  have h := Regular.sum fun i => (T.good.shift (z i)).scale (hc i)
  convert h using 1 <;> funext x <;> simp only [copiesF, copies, Finset.sum_apply]

theorem copies_nonneg (hc : ∀ i, 0 ≤ c i) (z : Fin N → ℝ) (x : ℝ) :
    0 ≤ T.copies c z x := (T.regular_copies hc z).nonneg _

theorem copies_sum (hB : ∀ x, ‖T.v x‖ ≤ B) (hB0 : 0 ≤ B) (N : ℕ) :
    ∃ R : ℝ, 0 < R ∧ ∀ z : Fin N → ℝ, (∀ i j, i ≠ j → R < |z i-z j|) →
      ∀ x : ℝ, ∑ i, T.v (x-z i) ≤ B+1 := by
  let δ := 1/((N:ℝ)+1)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨M,hM⟩ := T.good.tail δ hd
  refine ⟨2 * |M| + 1, by positivity, fun z hz x => ?_⟩
  have far (i) (hi : M < |x - z i|) : T.v (x-z i) ≤ δ :=
    (Real.le_norm_self _).trans (hM _ hi)
  have small : ∑ _ : Fin N, δ ≤ 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, δ]
    rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity), one_mul]
    linarith
  by_cases h : ∃ i, |x-z i| ≤ M
  · obtain ⟨i,hi⟩ := h
    have hle (j : Fin N) : T.v (x-z j) ≤ (if i=j then B else 0) + δ := by
      by_cases he : i=j
      · rw [ite_eq_left he]
        exact ((Real.le_norm_self _).trans (hB _)).trans (le_add_of_nonneg_right hd.le)
      rw [ite_eq_right he, zero_add]
      apply far
      have hh := abs_sub_le (z i) x (z j)
      rw [abs_sub_comm (z i) x] at hh
      linarith [hz _ _ he, le_abs_self M]
    refine (Finset.sum_le_sum (fun j _ => hle j)).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
    exact add_le_add le_rfl small
  · push Not at h
    exact (Finset.sum_le_sum fun i _ => far i (h i)).trans
      (small.trans (le_add_of_nonneg_left hB0))

theorem copies_lp (ht : 1 ≤ t) (hc : ∀ i, 0 ≤ c i) (hu : ∀ x, ∑ i, T.v (x-z i) ≤ B)
    (he : 0 < ε)
    (hsmall : (∑ i, c i ^ t) * (∫ x, T.v x) * B ^ (t-1) ≤ ε ^ t) :
    eLpNorm (T.copies c z) (.ofReal t) volume ≤ .ofReal ε := by
  have ht0 := zero_lt_one.trans_le ht
  have hv := (T.regular_copies hc z).all.atReal ht
  have hi (i : Fin N) : Integrable (fun x => c i ^ t * T.v (x-z i)) :=
    (T.good.integrable.comp_sub_right _).const_mul _
  have h : ∫ x, ‖T.copies c z x‖ ^ t ≤ ε ^ t := by
    have hm : Integrable (fun x => (∑ i, c i ^ t * T.v (x-z i)) * B^(t-1)) :=
      (integrable_finsetSum _ (fun i _ => hi i)).mul_const _
    refine (integral_mono (integrable_power hv ht0) hm (fun x => ?_)).trans ?_
    · rw [Real.norm_of_nonneg (T.copies_nonneg hc z x)]
      exact jensen_bound ht _ (fun _ => T.pos _) (hu x) hc
    · rw [integral_mul_const, integral_finsetSum _ (fun i _ => hi i)]
      simp_rw [integral_const_mul, integral_sub_right_eq_self, ← Finset.sum_mul]
      exact hsmall
  apply ep_bound hv
  rw [power_formula hv ht0]
  exact (Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)
    h (inv_nonneg.mpr ht0.le)).trans_eq (Real.rpow_rpow_inv he.le ht0.ne')

theorem copies_disk (hc : ∀ i, 0 ≤ c i) (R : ℝ) (he : 0 < ε) :
    ∃ M : ℝ, ∀ z : Fin N → ℝ, (∀ i, M < |z i|) → ∀ u : ℂ, ‖u‖ ≤ R → ‖T.copiesF c z u‖ ≤ ε := by
  let S := ∑ i, c i
  have hs : 0 ≤ S := Finset.sum_nonneg fun i _ => hc i
  obtain ⟨M,hM⟩ := T.good.escape R (ε/(S+1)) (by positivity)
  refine ⟨M, fun z hz u hu => (norm_sum_le _ _).trans ?_⟩
  have h (i : Fin N) : ‖(c i : ℂ) * T.F (u-z i)‖ ≤ c i * (ε/(S+1)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc i)]
    exact mul_le_mul_of_nonneg_left (hM _ (hz i) u hu) (hc i)
  refine (Finset.sum_le_sum (fun i _ => h i)).trans ?_
  rw [← Finset.sum_mul, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  change S * ε ≤ _
  linarith

theorem copies_small (ht : 1 ≤ t) (R : ℝ) (he : 0 < ε) :
    ∃ η > 0, ∀ (N : ℕ) (c : Fin N → ℝ), (∀ i, 0 ≤ c i) → (∑ i, c i ^ t) < η →
    ∃ M > 0, ∀ z : Fin N → ℝ, (∀ i, M < |z i|) → (∀ i j, i ≠ j → M < |z i-z j|) →
      (∀ u : ℂ, ‖u‖ ≤ R → ‖T.copiesF c z u‖ ≤ ε) ∧ (∀ x, ‖T.copies c z x‖ ≤ ε) ∧
      eLpNorm (T.copies c z) (.ofReal t) volume ≤ .ofReal ε := by
  obtain ⟨B,hB,hv⟩ := T.good.bounded
  let A := (∫ x, T.v x) * (B+1)^(t-1)
  have hA : 0 ≤ A := mul_nonneg (integral_nonneg T.good.nonneg) (by positivity)
  let η := min ((ε/(B+1))^t) (ε^t/(A+1))
  refine ⟨η, by unfold η; positivity, ?_⟩
  intro N c hc hsmall
  have hsum : 0 ≤ ∑ i, c i ^ t :=
    Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hc i) _
  obtain ⟨M,hM,hdi⟩ := T.copies_sum hv hB.le N
  obtain ⟨L,hL⟩ := T.copies_disk hc R he
  refine ⟨max M L, lt_max_of_lt_left hM, ?_⟩
  intro z hz hsep
  have hnear := hdi z (fun i j h => (max_lt_iff.mp (hsep i j h)).1)
  refine ⟨hL z (fun i => (max_lt_iff.mp (hz i)).2), fun x => ?_,
    T.copies_lp ht hc hnear he ?_⟩
  · have hci (i : Fin N) : c i ≤ ε/(B+1) := by
      rw [← Real.rpow_le_rpow_iff (hc i) (by positivity) (zero_lt_one.trans_le ht)]
      exact (Finset.single_le_sum (f := fun i => c i ^ t)
        (fun i _ => Real.rpow_nonneg (hc i) _) (Finset.mem_univ _)).trans
        (hsmall.le.trans (min_le_left _ _))
    rw [Real.norm_of_nonneg (T.copies_nonneg hc z x)]
    refine (Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hci i)
      (T.good.nonneg (x-z i)))).trans ?_
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (hnear x) (by positivity : 0 ≤ ε/(B+1))).trans_eq
      (div_mul_cancel₀ _ (by positivity))
  · have h := (le_div_iff₀ (by positivity : 0 < A+1)).mp (hsmall.le.trans (min_le_right _ _))
    rw [mul_assoc]
    change _ * A ≤ _
    linarith

end Seed
end SCSUpdate.Density.Entire
