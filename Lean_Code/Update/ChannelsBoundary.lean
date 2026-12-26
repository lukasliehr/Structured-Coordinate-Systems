module

public import Lean_Code.Update.ChannelsCube

@[expose] public section

/-! The last face of the free cube has relative mass 1/(d+1). The
side length can be chosen uniformly over a compact set of exponents. -/
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter
open scoped ENNReal Topology
namespace SCSUpdate.Channels

open Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ] {d : ℕ} (C : κ → Channel ι)

def total : ℝ := ∑ k, ∑ _ : (C k).G, (C k).mass

theorem total_weight (d : ℕ) :
    ∑ a : Index C (Cube ι d), weight C a = total C := by
  rw [index_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun g _ => ?_
  simp only [weight, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_div_cancel₀ _ (count_pos (Cube ι d)).ne'

/-- Count a face by simultaneously translating the coordinate labels
through all residues. Both the empty channel family and side one are allowed. -/
theorem face_mass (d : ℕ) (i : ι) :
    ∑ a : Index C (Cube ι d), (if a.2.1 i = Fin.last d then weight C a else 0) =
      total C / (↑(d+1) : ℝ) := by
  let rot (s : Fin (d+1)) : Equiv.Perm (Index C (Cube ι d)) :=
    Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.addRight (fun _ => s)) (Equiv.refl _))
  let F (a : Index C (Cube ι d)) := if a.2.1 i = Fin.last d then weight C a else 0
  have he (a : Index C (Cube ι d)) : ∑ s, F (rot s a) = weight C a := by
    change (∑ s : Fin (d+1), if a.2.1 i + s = Fin.last d then weight C a else 0) = _
    have ht := Equiv.sum_comp (Equiv.addLeft (a.2.1 i))
      (fun t => if t = Fin.last d then weight C a else 0)
    simp at ht
    exact ht
  rw [eq_div_iff (by positivity : (↑(d+1) : ℝ) ≠ 0), mul_comm]
  calc
    _ = ∑ s : Fin (d+1), ∑ a, F (rot s a) := by
      simp only [Equiv.sum_comp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rfl
    _ = _ := by rw [Finset.sum_comm]; simp only [he, total_weight]

omit [Fintype ι] in
theorem side {M τ : ℝ} (hM : 0 < M) (hτ : 0 < τ) {J : Set ℝ} (hJ : IsCompact J) :
    ∃ d : ℕ, ∀ r ∈ J, total C / (↑(d+1) : ℝ) * (2*M)^r ≤ (τ/2)^r := by
  let f (r : ℝ) := total C * (2*M)^r / (τ/2)^r
  have hf : Continuous f :=
    (continuous_const.mul (continuous_const.rpow continuous_id (fun _ => Or.inl (by positivity)))).div
      (continuous_const.rpow continuous_id (fun _ => Or.inl (by positivity))) (fun _ => by positivity)
  obtain ⟨L, hL⟩ := hJ.bddAbove_image hf.continuousOn
  obtain ⟨d,hd⟩ := exists_nat_gt L
  refine ⟨d, fun r hr => ?_⟩
  have hv : f r ≤ (↑(d+1) : ℝ) := (hL (Set.mem_image_of_mem f hr)).trans
    (hd.le.trans (by simp))
  unfold f at hv
  rw [div_le_iff₀ (by positivity)] at hv
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_comm ((τ/2)^r)]
  exact hv

variable {C}

def face (i : ι) (e : Equiv.Perm (Index C (Cube ι d))) (v : Index C (Cube ι d) → ℝ)
    (a : Index C (Cube ι d)) := if (e.symm a).2.1 i = Fin.last d then v a else 0

theorem face_norm (A : Layout (β := Cube ι d) C) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 0 < p.toReal) {M τ : ℝ} (hτ : 0 < τ)
    (hs : total C / (↑(d+1) : ℝ) * (2*M)^p.toReal ≤ (τ/2)^p.toReal)
    (i : ι) (e : Equiv.Perm (Index C (Cube ι d))) (he : ∀ a, weight C (e a) = weight C a)
    (v : Index C (Cube ι d) → ℝ) (hv : ∀ a, |v a| ≤ 2*M) :
    ‖A.write p (face i e v)‖ ≤ τ/2 := by
  rw [← Real.rpow_le_rpow_iff (norm_nonneg _) (by positivity) hp, A.write_norm hp,
    ← Equiv.sum_comp e]
  refine le_trans ?_ hs
  rw [← face_mass C d i, Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [he, face, e.symm_apply_apply]
  by_cases h : a.2.1 i = Fin.last d
  · rw [ite_eq_left h, ite_eq_left h]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) (hv _) hp.le)
      (weight_pos C a).le
  · simp [h, Real.zero_rpow hp.ne']

end SCSUpdate.Channels
