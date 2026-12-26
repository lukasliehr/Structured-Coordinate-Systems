module

public import Lean_Code.Update.SharpModelAverage

@[expose] public section

/-!
# Concrete pair and triple readings

Each exceptional coordinate gets two plateau partners with unit phases
summing to the negative of its profile value. Every remaining pair uses
opposite unit phases. Permutations act only on the plateau coordinates.
-/

noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace

namespace SCSUpdate.SharpModel.Triples

def phase (a : ℝ) (b : Bool) : ℂ :=
  ⟨-a/2, if b then Real.sqrt (1 - (a/2)^2) else -Real.sqrt (1 - (a/2)^2)⟩

theorem phase_unit {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (b : Bool) :
    ‖phase a b‖ = 1 := by
  obtain ⟨ha, ha'⟩ := ha
  have he := Real.sq_sqrt (by nlinarith : 0 ≤ 1 - (a/2)^2)
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [Complex.sq_norm, Complex.normSq_apply]
  cases b <;> simp only [phase, Bool.false_eq_true, ite_false, ite_true] <;> linarith

theorem phase_sum (a : ℝ) : phase a true + phase a false = -(a : ℂ) := by
  apply Complex.ext <;> simp [phase]

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq I] [DecidableEq J] [DecidableEq K]

abbrev Signal (J K : Type) := EuclideanSpace ℂ (J ⊕ K)

def β (b : J → ℝ) : J ⊕ K → ℝ := Sum.elim b (fun _ => 0)

def atom (b : J → ℝ) (u : (J ⊕ K) × Bool) : Signal J K :=
  EuclideanSpace.single u.1 (phase (β b u.1) u.2)

def exceptional (j : J) : Signal J K := EuclideanSpace.single (Sum.inl j) 1

omit [Fintype I] [DecidableEq I] [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K] in
theorem β_bound (b : J → ℝ) (hb : ∀ j, b j ∈ Set.Icc (0 : ℝ) 1) (r : J ⊕ K) :
    β b r ∈ Set.Icc (0 : ℝ) 1 := by
  cases r
  · exact hb _
  · exact ⟨le_rfl, zero_le_one⟩

omit [Fintype J] [Fintype K] in
theorem add_pair (b : J → ℝ) (k : K) :
    atom b (Sum.inr k, true) + atom b (Sum.inr k, false) = 0 := by
  apply PiLp.ext
  intro i
  simp only [atom, EuclideanSpace.single, PiLp.add_apply, PiLp.single_apply, PiLp.zero_apply]
  split <;> simp [phase_sum, β]

omit [Fintype J] [Fintype K] in
theorem add_triple (b : J → ℝ) (j : J) :
    atom b (Sum.inl j, true) + atom b (Sum.inl j, false) =
      -(b j • (exceptional j : Signal J K)) := by
  apply PiLp.ext
  intro i
  simp only [atom, exceptional, EuclideanSpace.single, PiLp.add_apply, PiLp.single_apply,
    PiLp.neg_apply, PiLp.smul_apply]
  split <;> simp [phase_sum, β, Complex.real_smul]

theorem orthogonal (j j' : J) :
    ⟪exceptional j, (exceptional j' : Signal J K)⟫_ℝ = if j = j' then 1 else 0 := by
  rw [PiLp.inner_apply]
  simp only [exceptional, EuclideanSpace.single, PiLp.single_apply]
  rw [Finset.sum_eq_single_of_mem (Sum.inl j) (Finset.mem_univ _)]
  · by_cases h : j = j'
    · subst j'
      simp
    · simp [h]
  · intro i _ hi
    rw [ite_eq_right hi, inner_zero_left]

def rows (e : I ≃ (J ⊕ K) × Bool) (b : J → ℝ) (hb : ∀ j, b j ∈ Set.Icc (0 : ℝ) 1) :
    Rows I J (Signal J K) where
  col i := atom b (e i)
  ex := exceptional
  β := b
  beta := hb
  unit i := by
    rw [atom, EuclideanSpace.single, PiLp.norm_single]
    exact phase_unit (β_bound b hb _) _
  orth := orthogonal
  vanish := by
    rw [Equiv.sum_comp e (atom b), Fintype.sum_prod_type, Fintype.sum_sum_type]
    simp only [Fintype.sum_bool, add_pair, add_triple, Finset.sum_neg_distrib,
      Finset.sum_const_zero, add_zero, neg_add_cancel]


/-- Unit phases may all be replaced by one to get the same upper bound. -/
def synth (e : I ≃ (J ⊕ K) × Bool) (ω : I → ℂ) (x : I → ℝ) (y : J → ℝ) : Signal J K :=
  ∑ i, x i • EuclideanSpace.single (e i).1 (ω i) + ∑ j, y j • exceptional j

omit [DecidableEq I] in
theorem synth_apply (e : I ≃ (J ⊕ K) × Bool) (ω : I → ℂ) (x : I → ℝ) (y : J → ℝ)
    (g : J ⊕ K) :
    synth e ω x y g =
      (x (e.symm (g, true))) • ω (e.symm (g, true)) +
      (x (e.symm (g, false))) • ω (e.symm (g, false)) + (β y g : ℂ) := by
  have he : ∑ i, x i • EuclideanSpace.single (e i).1 (ω i) =
      ∑ u : (J ⊕ K) × Bool, x (e.symm u) • EuclideanSpace.single u.1 (ω (e.symm u)) := by
    refine Fintype.sum_equiv e _ _ fun i => ?_
    rw [e.symm_apply_apply]
  rw [synth, he, Fintype.sum_prod_type, ← PiLp.proj_apply (𝕜 := ℝ)]
  simp only [map_add, map_sum, Fintype.sum_bool, map_smul, PiLp.proj_apply, exceptional,
    EuclideanSpace.single, PiLp.single_apply, smul_ite, smul_zero, Finset.sum_add_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  cases g <;> simp [β, Complex.real_smul]

omit [DecidableEq I] in
theorem synth_bound (e : I ≃ (J ⊕ K) × Bool) (ω : I → ℂ) (hω : ∀ i, ‖ω i‖ = 1)
    (x : I → ℝ) (y : J → ℝ) :
    ‖synth e ω x y‖ ^ 2 ≤ 3 * (energy x + energy y) := by
  have hg (g : J ⊕ K) : ‖synth e ω x y g‖ ^ 2 ≤ 3 *
      ((x (e.symm (g, true)))^2 + (x (e.symm (g, false)))^2 + β y g ^ 2) := by
    rw [synth_apply]
    have h (a b c : ℂ) : ‖a + b + c‖^2 ≤ 3 * (‖a‖^2 + ‖b‖^2 + ‖c‖^2) := by
      refine (pow_le_pow_left₀ (norm_nonneg _)
        ((norm_add_le _ _).trans (add_le_add (norm_add_le a b) le_rfl)) 2).trans ?_
      nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖a‖ - ‖c‖), sq_nonneg (‖b‖ - ‖c‖)]
    refine (h _ _ _).trans_eq ?_
    simp only [norm_smul, hω, mul_one, Real.norm_eq_abs, sq_abs, Complex.norm_real]
  have hx : ∑ g : J ⊕ K, ((x (e.symm (g, true)))^2 + (x (e.symm (g, false)))^2) =
      energy x := by
    have hh := Equiv.sum_comp e.symm (fun i => (x i)^2)
    simp only [Fintype.sum_prod_type, Fintype.sum_bool] at hh
    exact hh
  have hy : ∑ g : J ⊕ K, β y g ^ 2 = energy y := by
    simp [Fintype.sum_sum_type, β, energy]
  rw [PiLp.norm_sq_eq_of_L2]
  refine (Finset.sum_le_sum (fun i _ => hg i)).trans_eq ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, hx, hy]

theorem averaged_energy (e : I ≃ (J ⊕ K) × Bool) (b : J → ℝ)
    (hb : ∀ j, b j ∈ Set.Icc (0 : ℝ) 1) (hI : 2 ≤ Fintype.card I)
    (x : I → ℝ) (y : J → ℝ) (hxy : ∑ i, x i + ∑ j, y j = 0) :
    |(Fintype.card (Equiv.Perm I) : ℝ)⁻¹ *
      ∑ π : Equiv.Perm I, ‖synth (π.trans e)
        (fun i => phase (β b (e (π i)).1) (e (π i)).2) x y‖ ^ 2 -
      (energy x + energy y)| ≤
      ((4 * Fintype.card J + 2) / (Fintype.card I : ℝ)) * (energy x + energy y) := by
  have hcard := Fintype.card_congr e
  rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_bool] at hcard
  exact (rows e b hb).averaged_energy hI (by omega) x y hxy

end SCSUpdate.SharpModel.Triples
