module

public import Lean_Code.Update.ChannelsBasic

@[expose] public section

/-! Synthesis from disjoint finite-measure tiles and the contractive
averaging left inverse. The same sets serve every exponent. -/
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter
open scoped ENNReal Topology
namespace SCSUpdate.Channels

open SchauderTranslates.LpConstruction

structure Tiles (α : Type) (m : α → ℝ) where
  cell : α → Set ℝ
  disjoint : ∀ i j, i ≠ j → Disjoint (cell i) (cell j)
  meas : ∀ i, MeasurableSet (cell i)
  mass : ∀ i, volume (cell i) = ENNReal.ofReal (m i)
  pos : ∀ i, 0 < m i
  step : ∀ i, Step ((cell i).indicator fun _ => 1)

namespace Tiles

variable {α : Type} [Fintype α] {m : α → ℝ} (A : Tiles α m) {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [Fintype α] in
theorem fin (i : α) : volume (A.cell i) ≠ ∞ := by rw [A.mass]; exact ENNReal.ofReal_ne_top

omit [Fintype α] in
theorem real (i : α) : volume.real (A.cell i) = m i := by
  rw [measureReal_def, A.mass, ENNReal.toReal_ofReal (A.pos i).le]

def raw (x : α → ℝ) (t : ℝ) := ∑ i, (A.cell i).indicator (fun _ => x i) t

theorem raw_step (x : α → ℝ) : Step (A.raw x) := by
  have he : A.raw x = ∑ i, x i • ((A.cell i).indicator fun _ => (1 : ℝ)) := by
    funext t
    rw [Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : t ∈ A.cell i <;> simp [h]
  rw [he]
  exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (A.step i))

theorem raw_mem (x : α → ℝ) {i : α} {t : ℝ} (ht : t ∈ A.cell i) : A.raw x t = x i := by
  rw [raw, Finset.sum_eq_single i, Set.indicator_of_mem ht]
  · intro j _ hj
    exact Set.indicator_of_notMem (fun hj' => Set.disjoint_left.mp (A.disjoint _ _ hj) hj' ht) _
  · simp

theorem raw_ne {x : α → ℝ} {t : ℝ} (ht : A.raw x t ≠ 0) : ∃ i, t ∈ A.cell i := by
  by_contra! h
  exact ht (Finset.sum_eq_zero fun i _ => Set.indicator_of_notMem (h i) _)

def atom (p : ℝ≥0∞) (i : α) : L ℝ p := indicatorConstLp p (A.meas i) (A.fin i) (1 : ℝ)

def write (p : ℝ≥0∞) [Fact (1 ≤ p)] : (α → ℝ) →ₗ[ℝ] L ℝ p where
  toFun x := ∑ i, x i • A.atom p i
  map_add' x y := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' t x := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

omit [Fintype α] in
theorem term_ae (p : ℝ≥0∞) (i : α) (c : ℝ) :
    (c • A.atom p i : L ℝ p) =ᵐ[volume] (A.cell i).indicator (fun _ => c) := by
  have ha : A.atom p i =ᵐ[volume] (A.cell i).indicator (fun _ => (1 : ℝ)) := indicatorConstLp_coeFn
  filter_upwards [Lp.coeFn_smul c (A.atom p i), ha] with t ht ht'
  rw [ht, Pi.smul_apply, ht']
  by_cases h : t ∈ A.cell i <;> simp [h]

theorem write_ae (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : α → ℝ) :
    A.write p x =ᵐ[volume] A.raw x := by
  have h : ∀ᵐ t : ℝ, ∀ i, (x i • A.atom p i : L ℝ p) t =
      (A.cell i).indicator (fun _ => x i) t :=
    eventually_all.mpr fun i => A.term_ae p i _
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i => x i • A.atom p i), h] with t ht hh
  exact ht.trans (Finset.sum_congr rfl fun i _ => hh i)

theorem write_norm (hp : 0 < p.toReal) (x : α → ℝ) :
    ‖A.write p x‖ ^ p.toReal = ∑ i, m i * |x i| ^ p.toReal := by
  obtain ⟨h0, hf⟩ := ENNReal.toReal_ne_zero.mp hp.ne'
  change ‖∑ i, x i • A.atom p i‖ ^ p.toReal = _
  rw [norm_finset_sum_rpow _ _ h0 hf]
  · apply Finset.sum_congr rfl
    intro i _
    rw [norm_smul, atom, norm_indicatorConstLp h0 hf, norm_one, one_mul, A.real,
      Real.norm_eq_abs, Real.mul_rpow (abs_nonneg _) (Real.rpow_nonneg (A.pos i).le _), one_div,
      Real.rpow_inv_rpow (A.pos i).le hp.ne', mul_comm]
  · intro i _ j _ hij
    filter_upwards [A.term_ae p i (x i), A.term_ae p j (x j)] with t h₁ h₂
    by_cases h : t ∈ A.cell i
    · exact .inr (h₂.trans (Set.indicator_of_notMem
        (fun h' => Set.disjoint_left.mp (A.disjoint _ _ hij) h h') _))
    · exact .inl (h₁.trans (Set.indicator_of_notMem h _))

def read (p : ℝ≥0∞) [Fact (1 ≤ p)] : L ℝ p →ₗ[ℝ] (α → ℝ) where
  toFun x i := (m i)⁻¹ * ∫ t in A.cell i, x t
  map_add' x y := by
    funext i
    simp only [Pi.add_apply, ← mul_add]
    rw [← integral_add (integrableOn_Lp_of_measure_ne_top x Fact.out (A.fin i))
      (integrableOn_Lp_of_measure_ne_top y Fact.out (A.fin i))]
    exact congrArg ((m i)⁻¹ * ·) (integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_add x y)))
  map_smul' c x := by
    funext i
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    rw [integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_smul c x))]
    simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul]
    ring

omit [Fintype α] in
theorem read_apply (x : L ℝ p) (i : α) :
    A.read p x i = (m i)⁻¹ * ∫ t in A.cell i, x t := rfl

theorem read_write (x : α → ℝ) : A.read p (A.write p x) = x := by
  funext i
  have he : ∫ t in A.cell i, A.write p x t = ∫ _ in A.cell i, x i :=
    setIntegral_congr_ae (A.meas i) ((A.write_ae p x).mono fun _ ht h => ht.trans (A.raw_mem x h))
  rw [read_apply, he, setIntegral_const, A.real, smul_eq_mul, inv_mul_cancel_left₀ (A.pos i).ne']

theorem read_norm (hp : 1 ≤ p.toReal) (x : L ℝ p) :
    ∑ i, m i * |A.read p x i| ^ p.toReal ≤ ‖x‖ ^ p.toReal := by
  have hp0 := zero_lt_one.trans_le hp
  obtain ⟨h0, hf⟩ := ENNReal.toReal_ne_zero.mp hp0.ne'
  have hi := integrable_norm_rpow x h0 hf
  rw [← integral_norm_rpow x h0 hf]
  let V := ⋃ i ∈ (Finset.univ : Finset α), A.cell i
  refine le_trans ?_ (setIntegral_le_integral (s := V) hi
    (Eventually.of_forall fun _ => by positivity))
  rw [show V = _ from rfl, integral_biUnion_finset Finset.univ (s := A.cell)
    (fun i _ => A.meas i) (fun i _ j _ hij => A.disjoint i j hij) (fun _ _ => hi.integrableOn)]
  refine Finset.sum_le_sum fun i _ => ?_
  have hμ : volume (A.cell i) ≠ 0 := by rw [A.mass]; exact (ENNReal.ofReal_pos.mpr (A.pos i)).ne'
  have hj := (convexOn_rpow hp).map_set_average_le
    (Real.continuous_rpow_const hp0.le).continuousOn isClosed_Ici hμ (A.fin i)
    (f := fun t => ‖x t‖) (Eventually.of_forall fun _ => norm_nonneg _)
    (integrableOn_Lp_of_measure_ne_top x Fact.out (A.fin i)).norm hi.integrableOn
  rw [setAverage_eq, setAverage_eq, A.real, smul_eq_mul, smul_eq_mul] at hj
  rw [mul_comm, ← le_div_iff₀ (A.pos i), div_eq_inv_mul]
  refine le_trans (Real.rpow_le_rpow (abs_nonneg _) ?_ hp0.le) hj
  rw [read_apply, abs_mul, abs_of_pos (inv_pos.mpr (A.pos i)), ← Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (inv_nonneg.mpr (A.pos i).le)

end Tiles
end SCSUpdate.Channels
