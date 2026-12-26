module

public import Lean_Code.Update.SharpExpansion

@[expose] public section

/-! Quadratic comparison in the exterior cells. Only the off-diagonal terms
inside one cell can contribute an error. -/
noncomputable section
open MeasureTheory Filter Finset
open scoped ENNReal InnerProductSpace Topology
open SchauderTranslates.LpConstruction (norm_finset_sum_rpow)
namespace SCSUpdate.SharpModel
open Density
variable {r : ℕ}

lemma mix_diagonal (a : Fin r → ℝ) (v : X) (x : Coeff r) :
    |‖mix a v x‖^2 - ‖v‖^2 * ∑ i, x i ^ 2| ≤
      ‖v‖^2 * ∑ i, ∑ j, if i = j then 0 else |x i| * |x j| := by
  let G (i j : Fin r) := x i * (x j * ⟪shift (a j) v, shift (a i) v⟫_ℝ)
  have he (i) : ‖v‖^2 * x i^2 = ∑ j, if i = j then G i j else 0 := by
    simp [G]
    ring
  have hh : ‖mix a v x‖^2 = ∑ i, ∑ j, G i j := by
    simp only [← real_inner_self_eq_norm_sq, mix_apply, sum_inner, inner_sum,
      real_inner_smul_left, real_inner_smul_right, G]
  rw [hh, mul_sum, mul_sum]
  simp_rw [he]
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  by_cases hij : i = j
  · simp [hij]
  simp only [ite_eq_right hij, sub_zero, G, abs_mul]
  have hi := abs_real_inner_le_norm (shift (a j) v) (shift (a i) v)
  simp only [LinearIsometry.norm_map] at hi
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi (abs_nonneg _))
    (abs_nonneg _)).trans_eq (by ring)

lemma abs_sub_of_square {a b ω : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hw : 0 ≤ ω)
    (h : |a^2 - b^2| ≤ ω / 4 * b^2) : |a-b| ≤ ω / 2 * b := by
  rcases hb.eq_or_lt with he|hp
  · subst b
    simp only [zero_pow (by decide : 2 ≠ 0), sub_zero, mul_zero, abs_of_nonneg (sq_nonneg a)] at h
    have := le_antisymm h (sq_nonneg _)
    simp [sq_eq_zero_iff.mp this]
  apply le_of_mul_le_mul_right _ hp
  calc
    _ ≤ |a-b| * (a+b) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    _ = |a^2 - b^2| := by rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg ha hb), mul_comm]
    _ ≤ _ := h.trans (by nlinarith [mul_nonneg hw (sq_nonneg b)])

namespace Discrete
variable (D : Discrete r) (P : Grid D.d →+ ℝ)

def sites : Finset (Grid D.d) := insert 0 ((D.K.support ∪ D.region) ∪ univ.image D.site)

def Separated (B : ℝ) := ∀ i ∈ D.sites, ∀ j ∈ D.sites, i ≠ j → B < |P i - P j|

lemma far {B : ℝ} (hs : D.Separated P B) (i) (hi : i ∈ D.sites) (hi0 : i ≠ 0) :
    B < |P i| := by
  simpa using hs i hi 0 (mem_insert_self _ _) hi0

lemma mem_sites {i} (hi : i ∈ D.region.erase 0) : i ∈ D.sites :=
  mem_insert_of_mem (mem_union_left _ (mem_union_right _ (mem_of_mem_erase hi)))

lemma site_mem (i) : D.site i ∈ D.sites :=
  mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ (mem_univ i)))


variable {v : X} {M T B : ℝ} {l : SignedList r}

lemma exterior_norm (hv : Supported v M) (hl : ∀ i, |l.offset i| ≤ T)
    (hs : D.Separated P B) (hB : 2 * (M+T) ≤ B) (x : Coeff D.n) :
    ‖D.exterior P l v x‖ ^ 2 = ∑ z ∈ D.region.erase 0, ‖D.localWave l v x z‖ ^ 2 := by
  let f (z) := shift (P z) (D.localWave l v x z)
  have hh (z) : ∀ᵐ t, f z t ≠ 0 → P z - (M+T) ≤ t ∧ t ≤ P z + (M+T) :=
    (hv.mix hl (D.cell x z)).right _
  have hd : ∀ i ∈ D.region.erase 0, ∀ j ∈ D.region.erase 0, i ≠ j →
      ∀ᵐ t, f i t = 0 ∨ f j t = 0 := by
    intro i hi j hj hij
    filter_upwards [hh i, hh j] with t hi' hj'
    by_contra! h
    have := hs i (D.mem_sites hi) j (D.mem_sites hj) hij
    exact this.not_ge (abs_le.mpr (by constructor <;> linarith [hi' h.1, hj' h.2]))
  have he := norm_finset_sum_rpow _ f (by norm_num) (by norm_num) hd
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, f, LinearIsometry.norm_map] at he
  exact he

lemma shell (hv : Supported v M) (hl : ∀ i, |l.offset i| ≤ T)
    (hs : D.Separated P B) {R : ℕ} (hB : R + (M+T) ≤ B) :
    ∃ L : ℝ, R < L ∧ ∀ x, ∀ᵐ t, D.exterior P l v x t ≠ 0 → R < |t| ∧ |t| ≤ L := by
  obtain ⟨L,hL⟩ := (D.sites.image P).finite_toSet.isBounded.exists_norm_le
  refine ⟨max (R+1 : ℝ) (L+(M+T)), lt_max_of_lt_left (by linarith), ?_⟩
  intro x
  let f (z) := shift (P z) (D.localWave l v x z)
  have hh (z) : ∀ᵐ t, f z t ≠ 0 → P z - (M+T) ≤ t ∧ t ≤ P z + (M+T) :=
    (hv.mix hl (D.cell x z)).right _
  change ∀ᵐ t, (∑ z ∈ D.region.erase 0, f z) t ≠ 0 → _
  filter_upwards [Lp.coeFn_fun_finsetSum (D.region.erase 0) f, ae_all_iff.mpr hh]
      with t he ht hn
  obtain ⟨z,hz,hne⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ z ∈ D.region.erase 0, f z t ≠ 0
    by rwa [← he])
  have hg := D.far P hs z (D.mem_sites hz) (ne_of_mem_erase hz)
  have hu := hL _ (mem_image_of_mem P (D.mem_sites hz))
  rw [Real.norm_eq_abs] at hu
  constructor
  · by_contra! h
    exact hg.not_ge (abs_le.mpr (by constructor <;> linarith [abs_le.mp h, ht z hne]))
  · exact le_max_of_le_right (abs_le.mpr (by constructor <;> linarith [abs_le.mp hu, ht z hne]))


lemma compare {ω η : ℝ} {m : ℕ} (h : D.Bounds l.sign ‖v‖ ω η m)
    (hw : 0 < ω) (hv : Supported v M) (hl : ∀ i, |l.offset i| ≤ T)
    (hs : D.Separated P B) (hB : 2 * (M+T) ≤ B) (x : Coeff D.n) :
    |Real.sqrt (‖D.exterior P l v x‖ ^ 2 + channelEnergy D.C x) - D.V x| ≤ ω / 2 * D.V x := by
  apply abs_sub_of_square (Real.sqrt_nonneg _) (h.V_nonneg x) hw.le
  rw [Real.sq_sqrt (add_nonneg (sq_nonneg _) (channelEnergy_nonneg _ _))]
  have hh : |‖D.exterior P l v x‖ ^ 2 - ‖v‖ ^ 2 * D.mass x| ≤ ‖v‖ ^ 2 * D.overlap x := by
    rw [D.exterior_norm P hv hl hs hB, mass, overlap, mul_sum, mul_sum, ← sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => mix_diagonal _ _ _)
  have he := hh.trans (h.inactive x)
  exact abs_le.mpr (by constructor <;> linarith [abs_le.mp he, abs_le.mp (h.compare x)])

end Discrete
end SCSUpdate.SharpModel
