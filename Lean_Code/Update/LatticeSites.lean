module

public import Lean_Code.Update.LatticeKernel

@[expose] public section

/-!
# Sites and the plateau profile

A coarse block has width 2a. Each side of the origin has three groups
of n such blocks. The first two groups have profile one. The final group
decreases linearly by steps of 1/n. Pair averages and coarse averages both
fix this profile exactly.
-/

noncomputable section
namespace SCSUpdate.Lattice
open Finset ShowcaseProofs.D

def residues (N : ℕ) [NeZero N] : ZMod N ≃ Fin N where
  toFun x := ⟨x.val,x.val_lt⟩
  invFun x := (x.val : ZMod N)
  left_inv x := ZMod.natCast_zmod_val x
  right_inv x := Fin.ext (ZMod.val_natCast_of_lt x.isLt)

namespace Sites

abbrev Block (n : ℕ) := Fin 3 × ZMod 2 × ZMod n
abbrev Within (a : ℕ) := ZMod a × ZMod 2
abbrev Site (n a : ℕ) := Block n × Within a
def width (a : ℕ) := a * 2
def radius (n a : ℕ) := (3 * n) * width a
def size (n a : ℕ) := 8 * radius n a
abbrev Line (n a : ℕ) := ZMod (size n a)

variable {n a : ℕ} [NeZero n] [NeZero a]

lemma radius_pos (n a : ℕ) [NeZero n] [NeZero a] : 0 < radius n a := by
  have := NeZero.pos n
  have := NeZero.pos a
  unfold radius width
  positivity

instance (n a : ℕ) [NeZero n] [NeZero a] : NeZero (size n a) :=
  ⟨(Nat.mul_pos (by decide : 0 < 8) (radius_pos n a)).ne'⟩

lemma card_site (n a : ℕ) [NeZero n] [NeZero a] : Fintype.card (Site n a) = 2 * radius n a := by
  simp [Site, Block, Within, Fintype.card_prod, ZMod.card, radius, width]
  ring

def withinEquiv (a : ℕ) [NeZero a] : Within a ≃ Fin (width a) :=
  ((residues a).prodCongr (residues 2)).trans finProdFinEquiv

def orderEquiv (n a : ℕ) [NeZero n] [NeZero a] : Site n a ≃ ZMod 2 × Fin (radius n a) where
  toFun x := (x.1.2.1, finProdFinEquiv (finProdFinEquiv (x.1.1, residues n x.1.2.2),
    withinEquiv a x.2))
  invFun y :=
    let z := (finProdFinEquiv (m := 3*n) (n := width a)).symm y.2
    let u := (finProdFinEquiv (m := 3) (n := n)).symm z.1
    ((u.1,y.1,(residues n).symm u.2),(withinEquiv a).symm z.2)
  left_inv x := by simp
  right_inv y := by
    simp only [Equiv.apply_symm_apply, Prod.mk.eta]
    exact Prod.ext rfl ((finProdFinEquiv (m := 3*n) (n := width a)).apply_symm_apply y.2)

def index (x : Site n a) := (orderEquiv n a x).2.val

lemma index_formula (x : Site n a) :
    index x = (withinEquiv a x.2).val + width a * (x.1.2.2.val + n * x.1.1.val) := by
  change (finProdFinEquiv (finProdFinEquiv (x.1.1, residues n x.1.2.2),
    withinEquiv a x.2)).val = _
  rw [finProdFinEquiv_apply_val, finProdFinEquiv_apply_val]
  rfl

lemma index_lt (x : Site n a) : index x < radius n a := (orderEquiv n a x).2.isLt

def digit (x : Site n a) : ℤ :=
  if x.1.2.1 = 0 then (index x : ℤ) + 1 else -((index x : ℤ) + 1)

def position (x : Site n a) : Line n a := (digit x : Line n a)

lemma digit_mag (x : Site n a) : (digit x).natAbs = index x + 1 := by
  unfold digit
  split <;> omega

lemma digit_bound (x : Site n a) : (digit x).natAbs ≤ radius n a := by
  rw [digit_mag]
  exact index_lt x

lemma position_val (x : Site n a) : (position x).valMinAbs = digit x := by
  have := digit_bound x
  have := radius_pos n a
  rw [ZMod.valMinAbs_spec]
  refine ⟨rfl, ?_⟩
  unfold size
  rw [Set.mem_Ioc]
  omega

lemma position_ne_zero (x : Site n a) : position x ≠ 0 := by
  rw [ne_eq, ← ZMod.valMinAbs_eq_zero, position_val]
  have := digit_mag x
  omega

lemma position_inj : Function.Injective (position (n := n) (a := a)) := by
  intro x y he
  have hd := congrArg ZMod.valMinAbs he
  rw [position_val, position_val] at hd
  apply (orderEquiv n a).injective
  apply Prod.ext
  · change x.1.2.1 = y.1.2.1
    unfold digit at hd
    split_ifs at hd with hx hy hz
    · exact hx.trans hy.symm
    · omega
    · omega
    · have h₁ : ∀ i : ZMod 2, i ≠ 0 → i = 1 := by decide
      exact (h₁ _ hx).trans (h₁ _ hz).symm
  · apply Fin.ext
    have hm := congrArg Int.natAbs hd
    rw [digit_mag, digit_mag] at hm
    exact Nat.add_right_cancel hm

lemma position_range (z : Line n a) :
    (∃ x : Site n a, position x = z) ↔ z ≠ 0 ∧ z.valMinAbs.natAbs ≤ radius n a := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨position_ne_zero x, by rw [position_val]; exact digit_bound x⟩
  rintro ⟨hz, hmag⟩
  have hn := mt (ZMod.valMinAbs_eq_zero z).mp hz
  let i : Fin (radius n a) := ⟨z.valMinAbs.natAbs - 1, by omega⟩
  let u : ZMod 2 := if 0 < z.valMinAbs then 0 else 1
  obtain ⟨x, hx⟩ := (orderEquiv n a).surjective (u,i)
  have he : x.1.2.1 = u := congrArg Prod.fst hx
  have hi : index x = z.valMinAbs.natAbs - 1 := congrArg (fun t => t.2.val) hx
  refine ⟨x, ZMod.injective_valMinAbs ?_⟩
  rw [position_val, digit, he, hi]
  by_cases hp : 0 < z.valMinAbs
  · simp only [u, ite_eq_left hp, ite_true]
    omega
  · simp only [u, ite_eq_right hp, one_ne_zero, ite_false]
    omega

def plateau (n : ℕ) (u : Block n) : ℝ :=
  if u.1 = 2 then ((n - u.2.2.val : ℕ) : ℝ) / n else 1

def profile (x : Site n a) := plateau n x.1

def reach (a n i : ℕ) := width a * (2 * n + i + 1)

omit [NeZero n] [NeZero a] in
lemma reach_bound {i : ℕ} (hi : i < n) : reach a n i ≤ radius n a := by
  unfold reach radius
  rw [mul_comm (3*n)]
  exact Nat.mul_le_mul_left _ (by omega)

omit [NeZero a] in
lemma profile_range (x : Site n a) : 0 ≤ profile x ∧ profile x ≤ 1 := by
  have hn := NeZero.pos n
  unfold profile plateau
  split
  · refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
    exact_mod_cast Nat.sub_le n _
  · norm_num

lemma index_in_reach (x : Site n a) (i : ℕ) :
    index x < reach a n i ↔ x.1.2.2.val + n * x.1.1.val < 2 * n + i + 1 := by
  have h := (withinEquiv a x.2).isLt
  rw [index_formula, reach]
  constructor
  · intro h'
    by_contra! h''
    have := Nat.mul_le_mul_left (width a) h''
    omega
  · intro h'
    have h'' := Nat.mul_le_mul_left (width a) h'
    rw [Nat.mul_succ] at h''
    omega

def score (n a h : ℕ) : ℕ := ((range n).filter (fun i => h ≤ reach a n i)).card

def bar (z : Line n a) : ℝ := (score n a z.valMinAbs.natAbs : ℝ) / n

omit [NeZero a] in
lemma bar_zero : bar (0 : Line n a) = 1 := by
  have hn := NeZero.pos n
  simp [bar, score, (show (n:ℝ) ≠ 0 by positivity)]

omit [NeZero n] [NeZero a] in
lemma bar_vanish {z : Line n a} (hz : radius n a < z.valMinAbs.natAbs) : bar z = 0 := by
  have he : ((range n).filter (fun i => z.valMinAbs.natAbs ≤ reach a n i)) = ∅ := by
    refine filter_eq_empty_iff.mpr fun i hi => ?_
    exact not_le.mpr ((reach_bound (mem_range.mp hi)).trans_lt hz)
  simp [bar, score, he]

lemma bar_position (x : Site n a) : bar (position x) = profile x := by
  have hx := x.1.2.2.val_lt
  have hn := NeZero.pos n
  rw [bar, position_val, digit_mag, score]
  simp only [← Nat.lt_iff_add_one_le, index_in_reach]
  unfold profile plateau
  split
  · next h =>
      have he : ((range n).filter (fun i =>
          x.1.2.2.val + n * x.1.1.val < 2*n+i+1)) = Ico x.1.2.2.val n := by
        ext i
        simp only [mem_filter, mem_range, mem_Ico, h]
        norm_num
        omega
      rw [he, Nat.card_Ico]
  · next h =>
      have hm : x.1.1.val ≤ 1 := by
        have hne : x.1.1.val ≠ 2 := fun hh => h (Fin.ext hh)
        omega
      have hh := Nat.mul_le_mul_left n hm
      rw [filter_true_of_mem (by intro i _; omega), card_range, div_self (by positivity)]

omit [NeZero n] in
lemma score_inc (u v : ℕ) : score n a u ≤ score n a v + (v-u) := by
  let T (a' : ℕ) := (range n).filter (fun i => a' ≤ reach a n i)
  have he : Function.Injective (reach a n) := by
    intro i j h
    have := NeZero.pos a
    unfold reach width at h
    exact Nat.add_left_cancel (Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_left (by positivity) h))
  have hs : ((T u \ T v).image (reach a n)) ⊆ Ico u v := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
    obtain ⟨hi₀, hi₁⟩ := mem_sdiff.mp hi
    obtain ⟨hi₂, hi₃⟩ := mem_filter.mp hi₀
    exact mem_Ico.mpr ⟨hi₃, lt_of_not_ge (fun h => hi₁ (mem_filter.mpr ⟨hi₂,h⟩))⟩
  have hc := card_le_card hs
  rw [card_image_of_injective _ he, Nat.card_Ico] at hc
  change (T u).card ≤ (T v).card + _
  rw [← card_sdiff_add_card_inter (T u) (T v)]
  exact (add_le_add hc (card_le_card inter_subset_right)).trans_eq (add_comm _ _)

lemma bar_shift (j : ℤ) (hj : 2*j.natAbs < size n a) (z : Line n a) :
    |bar (z-(j:Line n a)) - bar z| ≤ (j.natAbs:ℝ) / n := by
  have ht : (j : Line n a).valMinAbs = j := by
    rw [ZMod.valMinAbs_spec]
    exact ⟨rfl, by rw [Set.mem_Ioc]; omega⟩
  have h₁ : (z-(j:Line n a)).valMinAbs.natAbs ≤ z.valMinAbs.natAbs + j.natAbs := by
    rw [sub_eq_add_neg]
    refine (ZMod.natAbs_valMinAbs_add_le _ _).trans ((Int.natAbs_add_le _ _).trans_eq ?_)
    rw [ZMod.natAbs_valMinAbs_neg, ht]
  have h₂ : z.valMinAbs.natAbs ≤ (z-(j:Line n a)).valMinAbs.natAbs + j.natAbs := by
    have he := (ZMod.natAbs_valMinAbs_add_le (z-(j:Line n a)) (j:Line n a)).trans (Int.natAbs_add_le _ _)
    rwa [sub_add_cancel, ht] at he
  rw [bar, bar, ← sub_div, abs_div, Nat.abs_cast]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have h₃ := score_inc (n := n) (a := a) (z-(j:Line n a)).valMinAbs.natAbs z.valMinAbs.natAbs
  have h₄ := score_inc (n := n) (a := a) z.valMinAbs.natAbs (z-(j:Line n a)).valMinAbs.natAbs
  rw [abs_le]
  constructor <;> first | rw [neg_le_sub_iff_le_add] | rw [sub_le_iff_le_add]
  all_goals exact_mod_cast (by omega)

lemma bar_move {p : ℝ} (hp : 0 < p) {H : ℕ} (h : 2*H < size n a)
    (j : ℤ) (hj : |(j : ℝ)| ≤ H) :
    countNorm p (Kernel.move 1 j (bar (n := n) (a := a)) - bar) ≤
      ((H : ℝ) / n) * (size n a : ℝ) ^ p⁻¹ := by
  have hj' : j.natAbs ≤ H := by
    have h' : |j| ≤ (H:ℤ) := by exact_mod_cast hj
    rw [abs_le] at h'
    omega
  have he : countNorm p (((H : ℝ) / n) • (fun _ : Line n a => (1:ℝ))) =
      ((H:ℝ) / n) * (size n a : ℝ) ^ p⁻¹ := by
    rw [countNorm_smul hp, countNorm_one, ZMod.card, Real.norm_of_nonneg (by positivity)]
  rw [← he]
  apply countNorm_mono hp
  intro z
  rw [Pi.sub_apply, Kernel.move_apply, one_zpow, one_mul, Pi.smul_apply, smul_eq_mul, mul_one,
    Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  exact (bar_shift j (by omega) z).trans (div_le_div_of_nonneg_right
    (by exact_mod_cast hj') (by positivity))

lemma bar_flat {p : ℝ} (hp : 1 ≤ p) {H : ℕ} (h : 2*H < size n a) (hH : 0 < H) :
    countNorm p (Kernel.conv H (bar (n := n) (a := a))) ≤
      2 * (((H : ℝ) / n) * (size n a : ℝ) ^ p⁻¹) :=
  Kernel.conv_flat hp hH _ (bar_move (zero_lt_one.trans_le hp) h)

end Sites
end SCSUpdate.Lattice
