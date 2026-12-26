module

public import Lean_Code.Update.SharpModelErrors

@[expose] public section

/-!
# Punctured embedding into the cyclic group

The compact embedding starts at the negative endpoint and crosses the
origin with no gap. Moving the positive half by one site then produces
the punctured embedding. Regular averages respect the compact embedding.
-/

noncomputable section
set_option autoImplicit false
open Finset
open scoped InnerProductSpace
namespace SCSUpdate.SharpModel.Cycle
open SCSUpdate.Lattice SCSUpdate.Lattice.Kernel Scalar SCSUpdate.SharpModel.Dyadic

variable {Q N L n : ℕ} [NeZero Q]

def insertAt (p : Fin N → ZMod Q) : Vec N →ₗ[ℝ] Arr Q where
  toFun x z := ∑ i, if p i = z then x i else 0
  map_add' x y := by
    funext j
    simp only [Pi.add_apply, PiLp.add_apply, ite_add_zero, sum_add_distrib]
  map_smul' t x := by
    funext j
    simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum,
      mul_ite, mul_zero]

omit [NeZero Q] in
theorem insert_apply (p : Fin N → ZMod Q) (x : Vec N) (z : ZMod Q) :
    insertAt p x z = ∑ i, if p i = z then x i else 0 := rfl

variable {p : Fin N → ZMod Q}

omit [NeZero Q] in
theorem insert_point (hp : Function.Injective p) (x : Vec N) (i : Fin N) :
    insertAt p x (p i) = x i := by
  simp [insert_apply, hp.eq_iff]

omit [NeZero Q] in
theorem insert_other {z : ZMod Q} (hp : z ∉ Set.range p) (x : Vec N) :
    insertAt p x z = 0 := by
  rw [insert_apply]
  refine sum_eq_zero fun i _ => ite_eq_right (fun hi => hp ⟨i, hi⟩)

theorem insert_dot (p : Fin N → ZMod Q) (x : Vec N) (f : Arr Q) :
    ∑ z, insertAt p x z * f z = ∑ i, x i * f (p i) := by
  simp only [insert_apply, sum_mul]
  rw [sum_comm]
  simp [ite_mul]

theorem insert_inner (p : Fin N → ZMod Q) (x : Vec N) (f : Arr Q) :
    ⟪vec (insertAt p x), vec f⟫_ℝ =
      ⟪x, (WithLp.toLp 2 fun i => f (p i) : Vec N)⟫_ℝ := by
  rw [vec_inner, insert_dot, PiLp.inner_apply]
  simp only [Real.inner_apply]

theorem insert_norm (hp : Function.Injective p) (x : Vec N) :
    countNorm 2 (insertAt p x) = ‖x‖ := by
  rw [← vec_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, insert_inner, ← real_inner_self_eq_norm_sq x]
  simp only [insert_point hp]

def Respects (p : Fin N → ZMod Q) (L : ℕ) : Prop :=
  ∀ i j, i.val / L = j.val / L → (p i).val / L = (p j).val / L

theorem map_cell (hL : 0 < L) (hd : L ∣ N) (hd' : L ∣ Q)
    (hp : Function.Injective p) (h : Respects p L) (i : Fin N) :
    (cell N L (i.val / L)).image (fun j => (idx Q).symm (p j)) = cell Q L ((p i).val / L) := by
  apply eq_of_subset_of_card_le
  · intro j hj
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hj
    exact mem_cell.mpr (h k i (mem_cell.mp hk))
  · rw [card_image_of_injective _ (show Function.Injective (fun j => (idx Q).symm (p j)) from (idx Q).symm.injective.comp hp),
      cell_card_at hL hd i, show (cell Q L ((p i).val / L)).card = L from
        cell_card_at hL hd' ((idx Q).symm (p i))]


theorem proj_restrict (hL : 0 < L) (hd : L ∣ N) (hd' : L ∣ Q)
    (hp : Function.Injective p) (h : Respects p L) (x : Arr Q) :
    (WithLp.toLp 2 (fun i => proj L x (p i)) : Vec N) =
      C L (WithLp.toLp 2 fun i => x (p i)) := by
  apply PiLp.ext
  intro i
  simp only [C_apply, proj_apply, ← map_cell hL hd hd' hp h i]
  rw [sum_image (show Set.InjOn (fun j => (idx Q).symm (p j)) _ from
    ((idx Q).symm.injective.comp hp).injOn)]
  simp

theorem proj_insert (hL : 0 < L) (hd : L ∣ N) (hd' : L ∣ Q)
    (hp : Function.Injective p) (h : Respects p L) (x : Vec N) :
    proj L (insertAt p x) = insertAt p (C L x) := by
  apply_fun vec
  · apply ext_inner_right ℝ
    intro y
    rw [vec_proj, C_symm]
    have hproj := vec_proj (arr y) (L := L)
    rw [vec_arr] at hproj
    rw [← hproj, insert_inner, proj_restrict hL hd hd' hp h, ← vec_arr y, insert_inner, C_symm]
    simp
  · exact Function.LeftInverse.injective (show Function.LeftInverse arr (vec (Q := Q)) from arr_vec)

def compactPos (Q n : ℕ) (i : Fin (2*n)) : ZMod Q := i.val - (n : ZMod Q)

def punctured (Q n : ℕ) (i : Fin (2*n)) : ZMod Q :=
  compactPos Q n i + if i.val < n then 0 else 1

omit [NeZero Q] in
theorem compact_inj (hQ : 2*n < Q) : Function.Injective (compactPos Q n) := by
  intro i j he
  have hh : (i.val : ZMod Q) = j.val := sub_left_inj.mp he
  have h := congrArg ZMod.val hh
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (i.isLt.trans hQ),
    Nat.mod_eq_of_lt (j.isLt.trans hQ)] at h
  exact Fin.ext h

omit [NeZero Q] in
theorem compact_value (hQ : 2*n < Q) (i : Fin (2*n)) :
    (compactPos Q n i).val = if i.val < n then (Q-n)+i.val else i.val-n := by
  unfold compactPos
  split
  · have he : (i.val : ZMod Q) - n = ((Q-n+i.val : ℕ) : ZMod Q) := by
      rw [Nat.cast_add, Nat.cast_sub (by omega : n ≤ Q), ZMod.natCast_self]
      abel
    rw [he, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  · rw [← Nat.cast_sub (by omega : n ≤ i.val), ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]


omit [NeZero Q] in
theorem punctured_value (hQ : 2*n < Q) (i : Fin (2*n)) :
    (punctured Q n i).val = if i.val < n then (Q-n)+i.val else i.val+1-n := by
  rw [punctured]
  split
  · rw [add_zero, compact_value hQ, ite_eq_left (by assumption)]
  · have he : compactPos Q n i + 1 = ((i.val + 1 - n : ℕ) : ZMod Q) := by
      rw [compactPos, Nat.cast_sub (by omega : n ≤ i.val+1), Nat.cast_add, Nat.cast_one]
      abel
    rw [he, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

omit [NeZero Q] in
theorem punctured_inj (hQ : 2*n < Q) : Function.Injective (punctured Q n) := by
  intro i j he
  have hh := congrArg ZMod.val he
  rw [punctured_value hQ i, punctured_value hQ j] at hh
  split_ifs at hh <;> omega

omit [NeZero Q] in
theorem punctured_ne_zero (hQ : 2*n < Q) (i : Fin (2*n)) : punctured Q n i ≠ 0 := by
  intro he
  have hh := congrArg ZMod.val he
  rw [punctured_value hQ i, ZMod.val_zero] at hh
  split at hh <;> omega

theorem punctured_valMin (hQ : 2*n < Q) (i : Fin (2*n)) :
    (punctured Q n i).valMinAbs =
      if i.val < n then (i.val:ℤ)-n else (i.val:ℤ)+1-n := by
  rw [ZMod.valMinAbs_spec]
  unfold punctured compactPos
  split
  · refine ⟨?_, ?_⟩
    · simp
    · rw [Set.mem_Ioc]; omega
  · refine ⟨?_, ?_⟩
    · push_cast
      abel
    · rw [Set.mem_Ioc]; omega

theorem punctured_radius (hQ : 2*n < Q) (i : Fin (2*n)) :
    (punctured Q n i).valMinAbs.natAbs ≤ n := by
  rw [punctured_valMin hQ]
  split <;> omega


theorem punctured_range (hQ : 2*n < Q) (z : ZMod Q) :
    z ∈ Set.range (punctured Q n) ↔ z ≠ 0 ∧ z.valMinAbs.natAbs ≤ n := by
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨punctured_ne_zero hQ i, punctured_radius hQ i⟩
  · rintro ⟨hz, hu⟩
    have hne : z.valMinAbs ≠ 0 := by
      intro he
      have hh := ZMod.coe_valMinAbs z
      rw [he, Int.cast_zero] at hh
      exact hz hh.symm
    let i : Fin (2*n) := ⟨if z.valMinAbs < 0 then n - z.valMinAbs.natAbs
        else n + z.valMinAbs.natAbs - 1, by split <;> omega⟩
    have he : (punctured Q n i).valMinAbs = z.valMinAbs := by
      rw [punctured_valMin hQ]
      unfold i
      simp only
      split_ifs <;> omega
    use i
    simpa only [ZMod.coe_valMinAbs] using congrArg (fun t : ℤ => (t : ZMod Q)) he


theorem respects_half (hL : 0 < L) (hd : L ∣ n) {i j : Fin (2*n)}
    (he : i.val / L = j.val / L) : i.val < n ↔ j.val < n := by
  have hh (a : ℕ) : a < n ↔ a / L < n / L := by
    rw [Nat.div_lt_iff_lt_mul hL, Nat.div_mul_cancel hd]
  rw [hh i.val, hh j.val, he]

omit [NeZero Q] in
theorem compact_respects (hQ : 2*n < Q) (hL : 0 < L) (hd : L ∣ n) (hd' : L ∣ Q) :
    Respects (compactPos Q n) L := by
  intro i j he
  simp only [compact_value hQ i, compact_value hQ j, respects_half hL hd he]
  split
  · have hdQ : L ∣ Q - n := Nat.dvd_sub hd' hd
    obtain ⟨k, hk⟩ := hdQ
    rw [hk, Nat.mul_add_div hL, Nat.mul_add_div hL, he]
  · have hh (a : Fin (2*n)) (ha : ¬ a.val < n) :
        a.val / L = n / L + (a.val-n)/L := by
      conv_lhs => rw [← Nat.add_sub_of_le (Nat.le_of_not_gt ha)]
      nth_rw 1 [← Nat.div_mul_cancel hd, mul_comm, Nat.mul_add_div hL]
    have hi := (respects_half hL hd he).not.mpr (by assumption)
    rw [hh i hi, hh j (by assumption)] at he
    exact Nat.add_left_cancel he

def part (s : Bool) (x : Vec (2*n)) : Vec (2*n) :=
  WithLp.toLp 2 fun i => if (decide (i.val < n)) = s then x i else 0

theorem part_apply (s : Bool) (x : Vec (2*n)) (i : Fin (2*n)) :
    part s x i = if (decide (i.val < n)) = s then x i else 0 := rfl

theorem part_norm (s : Bool) (x : Vec (2*n)) : ‖part s x‖ ≤ ‖x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  refine sum_le_sum fun i _ => ?_
  rw [part_apply]
  split
  · exact le_rfl
  · rw [norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact sq_nonneg _

theorem part_proj (hL : 0 < L) (hd : L ∣ n) (s : Bool) (x : Vec (2*n)) :
    part s (C L x) = C L (part s x) := by
  apply PiLp.ext
  intro i
  have h (j : Fin (2*n)) (hj : j ∈ cell (2*n) L (i.val/L)) :
      part s x j = if (decide (i.val < n)) = s then x j else 0 := by
    simp only [part_apply, respects_half hL hd (mem_cell.mp hj)]
  rw [part_apply, C_apply, C_apply, sum_congr rfl h]
  split <;> simp

omit [NeZero Q] in
theorem insert_split (x : Vec (2*n)) :
    insertAt (punctured Q n) x =
      insertAt (compactPos Q n) (part true x) + move 1 1 (insertAt (compactPos Q n) (part false x)) := by
  funext z
  rw [Pi.add_apply, move_apply_one, Int.cast_one, insert_apply, insert_apply, insert_apply,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hi : i.val < n
  · simp [part_apply, punctured, hi]
  · simp [part_apply, punctured, hi, eq_sub_iff_add_eq]

end SCSUpdate.SharpModel.Cycle
