module

public import Lean_Code.Update.LatticeSiteOps
public import Lean_Code.Update.LatticeReadings

@[expose] public section

/-!
# Coarse recovery on each axis

The averaging error on a block of width w is bounded by 2w²/H.
We fix w before the growth parameter, so this estimate suffices.
-/

noncomputable section
namespace SCSUpdate.Lattice
open Finset
namespace Sites

variable {n a H : ℕ} [NeZero n] [NeZero a] {p : ℝ}

def coarseR : Op (Site n a) (Site n a) where
  toFun x t := (Fintype.card (Within a) : ℝ)⁻¹ * ∑ u, x (t.1,u)
  map_add' x y := by funext t; simp [sum_add_distrib, mul_add]
  map_smul' t x := by funext j; simp [← mul_sum, mul_left_comm]

lemma card_within (a : ℕ) [NeZero a] : Fintype.card (Within a) = width a := by
  simp [Within, width, ZMod.card]

def insertAt (s : ZMod 2) (u : Within a) (j : Fin 3 × ZMod n) : Site n a :=
  ((j.1,s,j.2),u)

omit [NeZero n] [NeZero a] in
lemma insertAt_injective (s : ZMod 2) (u : Within a) :
    Function.Injective (insertAt (n := n) s u) := by
  intro i j h
  exact Prod.ext (congrArg (fun t => t.1.1) h) (congrArg (fun t => t.1.2.2) h)

def slice (s : ZMod 2) (u v : Within a) (x : Site n a → ℝ) : Line n a → ℝ :=
  push (position ∘ insertAt s v) (x ∘ insertAt s u)

lemma slice_norm (hp : 0 < p) (s : ZMod 2) (u v : Within a) (x : Site n a → ℝ) :
    countNorm p (slice s u v x) ≤ countNorm p x := by
  rw [slice, push_norm hp (position_inj.comp (insertAt_injective _ _))]
  exact pull_norm hp (insertAt_injective s u) x

def step (s : ZMod 2) (u v : Within a) : ℤ :=
  if s = 0 then ((withinEquiv a v).val : ℤ) - (withinEquiv a u).val
  else ((withinEquiv a u).val : ℤ) - (withinEquiv a v).val

omit [NeZero n] in
lemma step_bound (s : ZMod 2) (u v : Within a) : |(step s u v : ℝ)| ≤ width a := by
  have hu := (withinEquiv a u).isLt
  have hv := (withinEquiv a v).isLt
  exact_mod_cast (show |step s u v| ≤ (width a:ℤ) by rw [abs_le]; unfold step; split <;> omega)

lemma step_position (s : ZMod 2) (u v : Within a) (j : Fin 3 × ZMod n) :
    position (insertAt s u j) + (step s u v : Line n a) = position (insertAt s v j) := by
  unfold position
  rw [← Int.cast_add]
  congr 1
  simp only [digit, index_formula, insertAt, step]
  split <;> push_cast <;> ring

lemma slice_move (s : ZMod 2) (u v : Within a) (x : Site n a → ℝ) :
    slice s u v x = Kernel.move 1 (step s u v) (slice s u u x) := by
  funext z
  simp only [Kernel.move_apply, one_zpow, one_mul, slice, push, LinearMap.coe_mk,
    AddHom.coe_mk, Function.comp_apply]
  apply sum_congr rfl
  intro j _
  simp only [eq_sub_iff_add_eq, step_position]

def sliceEquiv (n a : ℕ) : ZMod 2 × Within a × (Fin 3 × ZMod n) ≃ Site n a where
  toFun p := insertAt p.1 p.2.1 p.2.2
  invFun x := (x.1.2.1,x.2,x.1.1,x.1.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

lemma put_slices (x : Site n a → ℝ) : put x = ∑ s, ∑ u, slice s u u x := by
  funext z
  change (∑ i, if position i = z then x i else 0) = _
  rw [← (sliceEquiv n a).sum_comp, Fintype.sum_prod_type]
  simp only [Finset.sum_apply]
  apply sum_congr rfl
  intro s _
  rw [Fintype.sum_prod_type]
  rfl

lemma coarse_slices (s : ZMod 2) (u : Within a) (x : Site n a → ℝ) :
    slice s u u (coarseR x) = (width a : ℝ)⁻¹ • ∑ v, slice s v u x := by
  have he : (coarseR x) ∘ insertAt s u =
      (width a : ℝ)⁻¹ • ∑ v, (x ∘ insertAt s v) := by
    funext j
    simp only [Function.comp_apply, coarseR, insertAt, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
      LinearMap.coe_mk, AddHom.coe_mk, card_within]
  simp only [slice, he, map_smul, map_sum]

lemma put_coarse_diff (x : Site n a → ℝ) :
    put (coarseR x) - put x =
      (width a : ℝ)⁻¹ • ∑ s, ∑ u, ∑ v, (slice s v u x - slice s v v x) := by
  have hw : (width a:ℝ) ≠ 0 := by
    have := NeZero.pos a
    unfold width
    positivity
  rw [put_slices, put_slices x, ← sum_sub_distrib, Finset.smul_sum]
  refine sum_congr rfl fun s _ => ?_
  simp only [coarse_slices, sum_sub_distrib]
  rw [sum_const, card_univ, card_within, ← Nat.cast_smul_eq_nsmul ℝ, smul_sub,
    inv_smul_smul₀ hw, Finset.smul_sum]

lemma coarse_avg_error (hp : 1 ≤ p) (hH : 0 < H) (x : Site n a → ℝ) :
    countNorm p (Kernel.avg 1 H (put (coarseR x) - put x)) ≤
      (2 * (width a : ℝ)^2 / H) * countNorm p x := by
  have hp0 := zero_lt_one.trans_le hp
  have hw : (0:ℝ) < width a := by
    have := NeZero.pos a
    unfold width
    positivity
  let T : Op (Line n a) (Line n a) := Kernel.avg 1 H
  let E := (width a : ℝ) * (H:ℝ)⁻¹ * countNorm p x
  have h (s : ZMod 2) (u v : Within a) : countNorm p (T (slice s v u x - slice s v v x)) ≤ E := by
    rw [slice_move s v u x, map_sub]
    unfold T
    rw [Kernel.avg_one_comm]
    exact (Kernel.avg_move hp (by simp : |(1:ℝ)| = 1) hH _ _).trans
      (mul_le_mul (mul_le_mul_of_nonneg_right (step_bound _ _ _) (by positivity))
        (slice_norm hp0 _ _ _ _) (countNorm_nonneg _ _) (by positivity))
  change countNorm p (T _) ≤ _
  rw [put_coarse_diff, map_smul, countNorm_smul hp0, Real.norm_of_nonneg (by positivity)]
  simp only [map_sum]
  calc
    _ ≤ (width a : ℝ)⁻¹ * ∑ _s : ZMod 2, ∑ _u : Within a, ∑ _v : Within a, E := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (countNorm_sum_le hp _ _).trans (sum_le_sum fun s _ => ?_)
      refine (countNorm_sum_le hp _ _).trans (sum_le_sum fun u _ => ?_)
      exact (countNorm_sum_le hp _ _).trans (sum_le_sum fun v _ => h s u v)
    _ = _ := by
      simp only [sum_const, card_univ, card_within, ZMod.card, nsmul_eq_mul, Nat.cast_ofNat, E]
      field_simp

end Sites
end SCSUpdate.Lattice
