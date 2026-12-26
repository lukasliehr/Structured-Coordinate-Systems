module

public import Lean_Code.ShowcaseProofs.D.FiniteArrayDuality
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-! Whole-period boxes used in the inner and outer boundary-layer truncations. -/

noncomputable section
open Finset

namespace ShowcaseProofs.D

def finiteGridResidue (L : ℕ) {k : ℕ} (x : Fin k → ℤ) : Fin k → ZMod L :=
  fun i => (x i : ZMod L)

@[simp] theorem finiteGridResidue_sub (L : ℕ) {k : ℕ} (x y : Fin k → ℤ) :
    finiteGridResidue L (x - y) = finiteGridResidue L x - finiteGridResidue L y := by
  funext i
  exact Int.cast_sub _ _

def finiteGridTileEntry (k L n : ℕ) [NeZero L] (a : ℤ) :
    ((Fin k → Fin n) × (Fin k → ZMod L)) ↪ (Fin k → ℤ) where
  toFun z i := ((z.2 i).val : ℤ) + L * (a + (z.1 i).val)
  inj' x y h := by
    have hv (i : Fin k) :
        ((x.2 i).val : ℤ) + L * (a + (x.1 i).val) =
          ((y.2 i).val : ℤ) + L * (a + (y.1 i).val) := congrFun h i
    have hz (i : Fin k) : x.2 i = y.2 i := by
      have hx : (((x.2 i).val + (L : ℤ) * (a + (x.1 i).val) : ℤ) : ZMod L) = x.2 i :=
        (ZMod.intCast_eq_iff L _ _).mpr ⟨_, rfl⟩
      have hy : (((y.2 i).val + (L : ℤ) * (a + (y.1 i).val) : ℤ) : ZMod L) = y.2 i :=
        (ZMod.intCast_eq_iff L _ _).mpr ⟨_, rfl⟩
      rw [hv i, hy] at hx
      exact hx.symm
    refine Prod.ext (funext fun i => Fin.ext ?_) (funext hz)
    have hi := hv i
    rw [hz i] at hi
    have hmul : (L : ℤ) * (a + (x.1 i).val) = L * (a + (y.1 i).val) := by omega
    have hL : (L : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne L
    have hq := mul_left_cancel₀ hL hmul
    omega

def finiteGridTiles (k L n : ℕ) [NeZero L] (a : ℤ) : Finset (Fin k → ℤ) :=
  univ.map (finiteGridTileEntry k L n a)

@[simp] theorem finiteGridResidue_tileEntry {k L n : ℕ} [NeZero L] (a : ℤ)
    (z : (Fin k → Fin n) × (Fin k → ZMod L)) :
    finiteGridResidue L (finiteGridTileEntry k L n a z) = z.2 := by
  funext i
  exact (ZMod.intCast_eq_iff L _ _).mpr ⟨_, rfl⟩

theorem mem_finiteGridTiles {k L n : ℕ} [NeZero L] {a : ℤ} {x : Fin k → ℤ} :
    x ∈ finiteGridTiles k L n a ↔ ∀ i, (L : ℤ) * a ≤ x i ∧ x i < L * (a + n) := by
  have hL : (0 : ℤ) < L := by exact_mod_cast NeZero.pos L
  constructor
  · intro hx i
    rcases mem_map.mp hx with ⟨z, _, rfl⟩
    change (L : ℤ) * a ≤ (z.2 i).val + L * (a + (z.1 i).val) ∧
      ((z.2 i).val : ℤ) + L * (a + (z.1 i).val) < L * (a + (n : ℤ))
    have hz : ((z.2 i).val : ℤ) < L := by exact_mod_cast ZMod.val_lt (z.2 i)
    have hc : ((z.1 i).val : ℤ) + 1 ≤ n := by exact_mod_cast (z.1 i).isLt
    constructor
    · have hm := mul_le_mul_of_nonneg_left
        (show a ≤ a + ((z.1 i).val : ℤ) by omega) hL.le
      omega
    · have hm := mul_le_mul_of_nonneg_left
        (show a + ((z.1 i).val : ℤ) + 1 ≤ a + n by omega) hL.le
      rw [mul_add, mul_one] at hm
      omega
  · intro hx
    let u (i : Fin k) := (x i : ZMod L)
    have hr (i : Fin k) : ∃ c : ℤ, x i = (u i).val + (L : ℤ) * c :=
      (ZMod.intCast_eq_iff L _ _).mp rfl
    choose c hc using hr
    have hc₁ (i : Fin k) : a ≤ c i := by
      by_contra! hh
      have hm := mul_le_mul_of_nonneg_left (show c i + 1 ≤ a by omega) hL.le
      rw [mul_add, mul_one] at hm
      have hv : ((u i).val : ℤ) < L := by exact_mod_cast ZMod.val_lt (u i)
      have hn := (hx i).1
      rw [hc i] at hn
      omega
    have hc₂ (i : Fin k) : c i < a + n := by
      by_contra! hh
      have hm := mul_le_mul_of_nonneg_left hh hL.le
      have hn := (hx i).2
      rw [hc i] at hn
      omega
    let z (i : Fin k) : Fin n := ⟨(c i - a).toNat, by have := hc₁ i; have := hc₂ i; omega⟩
    refine mem_map.mpr ⟨(z, u), mem_univ _, funext fun i => ?_⟩
    change ((u i).val : ℤ) + L * (a + (z i).val) = x i
    rw [hc i, show a + ((z i).val : ℤ) = c i by
      dsimp only [z]
      have := hc₁ i
      omega]

theorem sum_finiteGridTiles {k L n : ℕ} [NeZero L] (a : ℤ)
    {A : Type*} [AddCommMonoid A] (f : (Fin k → ZMod L) → A) :
    (∑ x ∈ finiteGridTiles k L n a, f (finiteGridResidue L x)) =
      (n ^ k) • ∑ v : Fin k → ZMod L, f v := by
  rw [finiteGridTiles, sum_map]
  simp only [finiteGridResidue_tileEntry, ← univ_product_univ, sum_product,
    sum_const, card_univ, Fintype.card_fun, Fintype.card_fin]

theorem finiteGridTiles_interior {k L n d : ℕ} [NeZero L] {l j : Fin k → ℤ}
    (hl : l ∈ finiteGridTiles k L n 0) (hj : ∀ i, |j i| ≤ (d : ℤ)) :
    l - j ∈ finiteGridTiles k L (n + 2 * d) (-(d : ℤ)) := by
  rw [mem_finiteGridTiles] at hl ⊢
  intro i
  have hL : (1 : ℤ) ≤ L := by exact_mod_cast NeZero.pos L
  have hd : (d : ℤ) ≤ L * (d : ℤ) := by
    simpa using mul_le_mul_of_nonneg_right hL (Int.natCast_nonneg d)
  have hl₀ := (hl i).1
  have hl₁ := (hl i).2
  have hj₀ := (abs_le.mp (hj i)).1
  have hj₁ := (abs_le.mp (hj i)).2
  change (L : ℤ) * 0 ≤ l i at hl₀
  change l i < (L : ℤ) * (0 + n) at hl₁
  change (L : ℤ) * (-d) ≤ l i - j i ∧ l i - j i < L * (-d + ((n + 2 * d : ℕ) : ℤ))
  push_cast
  rw [show -(d : ℤ) + ((n : ℤ) + 2 * d) = n + d by ring, mul_add, mul_neg]
  simp only [mul_zero, zero_add] at hl₀ hl₁
  omega

end ShowcaseProofs.D
