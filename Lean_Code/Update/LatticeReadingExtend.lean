module

public import Lean_Code.Update.LatticeReadingProduct

@[expose] public section

/-! Extend a real comparison to complex inputs. This incurs a factor two
on the upper estimate only. The reconstruction identity is retained on
the full complex space by linearity. -/
noncomputable section
set_option autoImplicit false

open Finset
namespace SCSUpdate.Lattice
namespace Readings

variable {I I' J J' : Type} {p C : ℝ} {R : Readings I} {A : Op I J}

def lift (x : I → ℝ) : I → ℂ := fun i => x i
def re (x : I → ℂ) : I → ℝ := fun i => (x i).re
def im (x : I → ℂ) : I → ℝ := fun i => (x i).im

theorem re_smul (t : ℂ) (x : I → ℂ) :
    re (t • x) = t.re • re x - t.im • im x := by
  funext i
  exact Complex.mul_re t (x i)

theorem im_smul (t : ℂ) (x : I → ℂ) :
    im (t • x) = t.re • im x + t.im • re x := by
  funext i
  exact Complex.mul_im t (x i)

def extend (A : Op I J) : COp I J where
  toFun x j := Complex.mk (A (re x) j) (A (im x) j)
  map_add' x y := by
    have hr : re (x + y) = re x + re y := by funext i; rfl
    have hi : im (x + y) = im x + im y := by funext i; rfl
    funext j
    rw [hr, hi, map_add, map_add]
    rfl
  map_smul' t x := by
    funext j
    rw [re_smul, im_smul, map_sub, map_add, map_smul, map_smul, map_smul, map_smul]
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]

theorem extend_lift (A : Op I J) (x : I → ℝ) : extend A (lift x) = lift (A x) := by
  funext i
  change Complex.mk (A x i) (A 0 i) = _
  rw [map_zero]
  rfl

theorem extend_single [DecidableEq I] (A : Op I J) (i : I) (j : J) :
    extend A (Pi.single i 1) j = (A (Pi.single i 1) j : ℂ) := by
  have he : (Pi.single i (1 : ℂ)) = lift (Pi.single i 1) := by
    funext k
    by_cases h : k = i <;> simp [lift,h]
  rw [he, extend_lift]
  rfl

theorem split (x : I → ℂ) : x = lift (re x) + Complex.I • lift (im x) := by
  funext i
  change x i = ((x i).re : ℂ) + Complex.I * ((x i).im : ℂ)
  rw [mul_comm Complex.I, Complex.re_add_im]

theorem norm_lift [Fintype I] (p : ℝ) (x : I → ℝ) : countNorm p (lift x) = countNorm p x := by
  simp [countNorm,lift]

theorem norm_re [Fintype J] (A : Op I J) (hp : 0 < p) (x : I → ℂ) :
    countNorm p (A (re x)) ≤ countNorm p (extend A x) :=
  countNorm_mono hp fun j => by
    rw [Real.norm_eq_abs]
    exact Complex.abs_re_le_norm (extend A x j)

theorem norm_im [Fintype J] (A : Op I J) (hp : 0 < p) (x : I → ℂ) :
    countNorm p (A (im x)) ≤ countNorm p (extend A x) :=
  countNorm_mono hp fun j => by
    rw [Real.norm_eq_abs]
    exact Complex.abs_im_le_norm (extend A x j)

section Observation
variable [Fintype I] [Fintype J]

theorem Observe.upper_complex (h : R.Observe p C A) (hp : 1 ≤ p) (hc : 0 ≤ C) (x : I → ℂ) :
    countNorm p (R.read p x) ≤ 2 * C * countNorm p (extend A x) := by
  have hp0 := zero_lt_one.trans_le hp
  conv_lhs => rw [split x, map_add, map_smul]
  refine (countNorm_add_le hp _ _).trans ?_
  rw [countNorm_smul hp0, Complex.norm_I, one_mul, two_mul, add_mul]
  exact add_le_add
    ((h.upper (re x)).trans (mul_le_mul_of_nonneg_left (norm_re A hp0 x) hc))
    ((h.upper (im x)).trans (mul_le_mul_of_nonneg_left (norm_im A hp0 x) hc))

theorem Observe.inverse_complex (h : R.Observe p C A) :
    ∃ D : COp R.Out J, (∀ y, countNorm p (D y) ≤ C * countNorm p y) ∧
      D.comp (R.read p) = extend A := by
  obtain ⟨D,hd,hi⟩ := h.inverse
  refine ⟨D,hd,?_⟩
  have he (x : I → ℝ) : D (R.read p (lift x)) = lift (A x) := hi x
  apply LinearMap.ext
  intro x
  rw [split x, LinearMap.comp_apply, map_add, map_smul, map_add, map_smul, he, he,
    map_add, map_smul, extend_lift, extend_lift]

theorem Observe.mono {D : ℝ} (h : R.Observe p C A) (hcd : C ≤ D) : R.Observe p D A := by
  obtain ⟨L,hl,hi⟩ := h.inverse
  exact ⟨fun x => (h.upper x).trans (mul_le_mul_of_nonneg_right hcd (countNorm_nonneg _ _)),
    L, fun x => (hl x).trans (mul_le_mul_of_nonneg_right hcd (countNorm_nonneg _ _)), hi⟩

end Observation

section Products

theorem extend_pair [Fintype I] [Fintype I'] (A : Op I J) (B : Op I' J') :
    ComplexOps.pair (extend A) (extend B) = extend (Lattice.pair A B) := by
  classical
  apply ComplexOps.op_ext
  intro i
  funext j
  rw [ComplexOps.pair_single, extend_single, extend_single, extend_single,
    Lattice.pair_single, Complex.ofReal_mul]

theorem extend_tensor {d : ℕ} {I J : Fin d → Type}
    [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] (A : ∀ i, Op (I i) (J i)) :
    ComplexOps.tensor (fun i => extend (A i)) = extend (Lattice.tensor A) := by
  apply ComplexOps.op_ext
  intro x
  funext y
  rw [ComplexOps.tensor_single, extend_single, Lattice.tensor_single, Complex.ofReal_prod]
  exact prod_congr rfl fun i _ => extend_single _ _ _

end Products
end Readings
end SCSUpdate.Lattice
