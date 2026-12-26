module

public import Lean_Code.Update.LatticeInterpolation
public import Lean_Code.ShowcaseProofs.D.FiniteGridCharacterBasis
public import Lean_Code.ShowcaseProofs.D.FiniteGridRealMultiplier

@[expose] public section

/-!
# Multipliers on products of cycles with different lengths

We lift through an arbitrary quotient of the common grid, with all coordinates
of period L. Counting by translation makes the norm factor independent of the
array. The convolution formula shows that the multiplier descends.
-/

noncomputable section
namespace SCSUpdate.Lattice
open Finset ShowcaseProofs.D
open scoped ENNReal ComplexConjugate

section Descent
variable {H G : Type} [AddCommGroup H] [AddCommGroup G] [Fintype H] [Fintype G]
  {π : H →+ G} (hπ : Function.Surjective π)

include hπ in
lemma sum_quotient (f : G → ℝ) :
    (Fintype.card G : ℝ) * (∑ u, f (π u)) = (Fintype.card H : ℝ) * ∑ v, f v := by
  calc
    _ = ∑ v : G, ∑ u, f (π u + v) := by
      rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
      apply sum_congr rfl
      intro v _
      obtain ⟨w, rfl⟩ := hπ v
      simpa only [Equiv.coe_addRight, map_add] using
        (Equiv.sum_comp (Equiv.addRight w) (fun u => f (π u))).symm
    _ = _ := by
      rw [sum_comm, ← nsmul_eq_mul, ← card_univ, ← sum_const]
      exact sum_congr rfl fun u _ => Equiv.sum_comp (Equiv.addLeft (π u)) f

include hπ in
lemma countNorm_descend {p C : ℝ} (hp : 0 < p) (hC : 0 ≤ C) (x y : G → ℂ)
    (h : countNorm p (y ∘ π) ≤ C * countNorm p (x ∘ π)) :
    countNorm p y ≤ C * countNorm p x := by
  rw [countNorm_le_iff hp hC] at h ⊢
  have h' := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) (Fintype.card G))
  simp only [Function.comp_apply] at h'
  rw [sum_quotient hπ (fun i => ‖y i‖ ^ p), mul_left_comm _ (C ^ p),
    sum_quotient hπ (fun i => ‖x i‖ ^ p), mul_left_comm (C ^ p)] at h'
  exact le_of_mul_le_mul_left h' (by positivity)

end Descent

abbrev Symbol (k : ℕ) := C(UnitAddTorus (Fin k), ℂ)
abbrev Grid (k L : ℕ) := Fin k → ZMod L

def Smooth {k : ℕ} (m : Symbol k) : Prop :=
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (m ∘ finiteGridTorusMap)

section Multiplier
variable {k L : ℕ} [NeZero L]

/-- Write the operator on raw arrays, independently of the exponent. -/
def act (m : Symbol k) : Module.End ℂ (Grid k L → ℂ) :=
  let e := finiteLpArrayEquiv (G := Grid k L) (𝕜 := ℂ) (p := 2)
  e.toLinearMap.comp ((finiteGridMultiplier (p := 2) (by norm_num) m).toLinearMap.comp
    e.symm.toLinearMap)

lemma act_apply {m : Symbol k} (hm : Smooth m) (x : Grid k L → ℂ) (u : Grid k L) :
    act m x u = finiteGridCycleConvolve (finiteGridKernel m) x u :=
  finiteGridMultiplier_apply (p := 2) (by norm_num) m (summable_norm_finiteGridKernel m hm)
    (finiteLpArrayEquiv.symm x) u

lemma act_char {m : Symbol k} (hm : Smooth m) (u : Grid k L) :
    act m (finiteGridCharacter u) = m (finiteGridSample u) • finiteGridCharacter u := by
  funext v
  rw [act_apply hm]
  exact finiteGridCycleConvolve_character m hm u v

lemma act_ext {A B : Module.End ℂ (Grid k L → ℂ)}
    (h : ∀ u, A (finiteGridCharacter u) = B (finiteGridCharacter u)) : A = B := by
  apply ((finiteGridCharacterBasis k L (p := 2)).map finiteLpArrayEquiv).ext
  intro u
  rw [Module.Basis.map_apply, finiteGridCharacterBasis_apply, LinearEquiv.apply_symm_apply]
  exact h u

variable {G : Type} [AddCommGroup G] {π : Grid k L →+ G}

/-- Descend using any section. The action after lifting is independent of that choice. -/
def quotientAct (hπ : Function.Surjective π) (m : Symbol k) : Module.End ℂ (G → ℂ) :=
  (LinearMap.funLeft ℂ ℂ (Function.surjInv hπ)).comp
    ((act m).comp (LinearMap.funLeft ℂ ℂ π))

lemma quotientAct_lift (hπ : Function.Surjective π) {m : Symbol k} (hm : Smooth m)
    (x : G → ℂ) :
    (quotientAct hπ m x) ∘ π = act m (x ∘ π) := by
  funext u
  change act m (x ∘ π) (Function.surjInv hπ (π u)) = _
  rw [act_apply hm, act_apply hm]
  unfold finiteGridCycleConvolve
  apply tsum_congr
  intro j
  simp only [Function.comp_apply, map_sub, Function.surjInv_eq]

lemma quotientAct_apply (hπ : Function.Surjective π) {m : Symbol k} (hm : Smooth m)
    (x : G → ℂ) (v : G) :
    quotientAct hπ m x v =
      ∑' j, x (v - π (finiteGridResidue L j)) * finiteGridKernel m j := by
  obtain ⟨u, rfl⟩ := hπ v
  change ((quotientAct hπ m x) ∘ π) u = _
  rw [quotientAct_lift hπ hm, act_apply hm]
  simp only [finiteGridCycleConvolve, Function.comp_apply, map_sub]

lemma quotientAct_real (hπ : Function.Surjective π) {m : Symbol k} (hm : Smooth m)
    (hs : ∀ t, m (-t) = conj (m t)) (x : G → ℝ) (v : G) :
    conj (quotientAct hπ m (fun u => (x u : ℂ)) v) =
      quotientAct hπ m (fun u => (x u : ℂ)) v := by
  rw [quotientAct_apply hπ hm, Complex.conj_tsum]
  simp only [map_mul, Complex.conj_ofReal, conj_finiteGridKernel m hs]

end Multiplier

/-- The two endpoint exponents and the margin for interpolation. -/
structure Window where
  a : ℝ
  b : ℝ
  δ : ℝ
  lower : 1 < a
  order : a < b
  margin : 0 < δ

namespace Window
variable (W : Window) {p : ℝ}

def covers (p : ℝ) : Prop := W.δ ≤ p - W.a ∧ W.δ ≤ W.b - p

lemma lower_lt (h : W.covers p) : W.a < p := sub_pos.mp (W.margin.trans_le h.1)
lemma upper_gt (h : W.covers p) : p < W.b := sub_pos.mp (W.margin.trans_le h.2)
lemma one_lt (h : W.covers p) : 1 < p := W.lower.trans (W.lower_lt h)
lemma pos (h : W.covers p) : 0 < p := zero_lt_one.trans (W.one_lt h)

def loss (A B : ℝ) := 2 * (1+A+B) * (1 + W.b * (W.δ⁻¹ + W.δ⁻¹))

lemma loss_pos {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) : 0 < W.loss A B := by
  have := W.margin
  have hb := zero_lt_one.trans (W.lower.trans W.order)
  unfold loss
  positivity

lemma interpolate {ι κ E F : Type} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [NormedAddCommGroup F] {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (T : (ι → E) → (κ → F)) (hadd : ∀ x y, T (x+y) = T x + T y)
    (ha : ∀ x, countNorm W.a (T x) ≤ A * countNorm W.a x)
    (hb : ∀ x, countNorm W.b (T x) ≤ B * countNorm W.b x)
    (hp : W.covers p) (x : ι → E) :
    countNorm p (T x) ≤ W.loss A B * countNorm p x := by
  exact Interpolate.bound T hadd (by positivity : 0 < 1 + A + B) (zero_lt_one.trans W.lower)
    (fun x => (ha x).trans (mul_le_mul_of_nonneg_right (by linarith) (countNorm_nonneg _ _)))
    (fun x => (hb x).trans (mul_le_mul_of_nonneg_right (by linarith) (countNorm_nonneg _ _)))
    W.margin (W.one_lt hp).le hp.1 hp.2 x

end Window

/-- Uniform in the periods, quotient, exponent and multiplier with the given
weighted derivative bound. -/
theorem exists_grid_bound (W : Window) (k : ℕ) [NeZero k] {B : ℝ} (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {L : ℕ} [NeZero L] {G : Type} [AddCommGroup G] [Fintype G]
      {π : Grid k L →+ G} (hπ : Function.Surjective π) {m : Symbol k},
      Smooth m → finiteGridMixedDerivativeBound (m ∘ finiteGridTorusMap) B →
      ∀ p : ℝ, W.covers p → ∀ x : G → ℂ,
        countNorm p (quotientAct hπ m x) ≤ C * countNorm p x := by
  obtain ⟨A, hA, ha⟩ := exists_finiteGridCycleMultiplierBound k
    (Real.HolderConjugate.conjExponent W.lower)
  obtain ⟨D, hD, hd⟩ := exists_finiteGridCycleMultiplierBound k
    (Real.HolderConjugate.conjExponent (W.lower.trans W.order))
  have hC := W.loss_pos (mul_nonneg hA hB) (mul_nonneg hD hB)
  refine ⟨_, hC, ?_⟩
  intro L _ G _ _ π hπ m hm hb p hp x
  apply countNorm_descend hπ (W.pos hp) hC.le
  rw [quotientAct_lift hπ hm]
  apply W.interpolate (mul_nonneg hA hB) (mul_nonneg hD hB) (act m) (map_add _) _ _ hp
  · intro y
    rw [show act m y = finiteGridCycleConvolve (finiteGridKernel m) y from funext (act_apply hm y)]
    exact ha L m hm B hB hb y
  · intro y
    rw [show act m y = finiteGridCycleConvolve (finiteGridKernel m) y from funext (act_apply hm y)]
    exact hd L m hm B hB hb y

section Mixed
variable {k : ℕ}

abbrev ProductGrid (N : Fin k → ℕ) := (i : Fin k) → ZMod (N i)
def period (N : Fin k → ℕ) := ∏ i, N i

instance (N : Fin k → ℕ) [∀ i, NeZero (N i)] : NeZero (period N) :=
  ⟨(prod_pos fun i _ => Nat.pos_of_ne_zero (NeZero.ne (N i))).ne'⟩

def reduce (N : Fin k → ℕ) : Grid k (period N) →+ ProductGrid N where
  toFun x i := ZMod.castHom (dvd_prod_of_mem N (mem_univ i)) (ZMod (N i)) (x i)
  map_zero' := by funext i; exact map_zero (ZMod.castHom (dvd_prod_of_mem N (mem_univ i)) (ZMod (N i)))
  map_add' x y := by funext i; exact map_add (ZMod.castHom (dvd_prod_of_mem N (mem_univ i)) (ZMod (N i))) (x i) (y i)

lemma reduce_surjective (N : Fin k → ℕ) : Function.Surjective (reduce N) := by
  intro u
  choose x hx using fun i => ZMod.castHom_surjective (dvd_prod_of_mem N (mem_univ i)) (u i)
  exact ⟨x, funext hx⟩

lemma reduce_residue (N : Fin k → ℕ) (j : Fin k → ℤ) :
    reduce N (finiteGridResidue (period N) j) = fun i => (j i : ZMod (N i)) := by
  funext i
  exact map_intCast (ZMod.castHom (dvd_prod_of_mem N (mem_univ i)) (ZMod (N i))) (j i)

end Mixed
end SCSUpdate.Lattice
