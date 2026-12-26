module

public import Lean_Code.Update.SharpModelPlateau

@[expose] public section

/-!
# Averaging over plateau assignments

The base vectors may represent arbitrary group readings with unit columns.
Permuting the plateau columns makes the off-diagonal entries of the Gram
matrix constant. The normalization is chosen so that the squared norms are
the uniform averages over permutations.
-/
noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace
namespace SCSUpdate.SharpModel

variable {I J E : Type*} [Fintype I] [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [DecidableEq I] [DecidableEq J]

abbrev Stack (I E : Type*) [NormedAddCommGroup E] := PiLp 2 (fun _ : Equiv.Perm I => E)

def stack : (Equiv.Perm I → E) →ₗ[ℝ] Stack I E where
  toFun x := (Real.sqrt (Fintype.card (Equiv.Perm I)))⁻¹ • WithLp.toLp 2 x
  map_add' x y := by
    apply PiLp.ext
    intro i
    simp [smul_add]
  map_smul' t x := by
    apply PiLp.ext
    intro i
    simp [smul_comm t]

theorem stack_inner (x y : Equiv.Perm I → E) :
    ⟪stack x, stack y⟫_ℝ =
      (Fintype.card (Equiv.Perm I) : ℝ)⁻¹ * ∑ π, ⟪x π, y π⟫_ℝ := by
  simp only [stack, LinearMap.coe_mk, AddHom.coe_mk]
  rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sq, inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg _), PiLp.inner_apply]

theorem stack_inner_const (x y : Equiv.Perm I → E) (r : ℝ) (hr : ∀ i, ⟪x i, y i⟫_ℝ = r) :
    ⟪stack x, stack y⟫_ℝ = r := by
  have hn : (Fintype.card (Equiv.Perm I) : ℝ) ≠ 0 := by positivity
  rw [stack_inner]
  simp only [hr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hn]

theorem stack_invariant (x y : Equiv.Perm I → E) (π : Equiv.Perm I) :
    ⟪stack (fun σ => x (σ * π)), stack (fun σ => y (σ * π))⟫_ℝ = ⟪stack x, stack y⟫_ℝ := by
  rw [stack_inner, stack_inner]
  exact congrArg (_ * ·) (Equiv.sum_comp (Equiv.mulRight π) (fun σ => ⟪x σ, y σ⟫_ℝ))

omit [Fintype I] in
theorem perm_two {a b i j : I} (hab : a ≠ b) (hij : i ≠ j) :
    ∃ π : Equiv.Perm I, π a = i ∧ π b = j := by
  let ρ := Equiv.swap a i
  have ha : ρ a = i := Equiv.swap_apply_left a i
  have hi : i ≠ ρ b := ha ▸ ρ.injective.ne hab
  refine ⟨Equiv.swap (ρ b) j * ρ, ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, ha, Equiv.swap_apply_of_ne_of_ne hi hij]
  · exact Equiv.swap_apply_left _ _

structure Rows (I J E : Type*) [Fintype I] [Fintype J] [DecidableEq J]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  col : I → E
  ex : J → E
  β : J → ℝ
  beta : ∀ j, β j ∈ Set.Icc (0 : ℝ) 1
  unit : ∀ i, ‖col i‖ = 1
  orth : ∀ j j', ⟪ex j, ex j'⟫_ℝ = if j = j' then 1 else 0
  vanish : ∑ i, col i + ∑ j, β j • ex j = 0

namespace Rows
variable (A : Rows I J E)

def permuted (i : I) := stack fun π : Equiv.Perm I => A.col (π i)

def fixed (j : J) := stack fun _ : Equiv.Perm I => A.ex j

theorem permuted_pair {a b i j : I} (hab : a ≠ b) (hij : i ≠ j) :
    ⟪A.permuted i, A.permuted j⟫_ℝ = ⟪A.permuted a, A.permuted b⟫_ℝ := by
  obtain ⟨π, rfl, rfl⟩ := perm_two hab hij
  exact stack_invariant (fun σ => A.col (σ a)) (fun σ => A.col (σ b)) π

theorem permuted_fixed (i j : I) (k : J) :
    ⟪A.permuted i, A.fixed k⟫_ℝ = ⟪A.permuted j, A.fixed k⟫_ℝ := by
  have h := stack_invariant (fun σ => A.col (σ j)) (fun _ => A.ex k) (Equiv.swap j i)
  simpa only [permuted, fixed, Equiv.Perm.mul_apply, Equiv.swap_apply_left] using h

theorem permuted_vanish :
    ∑ i, A.permuted i + ∑ j, A.β j • A.fixed j = 0 := by
  simp only [permuted, fixed, ← map_smul, ← map_sum, ← map_add]
  have hv : (∑ i, fun π : Equiv.Perm I => A.col (π i)) +
      (∑ j, A.β j • (fun _ : Equiv.Perm I => A.ex j)) = 0 := by
    funext π
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply]
    rw [Equiv.sum_comp π A.col]
    exact A.vanish
  rw [hv, map_zero]

def average (a b : I) (h : a ≠ b) : Plateau I J (Stack I E) where
  col := A.permuted
  ex := A.fixed
  β := A.β
  beta := A.beta
  d := ⟪A.permuted a, A.permuted b⟫_ℝ
  gram i j := by
    split
    · subst j
      apply stack_inner_const
      intro σ
      rw [real_inner_self_eq_norm_sq, A.unit, one_pow]
    · exact A.permuted_pair h ‹_›
  cross := A.permuted_fixed
  orth j k := stack_inner_const _ _ _ (fun π => A.orth j k)
  vanish := A.permuted_vanish

def response (x : I → ℝ) (y : J → ℝ) (π : Equiv.Perm I) : E :=
  ∑ i, x i • A.col (π i) + ∑ j, y j • A.ex j

theorem read_eq (x : I → ℝ) (y : J → ℝ) {a b : I} (h : a ≠ b) :
    (A.average a b h).read x y = stack (A.response x y) := by
  simp only [Plateau.read, Plateau.good, Plateau.bad, average, permuted, fixed,
    ← map_smul, ← map_sum, ← map_add]
  congr 1
  funext π
  simp [response, Finset.sum_apply]

theorem averaged_energy (hI : 2 ≤ Fintype.card I) (hJ : Fintype.card J ≤ Fintype.card I)
    (x : I → ℝ) (y : J → ℝ) (hxy : ∑ i, x i + ∑ j, y j = 0) :
    |(Fintype.card (Equiv.Perm I) : ℝ)⁻¹ * ∑ π, ‖A.response x y π‖ ^ 2 -
      (energy x + energy y)| ≤
      ((4 * Fintype.card J + 2) / (Fintype.card I : ℝ)) * (energy x + energy y) := by
  let : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp hI
  obtain ⟨a, b, hab⟩ := exists_pair_ne I
  have hh := (A.average a b hab).approximation hI hJ x y hxy
  rw [A.read_eq x y hab, ← real_inner_self_eq_norm_sq, stack_inner] at hh
  simpa only [real_inner_self_eq_norm_sq] using hh

end Rows
end SCSUpdate.SharpModel
