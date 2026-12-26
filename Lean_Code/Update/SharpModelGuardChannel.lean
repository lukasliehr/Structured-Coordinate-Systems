module

public import Lean_Code.Update.SharpModelRealize

@[expose] public section

/-! Exact envelope-only channels for the alternating guards. -/
noncomputable section
set_option autoImplicit false
open Matrix Finset
open scoped MatrixOrder Kronecker
namespace SCSUpdate.SharpModel.Config
open Form SCSUpdate.Lattice
variable {k n r Q : ℕ} [NeZero Q] (C : Config k n r Q)

def guardRead : Readings (Fin (2*n)) :=
  Read.scale (Read.stack fun i : C.scales =>
    Read.block (2*n) (2^(i.val+1)) (by positivity))
    (Real.sqrt_nonneg (C.T^2 / C.scales.card))

theorem guardRead_eq : twistGram (Scalar.mask Q n) (env C.guardRead) = C.Z₀ := by
  ext i j
  simp only [twistGram_apply, env, guardRead, Matrix.of_apply, Read.E_scale, Read.E_stack,
    Read.E_block, Z₀, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply,
    Real.sq_sqrt (by positivity : 0 ≤ C.T^2 / C.scales.card)]
  rw [← Finset.sum_attach C.scales
    (fun z => Scalar.mask Q n i * Scalar.mask Q n j * Read.matrix (2^(z+1)) i j)]
  simp only [Finset.attach_eq_univ, ← Finset.mul_sum]
  ring

theorem guard_diag {A : ℕ} (hA : 0 < A) (ha : ∀ i ∈ C.scales, A ≤ 2^(i+1)) (j : Fin (2*n)) :
    C.Z₀ j j ≤ C.T^2 / (A:ℝ) := by
  have hh (i : ℕ) (hi : i ∈ C.scales) :
      Scalar.mask Q n j * Scalar.mask Q n j * Read.matrix (2^(i+1)) j j ≤ (A:ℝ)⁻¹ := by
    rw [Scalar.mask, Scalar.χ_inv, one_mul, Read.matrix, ite_eq_left rfl]
    rw [← one_div, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast ha i hi)
  rw [Z₀, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
  have hs := Finset.card_pos.mpr C.nonempty
  refine (mul_le_mul_of_nonneg_left (sum_le_card_nsmul _ _ _ hh) (by positivity)).trans_eq ?_
  rw [nsmul_eq_mul]
  field_simp

theorem guard_diag_full {A : ℕ} (hA : 0 < A) (ha : ∀ i ∈ C.scales, A ≤ 2^(i+1))
    (u : Col k n r) : C.guard u u ≤ 2 * C.T^2 / (A:ℝ) := by
  obtain ⟨⟨⟨i,s⟩,j,t⟩,l⟩ := u
  simp only [guard, Z, kronecker_apply, Matrix.add_apply, one_apply_eq,
    mul_one, one_mul]
  exact (add_le_add (C.guard_diag hA ha s) (C.guard_diag hA ha t)).trans_eq (by ring)


def guardBank : Readings (Col k n r) :=
  let Z := Read.tensor (Read.block k 1 (by norm_num)) C.guardRead
  let U := Read.tensor (Read.block k 1 (by norm_num)) (Read.block (2*n) 1 (by norm_num))
  Read.silent (Read.tensor (Read.join (Read.tensor Z U) (Read.tensor U Z))
    (Read.block r 1 (by norm_num)))

theorem guardBank_main : main C.guardBank = 0 := by
  ext i j
  simp [guardBank, main]

theorem guardBank_env : twistGram (maskPair Q) (env C.guardBank) = C.guard := by
  ext ⟨⟨⟨i,s⟩,⟨j,t⟩⟩,l⟩ ⟨⟨⟨i',s'⟩,⟨j',t'⟩⟩,l'⟩
  simp only [guard, Z, ← C.guardRead_eq, kronecker_apply, Matrix.add_apply, Matrix.one_apply,
    guardBank, twistGram_apply, env, maskPair, Matrix.of_apply, Read.E_silent, Read.E_tensor,
    Read.E_join, Read.E_block, Read.matrix]
  simp only [Nat.div_one, Nat.cast_one, inv_one, Prod.mk.injEq, ← Fin.ext_iff]
  have h (z : Fin (2*n)) : Scalar.mask Q n z * Scalar.mask Q n z = 1 := Scalar.χ_inv _
  by_cases hl : l = l' <;> by_cases hi : i = i' <;> by_cases hj : j = j' <;>
    simp [hl, hi, hj]

  rw [mul_add]
  congr 1
  · split
    · subst t'
      rw [show ∀ a b c d : ℝ, a*b*(c*b)*d = a*c*(b*b)*d by intros; ring, h, mul_one]
    · rw [mul_zero]
  · split
    · subst s'
      rw [show ∀ a b c d : ℝ, a*b*(a*c)*d = b*c*(a*a)*d by intros; ring, h, mul_one]
    · rw [mul_zero]

theorem attach_guard {F : Form (Col k n r)} {e : ℝ} (he : 0 ≤ e) (he₁ : e ≤ 1)
    (h : Has (maskPair Q) F (e • C.guard)) {A : ℕ} (hA : 0 < A)
    (ha : ∀ i ∈ C.scales, A ≤ 2^(i+1)) :
    ∃ R : Readings (Col k n r), R.cost 2 ^ 2 ≤ 6 * C.T ^ 2 / (A:ℝ) ∧
      ∀ x, |Read.form (Read.A R) x / 2 + Read.form (Read.E R) (maskPair Q * x) -
        (eval F x + eval C.guard x)| ≤ 2 * e * C.V x ^ 2 := by
  obtain ⟨S, hmain, henv⟩ := h.scale (by norm_num : (0:ℝ) ≤ 2)
  let R := Read.join S C.guardBank
  have hm : main R = (2:ℝ) • F := by
    have hh : main R = main S + main C.guardBank := by ext i j; simp [R, main]
    rw [hh, C.guardBank_main, add_zero, hmain]
  have hsum : twistGram (maskPair Q) (env R) =
      twistGram (maskPair Q) (env S) + C.guard := by
    rw [← C.guardBank_env]
    ext i j
    simp [twistGram_apply, env, R, mul_add]
  have hn := twistGram_nonneg (maskPair Q) (env_nonneg S)
  rw [smul_smul] at henv
  refine ⟨R, ?_, ?_⟩
  · let i : Fin k := ⟨0,C.hk⟩
    let j : Fin (2*n) := ⟨0, by have := C.hn; omega⟩
    let l : Fin r := ⟨0,C.hr⟩
    let u : Col k n r := (((i,j),(i,j)),l)
    have hmask : maskPair Q u * maskPair Q u = 1 := by
      rw [← sq, ← sq_abs, maskPair, abs_mul, Scalar.mask, Scalar.χ_abs]
      norm_num
    have heq : twistGram (maskPair Q) (env R) u u = R.cost 2 ^ 2 := by
      rw [twistGram_apply, hmask, one_mul, env, Matrix.of_apply, Read.E_diag]
    have hdiag : 0 ≤ C.guard u u := (Matrix.nonneg_iff_posSemidef.mp C.guard_nonneg).diag_nonneg
    have hh := (Matrix.le_iff.mp henv).diag_nonneg (i := u)
    rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hh
    rw [← heq, hsum, Matrix.add_apply]
    have hu := C.guard_diag_full hA ha u
    rw [show 6*C.T^2/(A:ℝ) = 3 * (2*C.T^2/(A:ℝ)) by ring]
    nlinarith
  · intro x
    change |eval (main R) x / 2 + eval (env R) (maskPair Q * x) - _| ≤ _
    rw [hm, eval_smul, ← twistGram_eval, hsum, eval_add, C.V_sq]
    have hu := eval_mono henv x
    rw [eval_smul] at hu
    have hx := eval_nonneg hn x
    have hw := eval_nonneg C.W_nonneg x
    rw [total, eval_add]
    rw [show 2 * eval F x / 2 = eval F x by ring, add_sub_add_left_eq_sub, add_sub_cancel_right,
      abs_of_nonneg hx]
    exact hu.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hw) (by positivity))

end SCSUpdate.SharpModel.Config
