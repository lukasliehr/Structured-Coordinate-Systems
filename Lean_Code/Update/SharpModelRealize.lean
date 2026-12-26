module

public import Lean_Code.Update.SharpModelTensor
public import Lean_Code.Update.SharpTest

@[expose] public section

/-!
# Realization calculus for Hilbert channels

We track the real Gram matrix of a measurement and an upper bound for
the Gram matrix of its modulated envelope. The diagonal of the latter
recovers the squared cost of the whole family.
-/
noncomputable section
set_option autoImplicit false
open Matrix Finset
open scoped MatrixOrder Kronecker
namespace SCSUpdate.SharpModel
open Form SCSUpdate.Lattice

variable {I J : Type} [Fintype I] [Fintype J]

def twistGram (σ : I → ℝ) (G : Form I) : Form I :=
  Matrix.of fun i j => σ i * σ j * G i j

omit [Fintype I] in
theorem twistGram_apply (σ : I → ℝ) (G : Form I) (i j : I) :
    twistGram σ G i j = σ i * σ j * G i j := rfl

theorem twistGram_eval (σ : I → ℝ) (G : Form I) (x : I → ℝ) :
    eval (twistGram σ G) x = eval G (σ * x) := by
  simp only [eval, Read.form, twistGram_apply, Pi.mul_apply]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [Fintype I] in
theorem twistGram_symm (σ : I → ℝ) {G : Form I} (h : G.IsHermitian) :
    (twistGram σ G).IsHermitian := by
  rw [IsHermitian]
  ext i j
  simp only [conjTranspose_apply, twistGram_apply, star_trivial]
  rw [show G j i = G i j by simpa using h.apply i j, mul_comm (σ j)]

theorem twistGram_nonneg (σ : I → ℝ) {G : Form I} (h : 0 ≤ G) :
    0 ≤ twistGram σ G := by
  apply nonneg_of_eval (twistGram_symm σ (Matrix.nonneg_iff_posSemidef.mp h).1)
  exact fun x => by rw [twistGram_eval]; exact eval_nonneg h _

theorem twistGram_le (σ : I → ℝ) {G H : Form I} (h : G ≤ H) :
    twistGram σ G ≤ twistGram σ H := by
  rw [Matrix.le_iff, ← Matrix.nonneg_iff_posSemidef,
    show twistGram σ H - twistGram σ G = twistGram σ (H-G) by
      ext i j; simp only [twistGram_apply, Matrix.sub_apply, mul_sub]]
  exact twistGram_nonneg σ (sub_nonneg.mpr h)

omit [Fintype I] in
theorem twistGram_one [DecidableEq I] {σ : I → ℝ} (h : ∀ i, |σ i| = 1) :
    twistGram σ 1 = 1 := by
  ext i j
  rw [twistGram_apply, one_apply]
  split
  · subst j
    rw [← sq, ← sq_abs, h]
    norm_num
  · rw [mul_zero]

omit [Fintype I] in
theorem twistGram_const (G : Form I) : twistGram (fun _ => 1) G = G := by
  ext i j
  simp [twistGram_apply]

omit [Fintype I] in
theorem twistGram_scale (σ : I → ℝ) (G : Form I) (a : ℝ) :
    twistGram σ (a • G) = a • twistGram σ G := by
  ext i j
  simp only [twistGram_apply, Matrix.smul_apply, smul_eq_mul]
  ring

def Has (σ : I → ℝ) (G H : Form I) : Prop :=
  ∃ R : Readings I, main R = G ∧ twistGram σ (env R) ≤ H


namespace Has
variable {σ : I → ℝ} {μ : J → ℝ} {A B C D : Form I} {G H : Form J}

omit [Fintype I] in
theorem mono (h : Has σ A B) (hBC : B ≤ C) : Has σ A C := by
  obtain ⟨R, rfl, h⟩ := h
  exact ⟨R, rfl, h.trans hBC⟩

omit [Fintype I] in
theorem add (h : Has σ A B) (h' : Has σ C D) : Has σ (A+C) (B+D) := by
  obtain ⟨R, rfl, h⟩ := h
  obtain ⟨S, rfl, h'⟩ := h'
  refine ⟨Read.join R S, ?_, ?_⟩
  · ext i j
    simp [main]
  · refine le_trans (le_of_eq ?_) (add_le_add h h')
    ext i j
    simp [twistGram_apply, env, mul_add]

omit [Fintype I] in
theorem scale (h : Has σ A B) {t : ℝ} (ht : 0 ≤ t) : Has σ (t • A) (t • B) := by
  obtain ⟨R, rfl, h⟩ := h
  refine ⟨Read.scale R (Real.sqrt_nonneg t), ?_, ?_⟩
  · ext i j
    simp [main, Real.sq_sqrt ht]
  · refine le_trans (le_of_eq ?_) (scale_mono ht h)
    rw [← twistGram_scale]
    congr 1
    ext i j
    simp [env, Real.sq_sqrt ht]

theorem tensor (h : Has σ A B) (g : Has μ G H) :
    Has (fun ij : I × J => σ ij.1 * μ ij.2) (A ⊗ₖ G) (B ⊗ₖ H) := by
  obtain ⟨R, rfl, h⟩ := h
  obtain ⟨S, rfl, g⟩ := g
  refine ⟨Read.tensor R S, ?_, ?_⟩
  · ext ⟨i,j⟩ ⟨k,l⟩
    simp [main]
  · refine le_trans (le_of_eq ?_) (tensor_mono h g
      (twistGram_nonneg _ (env_nonneg R)) (twistGram_nonneg _ (env_nonneg S)))
    ext ⟨i,j⟩ ⟨k,l⟩
    simp [env, twistGram_apply]
    ring

theorem unit (n : ℕ) {σ : Fin n → ℝ} (hs : ∀ i, |σ i| = 1) :
    Has σ 1 1 := by
  let R := Read.block n 1 (by norm_num)
  have he : env R = 1 := by
    ext i j
    rw [env, Matrix.of_apply, Read.E_block, Read.matrix, one_apply]
    simp [Fin.ext_iff]
  refine ⟨R, ?_, by rw [he, twistGram_one hs]⟩
  ext i j
  rw [main, Matrix.of_apply, Read.A_block, Read.matrix, one_apply]
  simp [Fin.ext_iff]

end Has

end SCSUpdate.SharpModel
