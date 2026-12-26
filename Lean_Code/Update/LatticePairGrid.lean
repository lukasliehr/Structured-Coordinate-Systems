module

public import Lean_Code.Update.LatticePairCycle

@[expose] public section

/-! The grid of pairs of cycles is a quotient of a rectangular grid
with one common period. Lifting a frequency multiplies it by the ratio
of periods without changing its sample in the torus. -/
noncomputable section
set_option autoImplicit false

open Finset Filter ShowcaseProofs.D
open scoped ENNReal Topology ComplexConjugate
namespace SCSUpdate.Lattice
namespace Pairing

open Readings

variable {d m n L : ℕ}

abbrev BiGrid (d m n : ℕ) := Fin d → ZMod m × ZMod n

def project (d m n : ℕ) : Grid (d+d) (m*n) →+ BiGrid d m n where
  toFun x i := (ZMod.castHom (dvd_mul_right m n) (ZMod m) (x (Fin.castAdd d i)),
    ZMod.castHom (dvd_mul_left n m) (ZMod n) (x (Fin.natAdd d i)))
  map_zero' := by funext i; simp
  map_add' x y := by funext i; simp

theorem project_surj (d m n : ℕ) : Function.Surjective (project d m n) := by
  intro u
  choose x hx using fun i => ZMod.castHom_surjective (dvd_mul_right m n) (u i).1
  choose y hy using fun i => ZMod.castHom_surjective (dvd_mul_left n m) (u i).2
  refine ⟨Fin.append x y, ?_⟩
  funext i
  change (ZMod.castHom (dvd_mul_right m n) (ZMod m) (Fin.append x y (Fin.castAdd d i)),
    ZMod.castHom (dvd_mul_left n m) (ZMod n) (Fin.append x y (Fin.natAdd d i))) = _
  rw [Fin.append_left, Fin.append_right, hx, hy]

variable [NeZero m] [NeZero n] [NeZero L]

def inflate (_h : m ∣ L) (u : ZMod m) : ZMod L := ↑(u.val * (L/m))

theorem inflate_wave (h : m ∣ L) (u : ZMod m) (v : ZMod L) :
    wave (inflate h u) v = wave u (ZMod.castHom h (ZMod m) v) := by
  let t := L/m
  have ht : m * t = L := Nat.mul_div_cancel' h
  have hm := NeZero.pos m
  have ht' : 0 < t := Nat.div_pos (Nat.le_of_dvd (NeZero.pos L) h) hm
  have hv : inflate h u * v = ((u.val*t*v.val : ℤ) : ZMod L) := by
    simp only [inflate, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
    rfl
  have hw : u * ZMod.castHom h (ZMod m) v = ((u.val * v.val : ℤ) : ZMod m) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
    exact congrArg (u * ·) (by rw [← map_natCast (ZMod.castHom h (ZMod m)), ZMod.natCast_zmod_val])
  rw [wave, wave, hv, hw, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  rw [show (L:ℂ) = (m:ℂ)*t by exact_mod_cast ht.symm]
  have htc : (t:ℂ) ≠ 0 := by exact_mod_cast ht'.ne'
  have hmc : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp

theorem inflate_sample (h : m ∣ L) (u : ZMod m) :
    ((inflate h u).val : ℝ) / L = (u.val : ℝ) / m := by
  have hx : m * (L/m) = L := Nat.mul_div_cancel' h
  have hL := NeZero.pos L
  have hm := NeZero.pos m
  have ht : 0 < L/m := Nat.div_pos (Nat.le_of_dvd hL h) (NeZero.pos _)
  have hv : u.val * (L/m) < L := (Nat.mul_lt_mul_of_pos_right u.val_lt ht).trans_eq hx
  rw [inflate, ZMod.val_natCast_of_lt hv, Nat.cast_mul]
  have he : (m:ℝ) * (↑(L/m) : ℝ) = L := by exact_mod_cast hx
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  rw [mul_assoc, mul_comm _ (m:ℝ), he]

def lifted (u : BiGrid d m n) : Grid (d+d) (m*n) :=
  Fin.append (fun i => inflate (dvd_mul_right m n) (u i).1)
    (fun i => inflate (dvd_mul_left n m) (u i).2)

def biWave (u v : BiGrid d m n) : ℂ :=
  ∏ i, wave (u i).1 (v i).1 * wave (u i).2 (v i).2

theorem biWave_project (u : BiGrid d m n) :
    biWave u ∘ project d m n = finiteGridCharacter (lifted u) := by
  funext x
  rw [Function.comp_apply, biWave, prod_mul_distrib, finiteGridCharacter, Fin.prod_univ_add]
  simp only [lifted, Fin.append_left, Fin.append_right]
  exact congrArg₂ (· * ·)
    (prod_congr rfl fun i _ => (inflate_wave (dvd_mul_right m n) (u i).1 _).symm)
    (prod_congr rfl fun i _ => (inflate_wave (dvd_mul_left n m) (u i).2 _).symm)

def biChar (u : BiGrid d m n) : AddChar (BiGrid d m n) ℂ where
  toFun := biWave u
  map_zero_eq_one' := by simp [biWave,wave]
  map_add_eq_mul' v w := by
    simp only [biWave, wave, Pi.add_apply, Prod.fst_add, Prod.snd_add, mul_add,
      AddChar.map_add_eq_mul, prod_mul_distrib]
    ring

theorem biChar_inj : Function.Injective (biChar (d := d) (m := m) (n := n)) := by
  intro u v he
  funext i
  have h (x : ZMod m × ZMod n) (w : BiGrid d m n) :
      biChar w (Pi.single i x) = wave (w i).1 x.1 * wave (w i).2 x.2 := by
    change (∏ j, wave (w j).1 ((Pi.single i x : BiGrid d m n) j).1 *
      wave (w j).2 ((Pi.single i x : BiGrid d m n) j).2) = _
    rw [prod_eq_single i, Pi.single_eq_same]
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj,wave]
    · simp
  apply Prod.ext
  · have hh := congrArg (fun c : AddChar (BiGrid d m n) ℂ => c (Pi.single i (1,0))) he
    simpa [h, wave, ZMod.injective_stdAddChar.eq_iff] using hh
  · have hh := congrArg (fun c : AddChar (BiGrid d m n) ℂ => c (Pi.single i (0,1))) he
    simpa [h, wave, ZMod.injective_stdAddChar.eq_iff] using hh

theorem biWave_ext {A B : COp (BiGrid d m n) (BiGrid d m n)}
    (h : ∀ u, A (biWave u) = B (biWave u)) : A = B := by
  let b := basisOfLinearIndependentOfCardEqFinrank
    ((AddChar.linearIndependent (BiGrid d m n) ℂ).comp biChar biChar_inj)
    (Module.finrank_fintype_fun_eq_card ℂ).symm
  apply b.ext
  intro u
  simpa only [b, coe_basisOfLinearIndependentOfCardEqFinrank] using! h u

def periods (d m n : ℕ) : Fin (d+d) → ℕ :=
  Fin.append (fun _ : Fin d => m) (fun _ : Fin d => n)

instance (i : Fin (d+d)) : NeZero (periods d m n i) := by
  induction i using Fin.addCases with
  | left i => rw [periods, Fin.append_left]; infer_instance
  | right i => rw [periods, Fin.append_right]; infer_instance

omit [NeZero m] [NeZero n] in
theorem periods_ge (hm : 2 ≤ m) (hn : 2 ≤ n) (i : Fin (d+d)) : 2 ≤ periods d m n i := by
  induction i using Fin.addCases with
  | left i => rwa [periods, Fin.append_left]
  | right i => rwa [periods, Fin.append_right]

theorem mag_eq (θ : ℝ) (u : ZMod m) :
    (Real.exp (θ * (cyclicSymbolLog m (u.val / (m:ℝ))).re) : ℂ) = mag θ u := by
  rw [mag, cyclicSymbolLog, Complex.log_re, mul_comm, Real.rpow_def_of_pos
    (norm_pos_iff.mpr (cyclicSymbol_ne_zero m _))]

def posOp (m n : ℕ) [NeZero m] [NeZero n] (a b : Fin d → ℝ) (c : ℝ) :
    COp (BiGrid d m n) (BiGrid d m n) :=
  quotientAct (project_surj d m n) (positiveSymbol (periods d m n) (Fin.append a b) (Real.log c))

theorem positive_sample (a b : Fin d → ℝ) {c : ℝ} (hc : 0 < c) (u : BiGrid d m n) :
    positiveSymbol (periods d m n) (Fin.append a b) (Real.log c) (finiteGridSample (lifted u)) =
      (c:ℂ) * ∏ i, (mag (a i) (u i).1 * mag (b i) (u i).2) := by
  rw [positiveSymbol, ContinuousMap.coe_mk, finiteGridSample, logProduct_apply, Fin.sum_univ_add,
    Real.exp_add, Real.exp_log hc, Real.exp_add, Real.exp_sum, Real.exp_sum,
    Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_prod, prod_mul_distrib]
  simp only [periods, lifted, Fin.append_left, Fin.append_right,
    inflate_sample, mag_eq]

theorem posOp_wave (a b : Fin d → ℝ) {c : ℝ} (hc : 0 < c) (u : BiGrid d m n) :
    posOp m n a b c (biWave u) =
      ((c : ℂ) * ∏ i, (mag (a i) (u i).1 * mag (b i) (u i).2)) • biWave u := by
  apply (project_surj d m n).injective_comp_right
  dsimp only
  rw [posOp, quotientAct_lift _ (positiveSymbol_smooth _ _ _), biWave_project,
    act_char (positiveSymbol_smooth _ _ _), positive_sample a b hc]
  simp only [← biWave_project, Function.comp_def, Pi.smul_apply]
  rfl

end Pairing
end SCSUpdate.Lattice
