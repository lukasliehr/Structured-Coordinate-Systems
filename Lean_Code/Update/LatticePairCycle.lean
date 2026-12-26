module

public import Lean_Code.Update.LatticeWords
public import Lean_Code.Update.LatticeReading
public import Lean_Code.Update.LatticeReconstruction
public import Lean_Code.ShowcaseProofs.D.GraphFractionalCoordinates

@[expose] public section

/-! Character formulas for the cyclic difference, the transpose inverse,
and the two phase corrections. The use of the transpose is important for
the sign of the phase. -/
noncomputable section
set_option autoImplicit false

open Finset Filter ShowcaseProofs.D
open scoped ENNReal Topology ComplexConjugate
namespace SCSUpdate.Lattice
namespace Pairing

open Readings

variable {N : ℕ} [NeZero N] {θ : ℝ}

def wave (u v : ZMod N) := ZMod.stdAddChar (u * v)
def sym (θ : ℝ) (u : ZMod N) := cyclicSymbol N ((u.val : ℝ) / N) ^ (θ : ℂ)
def rot (θ : ℝ) (u : ZMod N) := cyclicPhase N θ ((u.val : ℝ) / N)
def mag (θ : ℝ) (u : ZMod N) : ℂ := (‖cyclicSymbol N ((u.val : ℝ) / N)‖ ^ θ : ℝ)

theorem sym_ne (θ : ℝ) (u : ZMod N) : sym θ u ≠ 0 :=
  Complex.cpow_ne_zero_iff.mpr (.inl (cyclicSymbol_ne_zero _ _))

theorem sym_neg (θ : ℝ) (u : ZMod N) : sym θ (-u) = conj (sym θ u) := by
  have ha : (cyclicSymbol N ((u.val : ℝ) / N)).arg ≠ Real.pi := fun h =>
    (cyclicSymbol_re_pos N _).not_gt (Complex.arg_eq_pi_iff.mp h).1
  have he : cyclicSymbol N ((-u).val / (N:ℝ)) = conj (cyclicSymbol N ((u.val : ℝ) / N)) := by
    rw [cyclicSymbol_sample, cyclicSymbol_sample, map_sub, map_one, map_mul, Complex.conj_ofReal,
      ← AddChar.map_neg_eq_conj]
  rw [sym, he, Complex.conj_cpow _ _ ha, Complex.conj_ofReal]
  rfl

omit [NeZero N] in
theorem rot_inv (θ : ℝ) (u : ZMod N) : rot (-θ) u * rot θ u = 1 := by
  rw [rot, rot, ← conj_cyclicPhase, Complex.conj_mul', norm_cyclicPhase]
  simp

theorem rot_mul (θ : ℝ) (u : ZMod N) : rot θ u * sym θ u = mag θ u :=
  cyclicPhase_mul_cpow _ _ _

theorem rot_label (θ : ℝ) (u : ZMod N) : rot θ u * (sym θ (-u))⁻¹ = mag (-θ) u := by
  have hm : mag (-θ) u = (mag θ u)⁻¹ := by
    rw [mag, mag, Real.rpow_neg (norm_nonneg _), Complex.ofReal_inv]
  have hx : rot (-θ) u * sym θ (-u) = mag θ u := by
    have hh := congrArg (starRingEnd ℂ) (rot_mul θ u)
    simp only [map_mul, rot, conj_cyclicPhase, mag, Complex.conj_ofReal] at hh
    rw [sym_neg]
    exact hh
  rw [hm, ← hx, mul_inv, ← inv_eq_of_mul_eq_one_left (rot_inv θ u)]
  simp

theorem extend_unique {I J : Type} [Fintype I] {A : Op I J} {B : COp I J}
    (h : ∀ x, B (lift x) = lift (A x)) : extend A = B := by
  classical
  apply ComplexOps.op_ext
  intro i
  have he : Pi.single i (1 : ℂ) = lift (Pi.single i 1) := by
    funext j
    by_cases hj : j = i <;> simp [lift,hj]
  rw [he, h, extend_lift]

theorem extend_comp {I J K : Type} [Fintype I] (A : Op J K) (B : Op I J) :
    extend (A.comp B) = (extend A).comp (extend B) := by
  apply extend_unique
  intro x
  rw [LinearMap.comp_apply, extend_lift, extend_lift]
  rfl

theorem extend_smul {I J : Type} [Fintype I] (c : ℝ) (A : Op I J) :
    extend (c • A) = (c:ℂ) • extend A := by
  apply extend_unique
  intro x
  funext j
  simp only [LinearMap.smul_apply, extend_lift, lift, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]

theorem extend_id {I : Type} [Fintype I] :
    extend (LinearMap.id : Op I I) = LinearMap.id := extend_unique fun _ => rfl

theorem wave_diff (hθ : 0 < θ) (ht : θ < 1) (u : ZMod N) :
    extend (diff N θ) (wave u) = sym θ u • wave u := by
  let e := finiteLpArrayEquiv (G := ZMod N) (𝕜 := ℂ) (p := 2)
  let a := finiteLpArrayEquiv (G := ZMod N) (𝕜 := ℝ) (p := 2)
  have hp : 0 < (2:ℝ≥0∞).toReal := by norm_num
  have he : extend (diff N θ) = e.toLinearMap.comp
      ((fractionalDifferenceComplex N hp θ).toLinearMap.comp e.symm.toLinearMap) := by
    refine extend_unique fun x => ?_
    exact congrArg e (fractionalDifferenceComplex_ofReal hp hθ ht (a.symm x))
  rw [he]
  change e (fractionalDifferenceComplex N hp θ (oneCycleCharacter u)) = _
  rw [fractionalDifferenceComplex_oneCycleCharacter hp hθ ht, map_smul]
  rfl

theorem wave_anti (hθ : 0 < θ) (ht : θ < 1) (u : ZMod N) :
    extend (anti N θ) (wave u) = (sym θ u)⁻¹ • wave u := by
  have he : (anti N θ).comp (diff N θ) = LinearMap.id :=
    LinearMap.ext (anti_diff hθ ht)
  have h := congrArg extend he
  rw [extend_comp, extend_id] at h
  have hh := LinearMap.congr_fun h (wave u)
  rw [LinearMap.comp_apply, wave_diff hθ ht, map_smul, LinearMap.id_apply] at hh
  exact (inv_smul_eq_iff₀ (sym_ne θ u)).mpr hh.symm |>.symm

theorem label_reflect (hθ : 0 < θ) (ht : θ < 1) (x : ZMod N → ℝ) (i : ZMod N) :
    label N θ x i = anti N θ (fun j => x (-j)) (-i) := by
  change (∑ j, x j * anti N θ (Pi.single i 1) j) = _
  simp only [anti_apply hθ ht, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_eq_single (i + (k.val : ZMod N))]
  · rw [add_sub_cancel_right, Pi.single_eq_same, mul_one, neg_sub,
      sub_neg_eq_add, add_comm _ i, mul_comm]
  · intro j _ hj
    rw [Pi.single_eq_of_ne (mt sub_eq_iff_eq_add.mp hj), mul_zero, mul_zero]
  · simp

theorem wave_label (hθ : 0 < θ) (ht : θ < 1) (u : ZMod N) :
    extend (label N θ) (wave u) = (sym θ (-u))⁻¹ • wave u := by
  let R : COp (ZMod N) (ZMod N) := LinearMap.funLeft ℂ ℂ (fun j => -j)
  have he : extend (label N θ) = R.comp ((extend (anti N θ)).comp R) := by
    refine extend_unique fun x => ?_
    have hr : R (lift x) = lift (fun j => x (-j)) := rfl
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hr, extend_lift]
    funext j
    exact congrArg Complex.ofReal (label_reflect hθ ht x j).symm
  have hr (v : ZMod N) : R (wave v) = wave (-v) := by
    funext j
    change ZMod.stdAddChar (v * -j) = ZMod.stdAddChar (-v * j)
    rw [neg_mul, mul_neg]
  rw [he, LinearMap.comp_apply, LinearMap.comp_apply, hr, wave_anti hθ ht, map_smul, hr, neg_neg]

def proj (N : ℕ) : Grid 1 N →+ ZMod N := Pi.evalAddMonoidHom _ 0

theorem proj_surj (N : ℕ) : Function.Surjective (proj N) := fun x => ⟨fun _ => x,rfl⟩

def phase (N : ℕ) [NeZero N] (θ : ℝ) : COp (ZMod N) (ZMod N) :=
  quotientAct (proj_surj N) (cyclicPhaseTorus N θ)

theorem wave_phase (θ : ℝ) (u : ZMod N) :
    phase N θ (wave u) = rot θ u • wave u := by
  have he : wave u ∘ proj N = finiteGridCharacter (fun _ : Fin 1 => u) := by
    funext v
    simp [finiteGridCharacter]
    rfl
  apply (proj_surj N).injective_comp_right
  dsimp only
  rw [phase, quotientAct_lift _ (cyclicPhaseTorus_smooth N θ), he,
    act_char (cyclicPhaseTorus_smooth N θ), show (rot θ u • wave u) ∘ proj N =
      rot θ u • (wave u ∘ proj N) from rfl, he]
  rfl

theorem phase_inverse (θ : ℝ) (N : ℕ) [NeZero N] :
    (phase N (-θ)).comp (phase N θ) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  exact quotientAct_inverse (proj_surj N) (cyclicPhaseTorus_smooth N (-θ))
    (cyclicPhaseTorus_smooth N θ) (fun t => by
      obtain ⟨y,rfl⟩ := finiteGridTorusMap_surjective 1 t
      rw [cyclicPhaseTorus_pullback, cyclicPhaseTorus_pullback, ← conj_cyclicPhase,
        Complex.conj_mul', norm_cyclicPhase]
      simp) x

theorem phase_bound (W : Window) (θ : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (N : ℕ) [NeZero N], 2 ≤ N → ∀ p : ℝ, W.covers p →
      ∀ x, countNorm p (phase N θ x) ≤ B * countNorm p x := by
  obtain ⟨A,hA,hθ⟩ := exists_gridDerivativeBound_cyclicPhase θ
  obtain ⟨B,hB,h⟩ := exists_grid_bound W 1 hA
  exact ⟨B,hB, fun N _ hN p hp x =>
    h (proj_surj N) (cyclicPhaseTorus_smooth N θ) (hθ N hN) p hp x⟩

end Pairing
end SCSUpdate.Lattice
