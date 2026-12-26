module

public import Lean_Code.Update.LatticeMeasureTriple

@[expose] public section

/-! A complex-linear decoder. Subtract the conjugate readings to recover
Aᵢ−Bⱼ. Averaging this difference along each axis determines A and B up to
the same constant. A triangular subtraction recovers the third block. -/

noncomputable section
open Finset
namespace SCSUpdate.Lattice
open Channels
namespace MeasureSite
open SCSUpdate.SharpModel.Triples (phase phase_unit phase_sum)
variable {I J U : Type} [Fintype I] [Fintype J] [Fintype U] [Nonempty J] [Nonempty U]
  {p : ℝ} {β : J → ℝ} {χ : U → ℝ}

theorem phase_gap {b : ℝ} (hb : b ∈ Set.Icc (0:ℝ) 1) :
    1 ≤ ‖phase b true - phase b false‖ := by
  obtain ⟨hl,hu⟩ := hb
  refine le_trans ?_ (Complex.abs_im_le_norm _)
  have he := Real.sq_sqrt (by nlinarith : 0 ≤ 1 - (b/2)^2)
  simp only [Complex.sub_im, phase, ite_true, Bool.false_eq_true, ite_false]
  exact le_trans (by nlinarith [Real.sqrt_nonneg (1 - (b/2)^2)]) (le_abs_self _)

def rowOp : COp (J × J) J where
  toFun := rows
  map_add' x y := by funext i; exact av_add _ _
  map_smul' t x := by funext i; exact av_mul _ _

def colOp : COp (J × J) J where
  toFun := cols
  map_add' x y := by funext i; exact av_add _ _
  map_smul' t x := by funext i; exact av_mul _ _

def flatOp : COp J J where
  toFun x _ := av x
  map_add' x y := by funext i; exact av_add _ _
  map_smul' t x := by funext i; exact av_mul _ _

def slice (m : Fin 5) : COp (Data J) (J × J) :=
  LinearMap.funLeft ℂ ℂ (fun q => (m,q))

def times {T : Type} (a : T → ℂ) : COp T T where
  toFun y i := a i * y i
  map_add' x y := by funext i; exact mul_add _ _ _
  map_smul' z x := by funext i; exact mul_left_comm _ _ _

def delta (β : J → ℝ) : COp (Data J) (J × J) :=
  (times (fun q => (phase (β q.1) true - phase (β q.1) false)⁻¹)).comp (slice 0 - slice 1)

def third (β : J → ℝ) : COp (Data J) (J × J) :=
  slice 0 - (times (fun q => phase (β q.1) true)).comp (delta β)

def decodeMean (β : J → ℝ) : Fin 3 → COp (Data J) J
  | 0 => rowOp.comp (delta β)
  | 1 => flatOp.comp (rowOp.comp (delta β)) - colOp.comp (delta β)
  | 2 => rowOp.comp (third β)

def decodeAlt : Fin 3 → COp (Data J) J
  | 0 => (2 : ℂ)⁻¹ • rowOp.comp (slice 2 - slice 3)
  | 1 => (2 : ℂ)⁻¹ • colOp.comp (slice 2 - slice 4)
  | 2 => (2 : ℂ)⁻¹ • rowOp.comp (slice 3 + slice 4)

omit [Fintype J] [Nonempty J] [Fintype U] [Nonempty U] in
theorem delta_mix (hβ : ∀ i, β i ∈ Set.Icc (0:ℝ) 1) (χ : U → ℝ)
    [Fintype U] (x : Input J U → ℂ) (i j : J) :
    delta β (mix β χ x) (i,j) = mean x 0 i - mean x 1 j := by
  have hn := norm_pos_iff.mp (zero_lt_one.trans_le (phase_gap (hβ i)))
  change (phase (β i) true - phase (β i) false)⁻¹ *
    (mix0 β (mean x) (alt χ x) 0 i j - mix0 β (mean x) (alt χ x) 1 i j) = _
  apply mul_left_cancel₀ hn
  rw [mul_inv_cancel_left₀ hn]
  simp only [mix0]
  ring

omit [Fintype J] [Nonempty J] [Nonempty U] in
theorem third_mix (hβ : ∀ i, β i ∈ Set.Icc (0:ℝ) 1) (χ : U → ℝ)
    (x : Input J U → ℂ) (i j : J) :
    third β (mix β χ x) (i,j) = mean x 2 i - (β i : ℂ) * mean x 1 j := by
  change mix0 β (mean x) (alt χ x) 0 i j -
    phase (β i) true * delta β (mix β χ x) (i,j) = _
  rw [delta_mix hβ, mix0]
  linear_combination mean x 1 j * phase_sum (β i)

omit [Nonempty U] in
theorem decodeMean_mix (hβ : ∀ i, β i ∈ Set.Icc (0:ℝ) 1) (χ : U → ℝ)
    (x : Input J U → ℂ) (r : Fin 3) (i : J) :
    decodeMean β r (mix β χ x) i =
      mean x r i - av (mean x 1) * (if r = 2 then (β i : ℂ) else 1) := by
  let y := mix β χ x
  have h0 (j : J) : rows (delta β y) j = mean x 0 j - av (mean x 1) := by
    unfold rows y
    simp_rw [delta_mix hβ, av_sub, av_const]
  have h1 (j : J) : cols (delta β y) j = av (mean x 0) - mean x 1 j := by
    unfold cols y
    simp_rw [delta_mix hβ, av_sub, av_const]
  have h2 (j : J) : rows (third β y) j = mean x 2 j - (β j : ℂ) * av (mean x 1) := by
    unfold rows y
    simp_rw [third_mix hβ, av_sub, av_const, av_mul]
  fin_cases r
  · change rows (delta β y) i = _
    simp [h0]
  · change av (rows (delta β y)) - cols (delta β y) i = _
    rw [funext h0, av_sub, av_const, h1]
    simp
  · change rows (third β y) i = _
    rw [h2]
    simp [mul_comm]

omit [Nonempty U] in
theorem decodeAlt_mix (β : J → ℝ) (χ : U → ℝ) (x : Input J U → ℂ) (r : Fin 3) (i : J) :
    decodeAlt r (mix β χ x) i = alt χ x r i := by
  let y := mix β χ x
  have h0 (j : J) : y (2,i,j) - y (3,i,j) = 2 * alt χ x 0 i := by
    simp only [y,mix,mix0]; ring
  have h1 (j : J) : y (2,j,i) - y (4,j,i) = 2 * alt χ x 1 i := by
    simp only [y,mix,mix0]; ring
  have h2 (j : J) : y (3,i,j) + y (4,i,j) = 2 * alt χ x 2 i := by
    simp only [y,mix,mix0]; ring
  fin_cases r
  · change (2:ℂ)⁻¹ * av (fun j => y (2,i,j) - y (3,i,j)) = _
    simp_rw [h0,av_const,inv_mul_cancel_left₀ (by norm_num : (2:ℂ) ≠ 0)]
    rfl
  · change (2:ℂ)⁻¹ * av (fun j => y (2,j,i) - y (4,j,i)) = _
    simp_rw [h1,av_const,inv_mul_cancel_left₀ (by norm_num : (2:ℂ) ≠ 0)]
    rfl
  · change (2:ℂ)⁻¹ * av (fun j => y (3,i,j) + y (4,i,j)) = _
    simp_rw [h2,av_const,inv_mul_cancel_left₀ (by norm_num : (2:ℂ) ≠ 0)]
    rfl

end MeasureSite
end SCSUpdate.Lattice
