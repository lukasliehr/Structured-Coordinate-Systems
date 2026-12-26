module

public import Lean_Code.Update.LatticeMeasureDecode

@[expose] public section

/-! The inverse is bounded on arbitrary arrays, before restriction to the
range of the readings. Its only ambiguity is a multiple of the profile. -/

noncomputable section
open Finset
namespace SCSUpdate.Lattice
open Channels
namespace MeasureSite
open SCSUpdate.SharpModel.Triples (phase phase_unit phase_sum)
variable {I J U : Type} [Fintype I] [Fintype J] [Fintype U] [Nonempty J] [Nonempty U]
  {p : ℝ} {β : J → ℝ} {χ : U → ℝ}

omit [Nonempty J] in
theorem delta_bound (hp : 1 ≤ p) (hβ : ∀ i, β i ∈ Set.Icc (0:ℝ) 1) (y : Data J → ℂ) :
    countNorm p (delta β y) ≤ 2 * countNorm p y := by
  have hp0 := zero_lt_one.trans_le hp
  refine le_trans (countNorm_mono hp0 (y := slice 0 y - slice 1 y) ?_) ?_
  · intro q
    change ‖(phase (β q.1) true - phase (β q.1) false)⁻¹ * _‖ ≤ _
    rw [norm_mul, norm_inv]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (phase_gap (hβ _)))
  · rw [two_mul]
    exact (countNorm_sub_le hp _ _).trans
      (add_le_add (countNorm_fiber hp0 y 0) (countNorm_fiber hp0 y 1))

omit [Nonempty J] in
theorem third_bound (hp : 1 ≤ p) (hβ : ∀ i, β i ∈ Set.Icc (0:ℝ) 1) (y : Data J → ℂ) :
    countNorm p (third β y) ≤ 3 * countNorm p y := by
  have hp0 := zero_lt_one.trans_le hp
  let z := times (fun q : J × J => phase (β q.1) true) (delta β y)
  have he : countNorm p z ≤ countNorm p (delta β y) := by
    refine countNorm_mono hp0 fun q => ?_
    change ‖phase (β q.1) true * delta β y q‖ ≤ _
    rw [norm_mul, phase_unit (hβ _),one_mul]
  refine (countNorm_sub_le hp (slice 0 y) z).trans ?_
  have h : countNorm p (slice 0 y) ≤ countNorm p y := countNorm_fiber hp0 y 0
  linarith [delta_bound hp hβ y]

theorem decodeMean_bound (hp : 1 ≤ p) (hβ : ∀ i, β i ∈ Set.Icc (0:ℝ) 1)
    (y : Data J → ℂ) (r : Fin 3) :
    weight p J * countNorm p (decodeMean β r y) ≤ 4 * countNorm p y := by
  have hp0 := zero_lt_one.trans_le hp
  have ha := (weight_rows hp (delta β y)).trans (delta_bound hp hβ y)
  have hb := (weight_cols hp (delta β y)).trans (delta_bound hp hβ y)
  have hc := (weight_rows hp (third β y)).trans (third_bound hp hβ y)
  have h0 := countNorm_nonneg p y
  fin_cases r
  · exact ha.trans (by linarith)
  · let z : J → ℂ := fun _ => av (rows (delta β y))
    have hz : countNorm p z ≤ countNorm p (rows (delta β y)) := by
      rw [show z = _ from rfl, norm_const hp0]
      exact weight_av hp _
    have h := (countNorm_sub_le hp z (cols (delta β y))).trans (add_le_add hz le_rfl)
    refine (mul_le_mul_of_nonneg_left h (weight_pos p J).le).trans ?_
    linarith
  · exact hc.trans (by linarith)

theorem decodeAlt_bound (hp : 1 ≤ p) (y : Data J → ℂ) (r : Fin 3) :
    weight p J * countNorm p (decodeAlt r y) ≤ 2 * countNorm p y := by
  have hp0 := zero_lt_one.trans_le hp
  have h (z : J → ℂ) :
      weight p J * countNorm p ((2:ℂ)⁻¹ • z) ≤ weight p J * countNorm p z := by
    rw [countNorm_smul hp0]
    refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (countNorm_nonneg _ _) ?_)
      (weight_pos p J).le
    norm_num
  have hs (m : Fin 5) : countNorm p (slice m y) ≤ countNorm p y := countNorm_fiber hp0 y m
  rw [two_mul]
  fin_cases r
  · exact (h (rows (slice 2 y - slice 3 y))).trans ((weight_rows hp _).trans
      ((countNorm_sub_le hp _ _).trans (add_le_add (hs _) (hs _))))
  · exact (h (cols (slice 2 y - slice 4 y))).trans ((weight_cols hp _).trans
      ((countNorm_sub_le hp _ _).trans (add_le_add (hs _) (hs _))))
  · exact (h (rows (slice 3 y + slice 4 y))).trans ((weight_rows hp _).trans
      ((countNorm_add_le hp _ _).trans (add_le_add (hs _) (hs _))))

def mark (co : Bool) (χ : U → ℝ) (u : U) : ℂ := if co then 0 else χ u

def back (β : J → ℝ) (χ : U → ℝ) (co : Bool) : COp (Data J) (Input J U) where
  toFun y q := decodeMean β q.1 y q.2.1 + mark co χ q.2.2 * decodeAlt q.1 y q.2.1
  map_add' x y := by
    funext q
    simp only [map_add, Pi.add_apply, mul_add]
    ring
  map_smul' t y := by
    funext q
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem back_bound (hp : 1 ≤ p) (hβ : ∀ i, β i ∈ Set.Icc (0:ℝ) 1)
    (hc : ∀ u, |χ u| = 1) (co : Bool) (y : Data J → ℂ) :
    countNorm p (back β χ co y) ≤ 18 * scale p J U * countNorm p y := by
  have hp0 := zero_lt_one.trans_le hp
  have hw := weight_pos p J
  have hu := weight_pos p U
  have hm (u : U) : ‖mark co χ u‖ ≤ 1 := by cases co <;> simp [mark,hc]
  have h (r : Fin 3) :
      countNorm p (fun q => back β χ co y (r,q)) ≤ 6 * scale p J U * countNorm p y := by
    let f := decodeMean β r y
    let g := decodeAlt r y
    let z (q : J × U) := mark co χ q.2 * g q.1
    have hz : countNorm p z ≤ countNorm p (repeatR U g) := by
      refine countNorm_mono hp0 fun i => ?_
      change ‖mark co χ i.2 * g i.1‖ ≤ _
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hm _)
    refine (countNorm_add_le hp (repeatR U f) z).trans ((add_le_add le_rfl hz).trans ?_)
    rw [repeatR_norm hp0, repeatR_norm hp0, ← mul_add, scale]
    have hfg : weight p J * (countNorm p f + countNorm p g) ≤ 6 * countNorm p y := by
      rw [mul_add]
      exact (add_le_add (decodeMean_bound hp hβ y r) (decodeAlt_bound hp y r)).trans_eq (by ring)
    rw [show 6 * (weight p U / weight p J) * countNorm p y =
      weight p U * (6 * countNorm p y / weight p J) by ring]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀' hw).mpr hfg) hu.le
  have hs := scale_pos p J U
  have hn := countNorm_nonneg p y
  refine (norm_rows_le hp _ (by positivity) h).trans_eq ?_
  rw [Fintype.card_fin,Nat.cast_ofNat]
  ring

def recovered (χ : U → ℝ) (co : Bool) (x : Input J U → ℂ) (q : Input J U) :=
  mean x q.1 q.2.1 + mark co χ q.2.2 * alt χ x q.1 q.2.1

omit [Nonempty U] in
theorem back_mix (hβ : ∀ i, β i ∈ Set.Icc (0:ℝ) 1) (χ : U → ℝ)
    (co : Bool) (x : Input J U → ℂ) (q : Input J U) :
    back β χ co (mix β χ x) q =
      recovered χ co x q - av (mean x 1) * (beta β q : ℂ) := by
  change decodeMean β q.1 _ q.2.1 + mark co χ q.2.2 * decodeAlt q.1 _ q.2.1 = _
  rw [decodeMean_mix hβ, decodeAlt_mix, recovered, beta]
  simp only [apply_ite Complex.ofReal, Complex.ofReal_one]
  ring

def inverse (β : J → ℝ) (χ : U → ℝ) (co : Bool) (p : ℝ) : COp (Data J) (Input J U) :=
  (scale p J U)⁻¹ • back β χ co

theorem inverse_bound (hp : 1 ≤ p) (hβ : ∀ i, β i ∈ Set.Icc (0:ℝ) 1)
    (hc : ∀ u, |χ u| = 1) (co : Bool) (y : Data J → ℂ) :
    countNorm p (inverse β χ co p y) ≤ 18 * countNorm p y := by
  have hs := scale_pos p J U
  rw [inverse, LinearMap.smul_apply, countNorm_smul (zero_lt_one.trans_le hp),
    Real.norm_of_nonneg (inv_nonneg.mpr hs.le), inv_mul_le_iff₀ hs]
  exact (back_bound hp hβ hc co y).trans_eq (by ring)

theorem inverse_mix (p : ℝ) (hβ : ∀ i, β i ∈ Set.Icc (0:ℝ) 1) (χ : U → ℝ)
    (co : Bool) (x : Input J U → ℂ) :
    ∃ c : ℂ, ∀ q : Input J U, inverse β χ co p (scale p J U • mix β χ x) q =
      recovered χ co x q - c * (beta β q : ℂ) := by
  refine ⟨av (mean x 1), fun q => ?_⟩
  rw [inverse, LinearMap.smul_apply, LinearMap.map_smul_of_tower, inv_smul_smul₀ (scale_pos p J U).ne']
  exact back_mix hβ χ co x q

end MeasureSite
end SCSUpdate.Lattice
