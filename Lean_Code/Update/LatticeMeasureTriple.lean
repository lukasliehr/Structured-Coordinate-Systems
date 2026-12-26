module

public import Lean_Code.Update.LatticeMeasureNorm
public import Lean_Code.Update.SharpModelTriples

@[expose] public section

/-! Five measurements of the three blocks indexed by i, j, i. Two use
conjugate phases on the averages. Three use parity differences, with an
individual sign changed on the first or the second block. -/

noncomputable section
open Finset
namespace SCSUpdate.Lattice
open Channels
namespace MeasureSite
open SCSUpdate.SharpModel.Triples (phase phase_unit phase_sum)
variable {I J U : Type} [Fintype I] [Fintype J] [Fintype U] [Nonempty J] [Nonempty U]
  {p : ℝ} {β : J → ℝ} {χ : U → ℝ}

abbrev Input (J U : Type) := Fin 3 × J × U
abbrev Data (J : Type) := Fin 5 × J × J

def mean (x : Input J U → ℂ) (r : Fin 3) (i : J) : ℂ := av fun u => x (r,i,u)
def alt (χ : U → ℝ) (x : Input J U → ℂ) (r : Fin 3) (i : J) : ℂ :=
  av fun u => (χ u : ℂ) * x (r,i,u)

def beta (β : J → ℝ) (x : Input J U) : ℝ :=
  if x.1 = 2 then β x.2.1 else 1

def mix0 (β : J → ℝ) (A D : Fin 3 → J → ℂ) (m : Fin 5) (i j : J) : ℂ :=
  match m with
  | 0 => phase (β i) true * A 0 i + phase (β i) false * A 1 j + A 2 i
  | 1 => phase (β i) false * A 0 i + phase (β i) true * A 1 j + A 2 i
  | 2 => D 0 i + D 1 j + D 2 i
  | 3 => -D 0 i + D 1 j + D 2 i
  | 4 => D 0 i + -D 1 j + D 2 i

def mix (β : J → ℝ) (χ : U → ℝ) (x : Input J U → ℂ) (q : Data J) : ℂ :=
  mix0 β (mean x) (alt χ x) q.1 q.2.1 q.2.2

def scale (p : ℝ) (J U : Type) [Fintype J] [Fintype U] := weight p U / weight p J
theorem scale_pos (p : ℝ) (J U : Type) [Fintype J] [Fintype U] [Nonempty J] [Nonempty U] :
    0 < scale p J U := div_pos (weight_pos _ _) (weight_pos _ _)

section Estimates

omit [Nonempty J] in
theorem single_bound (hp : 1 ≤ p) (x : Input J U → ℂ)
    (r : Fin 3) (h : U → ℂ) (hh : ∀ u, ‖h u‖ = 1) :
    weight p U * countNorm p (fun i : J => av (fun u => h u * x (r,i,u))) ≤ countNorm p x := by
  let f (z : J × U) := h z.2 * x (r,z)
  have he : countNorm p f = countNorm p (fun z => x (r,z)) := by
    simp [countNorm, f, hh]
  exact (weight_rows hp f).trans (he.trans_le (countNorm_fiber (zero_lt_one.trans_le hp) x r))

omit [Nonempty J] in
theorem mean_bound (hp : 1 ≤ p) (x : Input J U → ℂ) (r : Fin 3) :
    weight p U * countNorm p (mean x r) ≤ countNorm p x :=
  (weight_rows hp (fun z => x (r,z))).trans (countNorm_fiber (zero_lt_one.trans_le hp) x r)

omit [Nonempty J] in
theorem alt_bound (hp : 1 ≤ p) (x : Input J U → ℂ) (r : Fin 3)
    (hc : ∀ u, |χ u| = 1) :
    weight p U * countNorm p (alt χ x r) ≤ countNorm p x :=
  single_bound hp x r _ (fun u => by rw [Complex.norm_real,Real.norm_eq_abs,hc])

theorem triple_bound (hp : 1 ≤ p) {A B D : J → ℂ} {M : ℝ}
    (hA : countNorm p A ≤ M) (hB : countNorm p B ≤ M) (hD : countNorm p D ≤ M)
    (w z : J → ℂ) (hw : ∀ i, ‖w i‖ = 1) (hz : ∀ i, ‖z i‖ = 1) :
    countNorm p (fun q : J × J => w q.1 * A q.1 + z q.1 * B q.2 + D q.1)
      ≤ 3 * weight p J * M := by
  have hp0 := zero_lt_one.trans_le hp
  let X (q : J × J) := w q.1 * A q.1
  let Y (q : J × J) := z q.1 * B q.2
  have hx : countNorm p X = weight p J * countNorm p A := by
    rw [← repeatR_norm hp0 J A]
    simp only [countNorm, X, repeatR, norm_mul, hw, one_mul]
  have hy : countNorm p Y = weight p J * countNorm p B := by
    rw [← repeatL_norm hp0 J B]
    simp only [countNorm, Y, repeatL, norm_mul, hz, one_mul]
  refine (countNorm_add_le hp (X+Y) (repeatR J D)).trans ?_
  refine (add_le_add (countNorm_add_le hp X Y) le_rfl).trans ?_
  rw [hx,hy,repeatR_norm hp0]
  have h := (weight_pos p J).le
  linarith [mul_le_mul_of_nonneg_left hA h, mul_le_mul_of_nonneg_left hB h,
    mul_le_mul_of_nonneg_left hD h]

set_option maxHeartbeats 600000 in
theorem mix_bound (hp : 1 ≤ p) (hβ : ∀ i, β i ∈ Set.Icc (0:ℝ) 1) (hc : ∀ u, |χ u| = 1)
    (x : Input J U → ℂ) :
    countNorm p (scale p J U • mix β χ x) ≤ 15 * countNorm p x := by
  let M := countNorm p x / weight p U
  have hM : 0 ≤ M := div_nonneg (countNorm_nonneg _ _) (weight_pos _ _).le
  have hm (r : Fin 3) : countNorm p (mean x r) ≤ M :=
    (le_div_iff₀ (weight_pos _ _)).mpr (by rw [mul_comm]; exact mean_bound hp x r)
  have hd (r : Fin 3) : countNorm p (alt χ x r) ≤ M :=
    (le_div_iff₀ (weight_pos _ _)).mpr (by rw [mul_comm]; exact alt_bound hp x r hc)
  let w (b : Bool) (i : J) := phase (β i) b
  have hw (b : Bool) (i : J) : ‖w b i‖ = 1 := phase_unit (hβ i) _
  have h (r : Fin 5) :
      countNorm p (fun q => mix β χ x (r,q)) ≤ 3 * weight p J * M := by
    fin_cases r <;> simp only [Fin.isValue, mix, mix0]
    · exact triple_bound hp (hm 0) (hm 1) (hm 2) (w true) (w false) (hw true) (hw false)
    · exact triple_bound hp (hm 0) (hm 1) (hm 2) (w false) (w true) (hw false) (hw true)
    · simpa only [one_mul] using! triple_bound hp (hd 0) (hd 1) (hd 2)
        (fun _ => 1) (fun _ => 1) (fun _ => norm_one) (fun _ => norm_one)
    · simpa only [neg_one_mul,one_mul] using! triple_bound hp (hd 0) (hd 1) (hd 2)
        (fun _ => -1) (fun _ => 1) (by simp) (fun _ => norm_one)
    · simpa only [neg_one_mul,one_mul] using! triple_bound hp (hd 0) (hd 1) (hd 2)
        (fun _ => 1) (fun _ => -1) (fun _ => norm_one) (by simp)
  have hJ := weight_pos p J
  have hU := weight_pos p U
  have hs := scale_pos p J U
  rw [countNorm_smul (zero_lt_one.trans_le hp), Real.norm_of_nonneg hs.le]
  refine (mul_le_mul_of_nonneg_left (norm_rows_le hp _ (by positivity) h) hs.le).trans_eq ?_
  rw [Fintype.card_fin, Nat.cast_ofNat, scale]
  unfold M
  field_simp
  ring

end Estimates

section Vanish

omit [Fintype J] [Nonempty J] in
theorem mixed_zero (hχ : ∑ u, χ u = 0) :
    mix β χ (fun z => (beta β z : ℂ)) = 0 := by
  let b := fun z : Input J U => (beta β z : ℂ)
  have ha (r i) : alt χ b r i = 0 := by
    simp only [alt, b, beta, av_mul']
    have h : av (fun u => (χ u : ℂ)) = 0 := by simp [av, ← Complex.ofReal_sum,hχ]
    rw [h, zero_mul]
  have hh (i : J) (t : Bool) :
      phase (β i) t + phase (β i) (!t) = -(β i:ℂ) := by
    cases t
    · rw [add_comm]; exact phase_sum _
    · exact phase_sum _
  funext ⟨m,i,j⟩
  change mix0 β (mean b) (alt χ b) m i j = 0
  have h0 (i) : mean b 0 i = 1 := by simp [mean,b,beta,av_const]
  have h1 (i) : mean b 1 i = 1 := by simp [mean,b,beta,av_const]
  have h2 (i) : mean b 2 i = β i := by simp [mean,b,beta,av_const]
  fin_cases m <;> simp only [Fin.isValue, mix0,h0,h1,h2,ha,
    mul_one,neg_zero,zero_add]
  · exact add_eq_zero_iff_eq_neg.mpr (hh i true)
  · exact add_eq_zero_iff_eq_neg.mpr (hh i false)

end Vanish

end MeasureSite
end SCSUpdate.Lattice
