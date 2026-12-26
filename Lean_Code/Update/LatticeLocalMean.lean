module

public import Lean_Code.Update.LatticeLocalCycle

@[expose] public section

/-! All three mean channels have the same location map. The alternating
envelope cancels on each filled pair. On arbitrary arrays its norm is
controlled by the total mass of a positive label filter. -/

noncomputable section
namespace SCSUpdate.Lattice
open Finset Sites ShowcaseProofs.D
namespace Local
variable {F : Scale} {s ε p : ℝ} (P : Setup F s ε)

def flip (x : P.Col → ℝ) (i : P.Col) : ℝ := x i * P.signs i

theorem flip_norm (p : ℝ) (x : P.Col → ℝ) : countNorm p (flip P x) = countNorm p x := by
  simp [countNorm,flip,Setup.signs,parity,Real.norm_eq_abs]

theorem flip_mean_zero (c : P.K → ℝ) : P.μ (flip P (P.fill c)) = 0 := by
  have ht : ∑ i : ZMod 2, (-1:ℝ)^i.val = 0 := by
    change (∑ i : Fin 2, (-1:ℝ)^i.val) = 0
    rw [Fin.sum_univ_two]
    norm_num
  funext j
  change (∑ i : Site P.n P.a, (c j * profile i) * parity i) / total P.n P.a = 0
  rw [Fintype.sum_prod_type]
  simp only [profile,parity,Fintype.sum_prod_type, ← mul_sum, ht,mul_zero,sum_const_zero,zero_div]

theorem size_pos : 0 < (size P.n P.a : ℝ) := by exact_mod_cast NeZero.pos (size P.n P.a)

theorem size_one : 1 ≤ (size P.n P.a : ℝ) := by exact_mod_cast NeZero.pos (size P.n P.a)

theorem k_pos : (0:ℝ) < P.k := zero_lt_one.trans_le P.k_one

theorem mean_estimate (hp : Setup.Valid F s p) (x : P.Col → ℝ) :
    Scale.P P.n P.a p * countNorm p (P.μ x) ≤ 12 * countNorm p x := by
  have hp1 := P.hs.trans_le hp.lower
  have hp0 := zero_lt_one.trans hp1
  let r (j : P.K) := countNorm p (fun i => x (j,i))
  rw [countNorm_prod hp0 x]
  have hP : 0 ≤ Scale.P P.n P.a p := by unfold Scale.P; positivity
  have hr : ‖Scale.P P.n P.a p‖ = Scale.P P.n P.a p := Real.norm_of_nonneg hP
  have he := countNorm_smul hp0 (Scale.P P.n P.a p) (P.μ x)
  rw [hr] at he
  rw [← he]
  have h12 := countNorm_smul hp0 (12:ℝ) r
  rw [Real.norm_of_nonneg (by norm_num)] at h12
  change _ ≤ 12 * countNorm p r
  rw [← h12]
  refine countNorm_mono hp0 fun j => ?_
  rw [Pi.smul_apply, Pi.smul_apply, norm_smul, hr, Real.norm_eq_abs, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 12),
    Real.norm_of_nonneg (countNorm_nonneg _ _)]
  exact mean_bound hp1 (fun i => x (j,i))

def meanSensor {m : ℝ} (hm : 0 < m) (f : P.K → ℝ) (hf : ∀ i, 0 ≤ f i) :
    Sensor P.Col P.K where
  m := m
  pos := hm
  f z := f z / total P.n P.a
  env z := f z / total P.n P.a
  dom z := (abs_of_nonneg (div_nonneg (hf z) (total_pos _ _).le)).le
  key := Prod.fst

variable {m : ℝ} (hm : 0 < m) (f : P.K → ℝ) (hf : ∀ i, 0 ≤ f i)

theorem mean_formula (p : ℝ) (x : P.Col → ℝ) :
    (meanSensor P hm f hf).main p x = m ^ p⁻¹ • roll f (P.μ x) := by
  funext j
  change m ^ p⁻¹ * (∑ i : P.Col, x i * (f (j-i.1)/total P.n P.a)) =
    m ^ p⁻¹ * ∑ t : P.K, ((∑ i, x (t,i)) / total P.n P.a) * f (j-t)
  rw [Fintype.sum_prod_type]
  congr 1
  exact sum_congr rfl fun t _ => by dsimp only; rw [← sum_mul, div_mul_eq_mul_div, mul_div_assoc]

theorem side_formula (p : ℝ) (x : P.Col → ℝ) :
    (meanSensor P hm f hf).side P.signs p x =
      m ^ p⁻¹ • roll f (P.μ (flip P x)) :=
  mean_formula P hm f hf p (flip P x)

theorem mean_envelope (hp : Setup.Valid F s p) {A : ℝ} (ha : 0 ≤ A)
    (h : m ^ p⁻¹ * ∑ t, f t ≤ A * Scale.P P.n P.a p) (x : P.Col → ℝ) :
    countNorm p ((meanSensor P hm f hf).bank.env P.signs p x) ≤
      (12 * A) * countNorm p x := by
  have hp1 := P.hs.trans_le hp.lower
  have hs := Real.rpow_nonneg hm.le p⁻¹
  rw [Sensor.env_norm,side_formula,countNorm_smul (zero_lt_one.trans hp1),Real.norm_of_nonneg hs]
  have hroll := roll_bound hp1.le f (P.μ (flip P x))
  simp only [abs_of_nonneg (hf _)] at hroll
  refine (mul_le_mul_of_nonneg_left hroll hs).trans ?_
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right h (countNorm_nonneg _ _)).trans ?_
  rw [mul_assoc]
  have hh := mean_estimate P hp (flip P x)
  rw [flip_norm] at hh
  exact (mul_le_mul_of_nonneg_left hh ha).trans_eq (by ring)

theorem mean_fill (p : ℝ) (c : P.K → ℝ) :
    countNorm p ((meanSensor P hm f hf).bank.env P.signs p (P.fill c)) = countNorm p (0 : P.K → ℝ) := by
  rw [Sensor.env_norm,side_formula,flip_mean_zero]
  have hz : roll f 0 = 0 := by funext z; simp [roll]
  rw [hz,smul_zero]

theorem mean_total : ∑ t, (meanSensor P hm f hf).env t = (∑ t, f t) / total P.n P.a :=
  (sum_div _ _ _).symm

theorem mass_cost (hf' : ∑ t, f t ≤ P.k) :
    ∑ t, (meanSensor P hm f hf).env t ≤ 12*ε := by
  rw [mean_total]
  have h := (div_le_iff₀ (size_pos P)).mp P.bounds.mass
  apply (div_le_iff₀ (total_pos _ _)).mpr
  exact (hf'.trans h).trans ((mul_le_mul_of_nonneg_left (size_le_total _ _) P.ε_pos.le).trans_eq
    (by ring))

theorem captures_mean {A : ℝ} {M : ℝ → Op P.Col P.K}
    (ha : 0 ≤ A) (hf' : ∑ t, f t ≤ P.k)
    (hc : m ^ s⁻¹ * ∑ t, f t ≤ 12*ε * total P.n P.a)
    (hl : ∀ p : ℝ, Setup.Valid F s p → m ^ p⁻¹ * ∑ t, f t ≤ A * Scale.P P.n P.a p)
    (he : ∀ p : ℝ, ∀ x, m ^ p⁻¹ • roll f (P.μ x) = M p x) :
    P.Captures (meanSensor P hm f hf).bank M 12 (12*ε) (12*A) := by
  refine ⟨?_,Sensor.peak_le _ (mass_cost P hm f hf hf'),?_,
    fun _ hp => mean_envelope P hm f hf hp ha (hl _ hp),?_⟩
  · refine (Sensor.cost_le _ P.hs.le).trans ?_
    rw [mean_total, ← mul_div_assoc]
    exact (div_le_iff₀ (total_pos _ _)).mpr hc
  · intro p _
    exact Sensor.observe _ (by norm_num) (fun x => (mean_formula P hm f hf p x).trans (he p x))
  · intro p hp c
    rw [mean_fill,countNorm_zero (F.W.pos hp.covers)]
    exact mul_nonneg (by positivity) (countNorm_nonneg _ _)

end Local
end SCSUpdate.Lattice
