module

public import Lean_Code.Update.LatticeLocalMean

@[expose] public section

/-! Spectral normalization of the mean channels. The scaled mean uses
mass N, while the two label means use mass 1/k. -/

noncomputable section
namespace SCSUpdate.Lattice
open Finset Sites ShowcaseProofs.D
namespace Local
variable {F : Scale} {s ε p : ℝ} (P : Setup F s ε)

def point : P.K → ℝ := Pi.single 0 1
theorem point_nonneg (j : P.K) : 0 ≤ point P j := by
  simp only [point,Pi.single_apply]
  split <;> norm_num

theorem point_sum : ∑ j, point P j = 1 := by simp [point,Pi.single_apply]
theorem point_roll (x : P.K → ℝ) : roll (point P) x = x := by
  funext z
  simp [roll,point,Pi.single_apply,sub_eq_zero,mul_ite]

theorem scaled_mean :
    ∃ U, P.Captures U P.scaled 12 (12*ε) 12 := by
  have he : (size P.n P.a:ℝ) ^ s⁻¹ ≤ 12 * ε * total P.n P.a := by
    have hh := P.bounds.decay
    rw [Real.rpow_sub_one (size_pos P).ne'] at hh
    exact ((div_le_iff₀ (size_pos P)).mp hh).trans
      ((mul_le_mul_of_nonneg_left (size_le_total _ _) P.ε_pos.le).trans_eq (by ring))
  have h := captures_mean P (size_pos P) (point P) (point_nonneg P) (M := P.scaled)
    zero_le_one (by rw [point_sum]; exact P.k_one) (by rwa [point_sum,mul_one])
    (fun p _ => by rw [point_sum,mul_one,one_mul]; exact le_rfl)
    (fun p x => by rw [point_roll]; rfl)
  exact ⟨_, by simpa only [mul_one] using h⟩

def damp := (1 - cycleDamping P.k) ^ F.ν

theorem damp_pos : 0 < damp P := Real.rpow_pos_of_pos
  (sub_pos.mpr (cycleDamping_lt_one _)) _

theorem damp_le : damp P ≤ 1 :=
  Real.rpow_le_one (sub_nonneg.mpr (cycleDamping_lt_one _).le)
    (sub_le_self _ (cycleDamping_pos _).le) F.hv.le

def spread (f : P.K → ℝ) := ((P.k:ℝ) * damp P) • f

theorem spread_sum (f : P.K → ℝ) : ∑ j, spread P f j = (P.k:ℝ) * damp P * ∑ j, f j := by
  simp only [spread,Pi.smul_apply,smul_eq_mul,← mul_sum]

theorem spread_apply (f x : P.K → ℝ) (p : ℝ) :
    ((P.k:ℝ)⁻¹) ^ p⁻¹ • roll (spread P f) x = F.T P.k p • roll f x := by
  have h := k_pos P
  funext z
  change _ * (∑ j, x j * ((P.k:ℝ) * damp P * f (z-j))) =
    F.T P.k p * ∑ j, x j * f (z-j)
  simp_rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Scale.T, Real.rpow_sub h, Real.rpow_one, Real.inv_rpow h.le, damp]
  ring

theorem inv_cost {f : P.K → ℝ} (hf : ∀ i, 0 ≤ f i) (hs : ∑ i, f i ≤ P.k) :
    ((P.k:ℝ)⁻¹) ^ s⁻¹ * ∑ i, f i ≤ 12 * ε * total P.n P.a := by
  have hs0 := zero_lt_one.trans P.hs
  have h := mass_cost P (inv_pos.mpr (k_pos P)) f hf hs
  rw [mean_total] at h
  exact (mul_le_of_le_one_left (sum_nonneg fun i _ => hf i)
    (Real.rpow_le_one (inv_nonneg.mpr (k_pos P).le) (inv_le_one_of_one_le₀ P.k_one)
      (inv_nonneg.mpr hs0.le))).trans ((div_le_iff₀ (total_pos _ _)).mp h)

theorem inv_env {f : P.K → ℝ} (hf : ∀ i, 0 ≤ f i) (hs : ∑ i, f i ≤ P.k)
    (hp : Setup.Valid F s p) :
    ((P.k:ℝ)⁻¹) ^ p⁻¹ * ∑ i, f i ≤ ε * Scale.P P.n P.a p := by
  have h := P.bounds.ratio p hp.covers
  exact (mul_le_of_le_one_left (sum_nonneg fun i _ => hf i)
    (Real.rpow_le_one (inv_nonneg.mpr (k_pos P).le) (inv_le_one_of_one_le₀ P.k_one)
      (inv_nonneg.mpr (F.W.pos hp.covers).le))).trans
      (hs.trans ((div_le_iff₀ (Real.rpow_pos_of_pos (size_pos P) _)).mp h))

theorem trace_mean :
    ∃ V, P.Captures V P.traceMean 12 (12*ε) 12 := by
  let f := spread P (point P)
  have hn (i) : 0 ≤ f i := mul_nonneg (mul_nonneg (k_pos P).le (damp_pos P).le)
    (point_nonneg P i)
  have hs : ∑ i, f i ≤ P.k := by
    rw [show f = _ from rfl, spread_sum, point_sum, mul_one]
    exact mul_le_of_le_one_right (k_pos P).le (damp_le P)
  have h := captures_mean P (inv_pos.mpr (k_pos P)) f hn (M := P.traceMean)
    zero_le_one hs (inv_cost P hn hs) (fun _ hp => (inv_env P hn hs hp).trans
      (mul_le_mul_of_nonneg_right (P.small.trans (by norm_num)) (by unfold Scale.P; positivity)))
    (fun p x => by rw [show f = _ from rfl, spread_apply,point_roll]; rfl)
  exact ⟨_, by simpa only [mul_one] using h⟩

theorem marked_mean :
    ∃ W, P.Captures W P.marked 12 (12*ε) (12*ε) := by
  let f := spread P (labelK P.k F.ν)
  have hn (i) : 0 ≤ f i := mul_nonneg (mul_nonneg (k_pos P).le (damp_pos P).le)
    (labelK_nonneg F.hv (nu_lt F) i)
  have hs : ∑ i, f i ≤ P.k := by
    rw [show f = _ from rfl, spread_sum, sum_labelK F.hv (nu_lt F),
      Real.rpow_neg (sub_nonneg.mpr (cycleDamping_lt_one _).le)]
    exact (mul_inv_cancel_right₀ (damp_pos P).ne' _).le
  exact ⟨_,captures_mean P (inv_pos.mpr (k_pos P)) f hn P.ε_pos.le hs
    (inv_cost P hn hs) (fun _ => inv_env P hn hs)
    (fun p x => by rw [show f = _ from rfl,spread_apply,label_roll F.hv (nu_lt F)]; rfl)⟩

end Local
end SCSUpdate.Lattice
