module

public import Lean_Code.Update.SharpEnergy
public import Lean_Code.Update.FixedBump
public import Lean_Code.Update.PowerNorm

@[expose] public section

/-! Compact replacement at fixed norm and the central cell of a Hilbert packet. -/
noncomputable section
open MeasureTheory Filter Finset
open scoped ENNReal Topology
namespace SCSUpdate.SharpModel
open Density
variable {r m : ℕ} {c : ℝ} {v f : X} {l : SignedList r}

def gain (l : SignedList r) (S : ℝ) := l.wd * (Real.sqrt r)⁻¹ / S
def drawn (l : SignedList r) (v : X) := l.wd⁻¹ • mix l.offset v l.sign

lemma special_list {u h : Raw} (hu : v =ᵐ[volume] u) (hf : f =ᵐ[volume] h)
    (hv : 0 < ‖v‖) (hc : 0 < c) (hm : 0 < m) (ha : HasLists u h {2}) :
    ∃ r : ℕ, ∃ l : SignedList r, 0 < r ∧ gain l ‖v‖ ∈ Set.Ioo c (2*c) ∧
      ‖drawn l v - ‖f‖⁻¹ • f‖ < 1 / (64*m*c) := by
  obtain ⟨r,n,A,hr,_,hA⟩ := ha (c*‖v‖) (1/(64*m*c)) (by positivity) (by positivity)
  obtain ⟨i,h₁,h₂,h₃⟩ := hA 2 (by simp)
  let l := A i
  refine ⟨r,l,hr,?_,?_⟩
  · rw [Real.rpow_neg (Nat.cast_nonneg r), ← Real.sqrt_eq_rpow] at h₁ h₂
    exact ⟨(lt_div_iff₀ hv).mpr h₁, (div_lt_iff₀ hv).mpr (by rw [mul_assoc]; exact h₂)⟩
  have he : power 2 h = ‖f‖ := by
    rw [power,Lp.norm_def,eLpNorm_congr_ae hf]
    simp
  rw [he] at h₃
  have hw (i) : (l.sign i • shift (l.offset i) v : X) =ᵐ[volume]
      (fun t => l.sign i * u (t - l.offset i)) :=
    (Lp.coeFn_smul _ _).trans ((ShowcaseProofs.translate_ae_congr _ _ hu).const_smul _)
  have heq : (drawn l v - ‖f‖⁻¹ • f : X) =ᵐ[volume]
      (fun t => l.wd⁻¹ * (∑ i, l.sign i * u (t - l.offset i)) - ‖f‖⁻¹ * h t) := by
    filter_upwards [Lp.coeFn_sub (drawn l v) (‖f‖⁻¹ • f), Lp.coeFn_smul ‖f‖⁻¹ f,
      Lp.coeFn_smul l.wd⁻¹ (mix l.offset v l.sign), hf,
      Lp.coeFn_fun_finsetSum univ (fun i => l.sign i • shift (l.offset i) v), ae_all_iff.mpr hw]
      with t hs ht hr hf hsum hh
    rw [hs, Pi.sub_apply, drawn, hr, ht, Pi.smul_apply, Pi.smul_apply, mix_apply, hsum, hf]
    simp only [hh, smul_eq_mul]
  rw [Lp.norm_def,eLpNorm_congr_ae heq]
  simpa only [power, ENNReal.ofReal_ofNat] using h₃

lemma compact_fixed {ε : ℝ} (hv : 0 < ‖v‖) (he : 0 < ε) :
    ∃ (M : ℝ) (w : X), 0 ≤ M ∧ Supported w M ∧ ‖w‖ = ‖v‖ ∧ ‖w-v‖ < ε := by
  obtain ⟨M,u,hM,hu,hclose,hsm⟩ :=
    Fixed.compact_approx (by norm_num) v (lt_min hv (half_pos he))
  have hp : 0 < ‖u‖ := by
    linarith [norm_sub_norm_le v u, (lt_min_iff.mp hclose).1]
  let a := ‖v‖ / ‖u‖
  have h1 : 1 ≤ a := (one_le_div hp).mpr hsm
  refine ⟨M,a • u,hM,?_,?_,?_⟩
  · filter_upwards [hu, Lp.coeFn_smul a u] with t ht hs hn
    exact le_of_not_gt fun h => hn (by rw [hs, Pi.smul_apply, ht h, smul_zero])
  · rw [norm_smul,Real.norm_of_nonneg (zero_le_one.trans h1),div_mul_cancel₀ _ hp.ne']
  · have hh : ‖a • u - u‖ = ‖v‖ - ‖u‖ := by
      rw [show a • u - u = (a - 1) • u by rw [sub_smul, one_smul], norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr h1),
        sub_mul, one_mul, div_mul_cancel₀ _ hp.ne']
    refine (norm_sub_le_norm_sub_add_norm_sub _ u _).trans_lt ?_
    rw [hh,norm_sub_rev u v]
    linarith [norm_sub_norm_le v u, (lt_min_iff.mp hclose).2]


namespace Discrete
variable (D : Discrete r)

lemma replacement (hv : 0 < ‖v‖) {ε τ : ℝ} (he : 0 < ε) (ht : 0 < τ)
    (hl : ‖drawn l v - f‖ < ε / 2) :
    ∃ (M : ℝ) (w : X), 0 ≤ M ∧ Supported w M ∧ ‖w‖ = ‖v‖ ∧
      ‖drawn l w - f‖ ≤ ε ∧ ∀ P, ‖D.signal P v - D.signal P w‖ ≤ τ := by
  let A := ∑ z ∈ D.K.support, |D.K z|
  have h₁ : ∀ᶠ w in 𝓝 v, ‖drawn l w - f‖ < ε := by
    have hc : Continuous (fun w => ‖drawn l w - f‖) := by
      unfold drawn
      simp only [mix_apply]
      fun_prop
    exact (hc.tendsto v).eventually (gt_mem_nhds (hl.trans (half_lt_self he)))
  have h₂ : ∀ᶠ w in 𝓝 v, A * ‖v - w‖ < τ := by
    have hc : Continuous (fun w => A * ‖v-w‖) := by fun_prop
    exact (hc.tendsto v).eventually (gt_mem_nhds (by simpa using ht))
  obtain ⟨d,hd,hball⟩ := Metric.eventually_nhds_iff.mp (h₁.and h₂)
  obtain ⟨M,w,hM,hw,hw',hd'⟩ := compact_fixed hv hd
  rw [← dist_eq_norm] at hd'
  obtain ⟨hh,hτ⟩ := hball hd'
  refine ⟨M,w,hM,hw,hw',hh.le,fun P => ?_⟩
  apply le_trans _ hτ.le
  unfold signal A
  rw [← sum_sub_distrib,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun z _ => ?_)
  rw [← smul_sub, ← map_sub, norm_smul, LinearIsometry.norm_map, Real.norm_eq_abs]

lemma central_error {ω η : ℝ} (h : D.Bounds l.sign ‖v‖ ω η m)
    (hv : 0 < ‖v‖) (hc : 0 < c) (hm : 0 < m)
    (hα : gain l ‖v‖ ∈ Set.Ioo c (2*c)) (hl : ‖drawn l v - f‖ ≤ 1/(32*m*c)) (x : Coeff D.n) :
    ‖D.localWave l v x 0 - (gain l ‖v‖ * D.u x) • f‖ ≤ 1 / (4 * m) * D.V x := by
  let t := gain l ‖v‖ * D.u x
  have hw := l.pos
  have hmain : ‖D.localWave l v x 0 - t • drawn l v‖ ≤ 1 / (32*m) * D.V x := by
    apply le_trans _ (h.central x)
    simp only [localWave, drawn, mix_apply, smul_sum, ← sum_sub_distrib]
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    rw [smul_smul t, smul_smul, ← sub_smul, norm_smul, Real.norm_eq_abs, LinearIsometry.norm_map,
      ← abs_of_pos hv, ← abs_mul, abs_of_pos hv]
    apply le_of_eq
    congr 1
    unfold t gain
    field_simp
  have hV := h.V_nonneg x
  have haux : ‖t • drawn l v - t • f‖ ≤ 1/(16*m) * D.V x := by
    rw [← smul_sub,norm_smul,Real.norm_eq_abs]
    have ht : |t| ≤ 2*c * D.V x := by
      unfold t
      rw [abs_mul,abs_of_pos (hc.trans hα.1)]
      exact mul_le_mul hα.2.le (h.upper x) (abs_nonneg _) (by positivity)
    exact (mul_le_mul ht hl (norm_nonneg _) (by positivity)).trans_eq (by field_simp; ring)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (t • drawn l v) _).trans
    ((add_le_add hmain haux).trans ?_)
  have : 0 ≤ (m : ℝ)⁻¹ * D.V x := by positivity
  rw [show (1:ℝ)/(32*m) = (m:ℝ)⁻¹/32 by ring, show (1:ℝ)/(16*m) = (m:ℝ)⁻¹/16 by ring,
    show (1:ℝ)/(4*m) = (m:ℝ)⁻¹/4 by ring]
  linarith

end Discrete
end SCSUpdate.SharpModel
