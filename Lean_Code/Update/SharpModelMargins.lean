module

public import Lean_Code.Update.SharpModelAssembly

@[expose] public section

/-! The order of scalar choices is explicit here. All upper bounds below
hold simultaneously for one choice of parameters. -/
noncomputable section
set_option autoImplicit false
open Matrix Finset
open scoped MatrixOrder Kronecker
namespace SCSUpdate.SharpModel
open Config

namespace Margins

variable {β γ ω η t e δ μ ε : ℝ}

theorem first (ht : 0 < t) (hβ : 0 < β) :
    ∃ μ : ℝ, 0 < μ ∧ 48*μ ≤ 1 ∧ 120*μ ≤ t ∧ μ ≤ β ∧ 4*μ ≤ β^2 ∧ 4*μ ≤ t^2 := by
  let d := min (min (1/48 : ℝ) (t/120)) (min β (min (β^2/4) (t^2/4)))
  have hd : 0 < d := by unfold d; positivity
  have h₁ : d ≤ min (min (1/48 : ℝ) (t/120)) (min β (min (β^2/4) (t^2/4))) := le_rfl
  simp only [le_min_iff] at h₁
  exact ⟨d,hd,by linarith,by linarith,by linarith,by linarith,by linarith⟩

theorem second {K : ℝ} (hK : 0 < K) (hω : 0 < ω) (ht : 0 < t)
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r) :
    ∃ ε δ B : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ε ≤ 1 / (1000000*m^2*(r:ℝ)) ∧
      0 < δ ∧ δ ≤ 1 ∧ δ ≤ t ∧ 1 ≤ B ∧ (B^2)⁻¹ ≤ ε ∧
      K * Real.sqrt δ ≤ ε ∧ 166 * K * ε + 40 * (ω / 10000) ≤ ω / 32 := by
  let ε := min 1 (min (1 / (1000000*m^2*(r:ℝ))) (ω / (10000*K)))
  have he : 0 < ε := by unfold ε; positivity
  have he₁ : ε ≤ 1 := min_le_left _ _
  have he₂ := (le_min_iff.mp (show ε ≤ min (1 / (1000000*m^2*(r:ℝ))) (ω / (10000*K))
      from min_le_right _ _))
  let δ := min (min 1 t) ((ε/K)^2)
  have hd : 0 < δ := by unfold δ; positivity
  have h₁ : δ ≤ min 1 t := min_le_left _ _
  have h₂ : δ ≤ (ε/K)^2 := min_le_right _ _
  refine ⟨ε, δ, (Real.sqrt ε)⁻¹, he, he₁, he₂.1, hd, (le_min_iff.mp h₁).1,
    (le_min_iff.mp h₁).2, ?_, ?_, ?_, ?_⟩
  · exact one_le_inv₀ (Real.sqrt_pos.mpr he) |>.mpr
      ((Real.sqrt_le_sqrt he₁).trans_eq Real.sqrt_one)
  · rw [inv_pow, inv_inv, Real.sq_sqrt he.le]
  · rw [mul_comm, ← le_div_iff₀ hK]
    exact (Real.sqrt_le_sqrt h₂).trans_eq (Real.sqrt_sq (by positivity))
  · have := (le_div_iff₀ (by positivity : 0 < 10000*K)).mp he₂.2
    linarith


theorem guard {U J : ℝ} (hω : 0 < ω) (hβ : 0 < β) (_hJ : 0 < J) :
    ∃ (T : ℝ) (g : ℕ), 1 ≤ T ∧ J ≤ T ∧ U/T^2 ≤ ω/64 ∧ 0 < g ∧ T^2/g ≤ β := by
  let T := max (max 1 J) (Real.sqrt (U / (ω/64)))
  have ht : max 1 J ≤ T := le_max_left _ _
  have ht' : 1 ≤ T := (le_max_left _ _).trans ht
  have ht₀ := zero_lt_one.trans_le ht'
  obtain ⟨g,hg⟩ := exists_nat_gt (T^2/β)
  have hg₀ : (0:ℝ) < g := (by positivity : 0 < T^2/β).trans hg
  refine ⟨T, g, ht', (le_max_right _ _).trans ht, ?_, by exact_mod_cast hg₀,
    (div_le_iff₀ hg₀).mpr (by rw [mul_comm]; exact ((div_lt_iff₀ hβ).mp hg).le)⟩
  rw [div_le_iff₀ (by positivity), mul_comm, ← div_le_iff₀ (by positivity : 0 < ω/64)]
  have he : Real.sqrt (U / (ω/64)) ≤ T := le_max_right _ _
  exact (le_max_left _ _).trans ((Real.sq_sqrt' (x := U/(ω/64))).symm.trans_le
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) he _))

theorem final_small {B H T t₀ d₀ p : ℝ} (hp : 1 < p) (hT : 1 ≤ T) (ht : 0 < t₀)
    (hd : 0 < d₀) (hη : 0 < η) (hω : 0 < ω) (hβ : 0 < β) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ e : ℝ, 0 < e ∧ e ≤ 1 / 2 ∧ e ≤ d₀ ∧ e ≤ t₀ ∧ e ≤ ε ∧ e ≤ (p - 1) / 2 ∧
      100*T^2*e ≤ δ ∧ 100*T^2*e ≤ ω/4 ∧ (1+H^2+B^2)*e ≤ β ∧ 6*T^2*e ≤ η := by
  let e := min (min (1/2) (min d₀ t₀)) (min (min ε ((p - 1)/2))
    (min (min δ (ω/4) / (100*T^2)) (min (β / (1+H^2+B^2)) (η/(6*T^2)))))
  have he : 0 < e := by
    have := sub_pos.mpr hp
    unfold e
    positivity
  have h : e ≤ min (min (1/2) (min d₀ t₀)) (min (min ε ((p - 1)/2))
      (min (min δ (ω/4) / (100*T^2)) (min (β / (1+H^2+B^2)) (η/(6*T^2))))) := le_rfl
  simp only [le_min_iff] at h
  obtain ⟨⟨he₁,hd',ht'⟩,⟨hε',hp'⟩,ha,hb,hc⟩ := h
  rw [le_div_iff₀ (by positivity), le_min_iff] at ha
  rw [le_div_iff₀ (by positivity)] at hb hc
  exact ⟨e,he,he₁,hd',ht',hε',hp',by linarith, by linarith, by linarith, by linarith⟩

end Margins
end SCSUpdate.SharpModel
