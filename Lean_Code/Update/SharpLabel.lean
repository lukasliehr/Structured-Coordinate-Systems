module

public import Lean_Code.Update.SharpLabelForms

@[expose] public section

/-! A lexicographic label cut as three one-dimensional cuts.
The active first label is isolated by its two neighboring prefix cuts.
The parallelogram law avoids a fixed loss when the two pieces rejoin. -/
noncomputable section
set_option autoImplicit false
open Finset Matrix
open scoped MatrixOrder Kronecker
namespace SCSUpdate.SharpModel
open Form

namespace Label

theorem parallelogram {I : Type} [Fintype I] (A : Form I) (x y : I → ℝ) :
    eval A (x+y) + eval A (x-y) = 2 * (eval A x + eval A y) := by
  simp only [eval, Read.form, Pi.add_apply, Pi.sub_apply, ← sum_add_distrib, Finset.mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem joined {I : Type} [Fintype I] {A : Form I} {K : ℝ} (hA : 0 ≤ A) (hK : 1 ≤ K)
    {s t r : I → ℝ} (hs : Controls K s A) (ht : Controls K t A) (hr : Controls K r A)
    {x u v : I → ℝ} (hu : s*x = u+v) (hv : t*x = u-v)
    (hz : t*(s*(u-r*v)) = u+r*v) :
    eval A (u+r*v) ≤ K^4 * eval A x := by
  have hk := zero_le_one.trans hK
  have h₁ : eval A (u+v) + eval A (u-v) ≤ 2 * K * eval A x := by
    rw [← hu, ← hv]
    linarith only [hs.apply x, ht.apply x]
  have h₂ : eval A (u+r*v) + eval A (u-r*v) ≤ K * (2 * K * eval A x) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ hk)
    rw [parallelogram, parallelogram]
    linarith only [hr.apply v, le_mul_of_one_le_left (eval_nonneg hA u) hK]
  have h₃ : eval A (u+r*v) ≤ K^2 * eval A (u-r*v) := by
    have hh := ht.apply (s * (u-r*v))
    rw [hz] at hh
    exact hh.trans ((mul_le_mul_of_nonneg_left (hs.apply _) hk).trans_eq (by ring))
  have h₄ : eval A (u+r*v) ≤ K^2 * eval A (u+r*v) :=
    le_mul_of_one_le_left (eval_nonneg hA _) (one_le_pow₀ hK)
  linarith only [h₄, h₃, mul_le_mul_of_nonneg_left h₂ (sq_nonneg K)]

end Label

namespace Config
open Label
variable {k n r Q : ℕ} [NeZero Q] (C : Config k n r Q)

theorem label_power (j₁ j₂ : Fin k) (x : Col k n r → ℝ) :
    C.V (reflect (labelMask j₁ j₂) x) ≤ C.changeCost^2 * C.V x := by
  classical
  let s (i : Col k n r) := cut j₁.val i.1.1.1
  let t (i : Col k n r) := cut (j₁.val+1) i.1.1.1
  let a (i : Col k n r) := cut j₂.val i.1.2.1
  let u (i : Col k n r) := if i.1.1.1 = j₁ then 0 else s i * x i
  let v (i : Col k n r) := if i.1.1.1 = j₁ then x i else 0
  have hu : s*x = u+v := by
    funext i
    by_cases h : i.1.1.1 = j₁ <;> simp [u,v,h,s,cut]
  have hv : t*x = u-v := by
    funext i
    rcases lt_trichotomy i.1.1.1 j₁ with h | h | h
    · simp [t,s,u,v,h.ne,cut,h,h.le]
    · simp [t,u,v,h,cut]
    · simp [t,s,u,v,h.ne',cut,h.not_gt,h.not_ge]
  have hz : t*(s*(u-a*v)) = u+a*v := by
    funext i
    rcases lt_trichotomy i.1.1.1 j₁ with h | h | h
    · simp [t,s,u,v,h.ne,cut,h,h.le]
    · simp [t,s,u,v,h,cut]
    · simp [t,s,u,v,h.ne',cut,h.not_gt,h.not_ge]
  have he : reflect (labelMask j₁ j₂) x = u+a*v := by
    funext i
    rcases lt_trichotomy i.1.1.1 j₁ with h | h | h
    · simp [reflect,labelMask,u,v,h,h.ne,s,cut]
    · by_cases hi : i.1.2.1 < j₂ <;>
        simp [reflect,labelMask,u,v,h,a,cut,hi]
    · simp [reflect,labelMask,u,v,h.not_gt,h.ne',s,cut]
  rw [← sq_le_sq₀ (C.V_nonneg _) (mul_nonneg (sq_nonneg _) (C.V_nonneg _)),
    mul_pow, ← pow_mul, C.V_sq, C.V_sq, he]
  exact joined C.total_nonneg C.one_changeCost (C.cut_total j₁.val).1
    (C.cut_total (j₁.val+1)).1 (C.cut_total j₂.val).2 hu hv hz

/-- Label component of the three-reflection prefix estimate. -/
theorem label_bound {ω : ℝ} (hω : 0 < ω) (hω1 : ω ≤ 1/8) (hp : C.p-1 ≤ ω/20000)
    (j₁ j₂ : Fin k) (x : Col k n r → ℝ) :
    C.V (reflect (labelMask j₁ j₂) x) ≤ (1 + ω/8) * C.V x := by
  refine (C.label_power j₁ j₂ x).trans (mul_le_mul_of_nonneg_right ?_ (C.V_nonneg _))
  have h₁ : C.changeCost ≤ 1 + ω/32 := by unfold changeCost; linarith
  have h₂ : C.changeCost ≤ 2 := by linarith
  nlinarith [C.one_changeCost]

end Config
end SCSUpdate.SharpModel
