module

public import Lean_Code.Update.LatticePairPhase

@[expose] public section

/-! Transfer simultaneous decoding back to real arrays. The real part
is taken only after applying the full complex decoder. -/
noncomputable section
set_option autoImplicit false

open Finset Filter ShowcaseProofs.D
open scoped ENNReal Topology ComplexConjugate
namespace SCSUpdate.Lattice
namespace Pairing

open Readings

variable {I : Type} [Fintype I] {p K C : ℝ}

def Packed (A B : Op I I) (p C : ℝ) : Prop :=
  ∃ D : ((I → ℝ) × (I → ℝ)) →ₗ[ℝ] (I → ℝ), (∀ x, D (A x, B x) = x) ∧
    ∀ y z, countNorm p (A (D (y,z))) + countNorm p (B (D (y,z))) ≤
      C * (countNorm p y + countNorm p z)

theorem Packed.mono {A B : Op I I} {C' : ℝ} (h : Packed A B p C) (hC : C ≤ C') :
    Packed A B p C' := by
  obtain ⟨D,h₁,h₂⟩ := h
  exact ⟨D,h₁,fun y z => (h₂ y z).trans (mul_le_mul_of_nonneg_right hC
    (add_nonneg (countNorm_nonneg _ _) (countNorm_nonneg _ _)))⟩

def pack (U V : COp I I) : ((I → ℝ) × (I → ℝ)) →ₗ[ℝ] (Bool → I → ℂ) where
  toFun x i := if i then U (lift x.1) else V (lift x.2)
  map_add' x y := by
    have hl (a b : I → ℝ) : lift (a+b) = lift a + lift b := by funext i; simp [lift]
    funext i
    cases i <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, hl, map_add] <;> rfl
  map_smul' t x := by
    have hl (a : I → ℝ) : lift (t • a) = (t:ℂ) • lift a := by
      funext i
      simp [lift]
    funext i j
    cases i <;> simp [hl, Complex.real_smul]

def projectRe (I : Type) : (I → ℂ) →ₗ[ℝ] (I → ℝ) where
  toFun := re
  map_add' _ _ := rfl
  map_smul' t x := by
    funext j
    simp [re, Complex.real_smul]

theorem decode_normal {A B : Op I I} {S : Bool → COp I I}
    (hp : 0 < p) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hA : Normal p K A (S true)) (hB : Normal p K B (S false)) (hD : Decoder S p C) :
    Packed A B p (2 * K * (C * K)) := by
  obtain ⟨U,hu,hU⟩ := hA
  obtain ⟨V,hv,hV⟩ := hB
  obtain ⟨D,hd,hbound⟩ := hD
  let L := (D.restrictScalars ℝ).comp (pack U V)
  refine ⟨(projectRe I).comp L, ?_, ?_⟩
  · intro x
    have he : pack U V (A x,B x) = fun i => S i (lift x) := by
      funext i
      cases i with
      | false =>
        change V (lift (B x)) = S false (lift x)
        rw [← hV, LinearMap.comp_apply, extend_lift]
      | true =>
        change U (lift (A x)) = S true (lift x)
        rw [← hU, LinearMap.comp_apply, extend_lift]
    change re (D (pack U V (A x,B x))) = x
    rw [he, hd]
    rfl
  · intro y z
    let x := D (pack U V (y,z))
    have hj : dataNorm p (pack U V (y,z)) ≤ K * (countNorm p y + countNorm p z) := by
      rw [dataNorm, Fintype.sum_bool, mul_add]
      have h₁ := hu.1 (lift y)
      have h₂ := hv.1 (lift z)
      rw [norm_lift] at h₁ h₂
      exact add_le_add h₁ h₂
    have hb (i : Bool) : countNorm p (S i x) ≤ C * K * (countNorm p y + countNorm p z) := by
      rw [mul_assoc]
      exact (hbound (pack U V (y,z)) i).trans (mul_le_mul_of_nonneg_left hj hC)
    have h₁ : countNorm p (A (re x)) ≤ K * (C * K * (countNorm p y + countNorm p z)) := by
      refine (norm_re A hp x).trans ((hu.2 _).trans (mul_le_mul_of_nonneg_left ?_ hK))
      rw [← LinearMap.comp_apply, hU]
      exact hb true
    have h₂ : countNorm p (B (re x)) ≤ K * (C * K * (countNorm p y + countNorm p z)) := by
      refine (norm_re B hp x).trans ((hv.2 _).trans (mul_le_mul_of_nonneg_left ?_ hK))
      rw [← LinearMap.comp_apply, hV]
      exact hb false
    exact (add_le_add h₁ h₂).trans_eq (by ring)

/-- The constant is independent of the two periods and normalizing scalars. -/
theorem uniform {d : ℕ} [NeZero d] (W : Window) (a b : Fin d → ℝ)
    (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m n : ℕ) [NeZero m] [NeZero n], 2 ≤ m → 2 ≤ n →
      ∀ p : ℝ, W.covers p → ∀ (u v : ℝ), 0 < u → 0 < v →
      ∀ (A B : Op (BiGrid d m n) (BiGrid d m n)),
      Normal p K A (posOp m n a 0 u) → Normal p K B (posOp m n 0 b v) → Packed A B p C := by
  let weights : Bool → Fin (d+d) → ℝ := fun i =>
    if i then Fin.append a (0 : Fin d → ℝ) else Fin.append (0 : Fin d → ℝ) b
  obtain ⟨C,hC,h⟩ := exists_decoder W weights
  refine ⟨2 * K * (C * K), by positivity, ?_⟩
  intro m n _ _ hm hn p hp u v _ _ A B ha hb
  have hd := h (periods_ge hm hn) (project_surj d m n)
    (fun i => if i then Real.log u else Real.log v) p hp
  exact decode_normal (W.pos hp) hK hC ha hb hd

end Pairing
end SCSUpdate.Lattice
