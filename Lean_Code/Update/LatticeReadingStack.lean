module

public import Lean_Code.Update.LatticeReadingReindex

@[expose] public section

/-! Simultaneously observe finitely many operators with common input,
retaining their individual output coordinates. -/
noncomputable section
set_option autoImplicit false

open Finset
namespace SCSUpdate.Lattice
namespace Readings

variable {I κ : Type} [Fintype κ] {J : κ → Type} [∀ i, Fintype (J i)] {p C : ℝ}

theorem sigma_norm {E : Type} [NormedAddCommGroup E] (hp : 0 < p) (x : (Σ i, J i) → E) :
    countNorm p x = countNorm p (fun i => countNorm p (fun j => x ⟨i,j⟩)) := by
  rw [← Real.rpow_left_inj (countNorm_nonneg _ _) (countNorm_nonneg _ _) hp.ne',
    countNorm_rpow hp, countNorm_rpow hp, Fintype.sum_sigma]
  refine sum_congr rfl fun i _ => ?_
  rw [Real.norm_of_nonneg (countNorm_nonneg _ _), countNorm_rpow hp]

theorem sigma_le {E G : Type} [NormedAddCommGroup E] [NormedAddCommGroup G]
    {J' : κ → Type} [∀ i, Fintype (J' i)] (hp : 0 < p) (hC : 0 ≤ C)
    (x : (Σ i, J i) → E) (y : (Σ i, J' i) → G)
    (h : ∀ i, countNorm p (fun j => x ⟨i,j⟩) ≤ C * countNorm p (fun j => y ⟨i,j⟩)) :
    countNorm p x ≤ C * countNorm p y := by
  rw [countNorm_le_iff hp hC, Fintype.sum_sigma, Fintype.sum_sigma, mul_sum]
  exact sum_le_sum fun i _ => (countNorm_le_iff hp hC _ _).mp (h i)

variable (R : κ → Readings I)

def stack : Readings I where
  K := Σ i, (R i).K
  ch k := (R k.1).ch k.2

def stackEquiv : (Σ i, (R i).Out) ≃ (stack R).Out where
  toFun x := ⟨⟨x.1,x.2.1⟩,x.2.2⟩
  invFun x := ⟨x.1.1,x.1.2,x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def stackOp (A : ∀ i, Op I (J i)) : Op I (Σ i, J i) where
  toFun x j := A j.1 x j.2
  map_add' x y := by funext j; simp
  map_smul' t x := by funext j; simp

theorem stack_peak (h : ∀ i, (R i).peak C) : (stack R).peak C :=
  fun k g => h k.1 k.2 g

theorem stack_cost (hp : 0 < p) : (stack R).cost p = countNorm p (fun i => (R i).cost p) := by
  apply (Real.rpow_left_inj (cost_nonneg _ _) (countNorm_nonneg _ _) hp.ne').mp
  rw [cost_rpow _ hp, countNorm_rpow hp]
  change (∑ k : Σ i, (R i).K, ((R k.1).ch k.2).mass * ∑ g, ((R k.1).ch k.2).env g ^ p) = _
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun i _ => ?_
  rw [Real.norm_of_nonneg (cost_nonneg _ _), cost_rpow _ hp]

variable [Fintype I]

theorem stack_read (p : ℝ) (x : I → ℂ) (i : κ) :
    (fun z => (stack R).read p x (stackEquiv R ⟨i,z⟩)) = (R i).read p x := rfl

theorem stack_env (σ : I → ℝ) (p : ℝ) (x : I → ℝ) (i : κ) :
    (fun z => (stack R).env σ p x (stackEquiv R ⟨i,z⟩)) = (R i).env σ p x := rfl

theorem stack_env_norm (σ : I → ℝ) (hp : 0 < p) (x : I → ℝ) :
    countNorm p ((stack R).env σ p x) =
      countNorm p (fun i => countNorm p ((R i).env σ p x)) := by
  rw [← countNorm_reindex p (stackEquiv R), sigma_norm hp]
  rfl

theorem stack_read_norm (hp : 0 < p) (x : I → ℂ) :
    countNorm p ((stack R).read p x) =
      countNorm p (fun i => countNorm p ((R i).read p x)) := by
  rw [← countNorm_reindex p (stackEquiv R), sigma_norm hp]
  rfl

variable {R}

theorem Observe.stack {A : ∀ i, Op I (J i)} (hp : 0 < p) (hC : 0 ≤ C)
    (h : ∀ i, (R i).Observe p C (A i)) :
    (Readings.stack R).Observe p C (stackOp A) := by
  constructor
  · intro x
    rw [← countNorm_reindex p (stackEquiv R)]
    exact sigma_le hp hC _ _ fun i => (h i).upper x
  · choose D hd hi using fun i => (h i).inverse
    let V (i : κ) := (D i).comp (LinearMap.funLeft ℂ ℂ (fun z => stackEquiv R ⟨i,z⟩))
    let U : COp (Readings.stack R).Out (Σ i, J i) :=
      LinearMap.pi fun j => (LinearMap.proj j.2).comp (V j.1)
    refine ⟨U, ?_, ?_⟩
    · intro y
      conv_rhs => rhs; rw [← countNorm_reindex p (stackEquiv R)]
      exact sigma_le hp hC _ _ fun i => hd i (fun z => y (stackEquiv R ⟨i,z⟩))
    · intro x
      funext j
      exact congrFun (hi j.1 x) j.2

end Readings
end SCSUpdate.Lattice
