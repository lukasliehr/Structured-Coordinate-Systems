module

public import Lean_Code.Update.LatticeLetters

@[expose] public section

/-! A single real channel and an arbitrary nonnegative majorant. We record
the exact complex readout on real inputs so its inverse is a reindexing. -/

noncomputable section
namespace SCSUpdate.Lattice
open Finset Sites ShowcaseProofs.D
namespace Local

structure Sensor (I G : Type) where
  m : ℝ
  pos : 0 < m
  f : G → ℝ
  env : G → ℝ
  dom : ∀ i, |f i| ≤ env i
  key : I → G

namespace Sensor
variable {I G : Type} [Fintype I] [AddCommGroup G] [Fintype G] {p C : ℝ}
  (A : Sensor I G)

abbrev bank : Readings I where
  K := Unit
  ch _ := {
    G := G
    f z := A.f z
    env := A.env
    dom z := by rw [Complex.norm_real,Real.norm_eq_abs]; exact A.dom _
    mass := A.m
    pos := A.pos
    a := A.key
    phase _ := 1
    unit _ := norm_one }

def idx : G ≃ A.bank.Out where
  toFun g := ⟨(),g⟩
  invFun q := q.2
  left_inv _ := rfl
  right_inv _ := rfl

def main (p : ℝ) (x : I → ℝ) (g : G) :=
  A.m ^ p⁻¹ * ∑ i, x i * A.f (g - A.key i)

def side (σ : I → ℝ) (p : ℝ) (x : I → ℝ) (g : G) :=
  A.m ^ p⁻¹ * ∑ i, (x i * σ i) * A.env (g - A.key i)

theorem read (p : ℝ) (x : I → ℝ) (g : G) :
    A.bank.read p (fun i => (x i:ℂ)) (A.idx g) = (A.main p x g:ℂ) := by
  change (∑ i, (x i:ℂ) * (A.m ^ p⁻¹ • (1 * (A.f (g - A.key i) : ℂ)))) = _
  rw [main,mul_sum,Complex.ofReal_sum]
  exact sum_congr rfl fun i _ => by rw [one_mul,Complex.real_smul]; push_cast; ring

theorem env_eq (σ : I → ℝ) (p : ℝ) (x : I → ℝ) (g : G) :
    A.bank.env σ p x (A.idx g) = A.side σ p x g := by
  change (∑ i, x i * (A.m ^ p⁻¹ * (σ i * A.env (g - A.key i)))) = _
  rw [side,mul_sum]
  exact sum_congr rfl fun i _ => by ring

theorem env_norm (σ : I → ℝ) (p : ℝ) (x : I → ℝ) :
    countNorm p (A.bank.env σ p x) = countNorm p (A.side σ p x) := by
  rw [← countNorm_reindex p A.idx]
  simp only [A.env_eq]

theorem observe {V : Op I G} (hC : 1 ≤ C) (hV : ∀ x, A.main p x = V x) :
    A.bank.Observe p C V := by
  have he (x : I → ℝ) (g : G) : A.bank.read p (fun i => (x i:ℂ)) (A.idx g) = (V x g:ℂ) := by
    rw [A.read,hV]
  constructor
  · intro x
    rw [← countNorm_reindex p A.idx]
    simp only [he]
    have h : countNorm p (fun g => (V x g:ℂ)) = countNorm p (V x) := by simp [countNorm]
    exact h.trans_le (le_mul_of_one_le_left (countNorm_nonneg _ _) hC)
  · refine ⟨LinearMap.funLeft ℂ ℂ A.idx, fun y => ?_, fun x => funext (he x)⟩
    exact (countNorm_reindex p A.idx y).trans_le
      (le_mul_of_one_le_left (countNorm_nonneg _ _) hC)

omit [Fintype I] in
theorem cost (_hp : 0 < p) : A.bank.cost p = A.m ^ p⁻¹ * countNorm p A.env := by
  have hn (g : G) : 0 ≤ A.env g := (abs_nonneg _).trans (A.dom g)
  change (∑ _ : Unit, A.m * ∑ g, A.env g ^ p) ^ p⁻¹ = _
  simp only [Fintype.sum_unique, countNorm, Real.norm_of_nonneg (hn _)]
  rw [Real.mul_rpow A.pos.le (sum_nonneg (fun i _ => Real.rpow_nonneg (hn i) _))]

omit [Fintype I] in
theorem cost_le (hp : 1 ≤ p) : A.bank.cost p ≤ A.m ^ p⁻¹ * ∑ g, A.env g := by
  have h := countNorm_antitone zero_lt_one hp A.env
  have hn (g : G) : 0 ≤ A.env g := (abs_nonneg _).trans (A.dom g)
  rw [A.cost (zero_lt_one.trans_le hp)]
  refine mul_le_mul_of_nonneg_left (h.trans_eq ?_) (Real.rpow_nonneg A.pos.le _)
  simp [countNorm,Real.norm_of_nonneg (hn _)]

omit [Fintype I] in
theorem peak_le (h : ∑ g, A.env g ≤ C) : A.bank.peak C := by
  have hn (g : G) : 0 ≤ A.env g := (abs_nonneg _).trans (A.dom g)
  exact fun _ g => (single_le_sum (f := A.env) (fun i _ => hn i) (mem_univ g)).trans h

end Sensor

section Convolution
variable {G : Type} [AddCommGroup G] [Fintype G] {p : ℝ}

def roll (f x : G → ℝ) (z : G) := ∑ t, x t * f (z-t)

theorem roll_shift (f x : G → ℝ) :
    roll f x = ∑ t, f t • (fun z => x (z-t)) := by
  funext z
  rw [roll, ← (Equiv.subLeft z).sum_comp (fun t => x t * f (z-t)), Finset.sum_apply]
  simp only [Equiv.subLeft_apply,sub_sub_cancel,Pi.smul_apply,smul_eq_mul,mul_comm]

theorem roll_bound (hp : 1 ≤ p) (f x : G → ℝ) :
    countNorm p (roll f x) ≤ (∑ t, |f t|) * countNorm p x := by
  rw [roll_shift]
  refine (countNorm_sum_le hp _ _).trans_eq ?_
  rw [sum_mul]
  refine sum_congr rfl fun t _ => ?_
  rw [countNorm_smul (zero_lt_one.trans_le hp),Real.norm_eq_abs]
  exact congrArg (|f t| * ·) (countNorm_reindex p (Equiv.subRight t) x)

theorem roll_add (f g x : G → ℝ) : roll (f+g) x = roll f x + roll g x := by
  funext z; simp [roll,mul_add,sum_add_distrib]

end Convolution
end Local
end SCSUpdate.Lattice
