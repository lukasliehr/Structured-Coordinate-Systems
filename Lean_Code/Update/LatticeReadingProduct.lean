module

public import Lean_Code.Update.LatticeReadingComplex

@[expose] public section

/-! Exact formulas for the coefficient and envelope maps of products. -/
noncomputable section
set_option autoImplicit false

open Finset
namespace SCSUpdate.Lattice
namespace Readings

section Scalar

variable {I : Type} (R : Readings I)

theorem env_nonneg (k : R.K) (g : (R.ch k).G) : 0 ≤ (R.ch k).env g :=
  (norm_nonneg _).trans ((R.ch k).dom _)

theorem cost_nonneg (p : ℝ) : 0 ≤ R.cost p :=
  Real.rpow_nonneg (sum_nonneg fun k _ => mul_nonneg (R.ch k).pos.le
    (sum_nonneg fun g _ => Real.rpow_nonneg (R.env_nonneg k g) _)) _

theorem cost_rpow {p : ℝ} (hp : 0 < p) :
    R.cost p ^ p = ∑ k, (R.ch k).mass * ∑ z, (R.ch k).env z ^ p :=
  Real.rpow_inv_rpow (sum_nonneg fun k _ => mul_nonneg (R.ch k).pos.le
    (sum_nonneg fun g _ => Real.rpow_nonneg (R.env_nonneg k g) _)) hp.ne'

variable [Fintype I] [DecidableEq I]

theorem read_single (p : ℝ) (i : I) (z : R.Out) :
    R.read p (Pi.single i 1) z = R.coeff p i z := by
  simp [read, Pi.single_apply, ite_mul]

theorem env_single (σ : I → ℝ) (p : ℝ) (i : I) (z : R.Out) :
    R.env σ p (Pi.single i 1) z = R.envelope σ p i z := by
  simp [env, Pi.single_apply, ite_mul]

end Scalar

section Pair
variable {I I' : Type} (R : Readings I) (S : Readings I')

theorem pair_peak {C D : ℝ} (hR : R.peak C) (hS : S.peak D) :
    (R.pair S).peak (C * D) := by
  rintro ⟨k,l⟩ ⟨u,v⟩
  exact mul_le_mul (hR k u) (hS l v) (S.env_nonneg _ _) ((R.env_nonneg k u).trans (hR k u))

theorem pair_cost (p : ℝ) : (R.pair S).cost p = R.cost p * S.cost p := by
  have hn {J : Type} (T : Readings J) : 0 ≤ ∑ k, (T.ch k).mass * ∑ g, (T.ch k).env g ^ p :=
    sum_nonneg fun k _ => mul_nonneg (T.ch k).pos.le
      (sum_nonneg fun g _ => Real.rpow_nonneg (T.env_nonneg k g) _)
  unfold cost Channels.cost
  rw [← Real.mul_rpow (hn R) (hn S)]
  congr 1
  change (∑ z : R.K × S.K, (R.ch z.1).mass * (S.ch z.2).mass *
    ∑ y : (R.ch z.1).G × (S.ch z.2).G, ((R.ch z.1).env y.1 * (S.ch z.2).env y.2)^p) = _
  rw [Fintype.sum_prod_type, sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [Real.mul_rpow (R.env_nonneg _ _) (S.env_nonneg _ _), ← mul_sum, ← sum_mul]
  ring

theorem pair_coeff (p : ℝ) (i : I × I') (z : R.Out × S.Out) :
    (R.pair S).coeff p i (R.pairEquiv S z) = R.coeff p i.1 z.1 * S.coeff p i.2 z.2 := by
  rcases z with ⟨⟨k,g⟩,⟨l,h⟩⟩
  change ((R.ch k).mass * (S.ch l).mass)^p⁻¹ •
    ((R.ch k).phase i.1 * (S.ch l).phase i.2 *
      ((R.ch k).f (g - (R.ch k).a i.1) * (S.ch l).f (h - (S.ch l).a i.2))) = _
  simp only [coeff, Complex.real_smul, Real.mul_rpow (R.ch k).pos.le (S.ch l).pos.le,
    Complex.ofReal_mul]
  ring

theorem pair_envelope (σ : I → ℝ) (τ : I' → ℝ) (p : ℝ) (i : I × I') (z : R.Out × S.Out) :
    (R.pair S).envelope (fun j => σ j.1 * τ j.2) p i (R.pairEquiv S z) =
      R.envelope σ p i.1 z.1 * S.envelope τ p i.2 z.2 := by
  rcases z with ⟨⟨k,g⟩,⟨l,h⟩⟩
  change ((R.ch k).mass * (S.ch l).mass)^p⁻¹ * (σ i.1 * τ i.2 *
    ((R.ch k).env (g - (R.ch k).a i.1) * (S.ch l).env (h - (S.ch l).a i.2))) = _
  simp only [envelope, Real.mul_rpow (R.ch k).pos.le (S.ch l).pos.le]
  ring

variable [Fintype I] [Fintype I']

theorem pair_read (p : ℝ) (x : I × I' → ℂ) :
    (fun z => (R.pair S).read p x (R.pairEquiv S z)) =
      ComplexOps.pair (R.read p) (S.read p) x := by
  classical
  have he : (LinearMap.funLeft ℂ ℂ (R.pairEquiv S)).comp ((R.pair S).read p) =
      ComplexOps.pair (R.read p) (S.read p) := by
    apply ComplexOps.op_ext
    intro i
    funext z
    change (R.pair S).read p (Pi.single i 1) (R.pairEquiv S z) = _
    rw [read_single, pair_coeff, ComplexOps.pair_single, read_single, read_single]
  exact LinearMap.congr_fun he x

theorem pair_env (σ : I → ℝ) (τ : I' → ℝ) (p : ℝ) (x : I × I' → ℝ) :
    (fun z => (R.pair S).env (fun i => σ i.1 * τ i.2) p x (R.pairEquiv S z)) =
      Lattice.pair (R.env σ p) (S.env τ p) x := by
  classical
  have he : (LinearMap.funLeft ℝ ℝ (R.pairEquiv S)).comp
      ((R.pair S).env (fun i => σ i.1 * τ i.2) p) =
      Lattice.pair (R.env σ p) (S.env τ p) := by
    apply op_ext
    intro i
    funext z
    change (R.pair S).env (fun i => σ i.1 * τ i.2) p (Pi.single i 1) (R.pairEquiv S z) = _
    rw [env_single, pair_envelope, Lattice.pair_single, env_single, env_single]
  exact LinearMap.congr_fun he x

end Pair

section Tensor
variable {d : ℕ} {I : Fin d → Type} (R : ∀ i, Readings (I i))

theorem tensor_peak {C : Fin d → ℝ} (hR : ∀ i, (R i).peak (C i)) :
    (tensor R).peak (∏ i, C i) := by
  intro k g
  exact prod_le_prod₀ (s := univ) (fun i _ => (R i).env_nonneg (k i) (g i)) (fun i _ => hR i (k i) (g i))

theorem tensor_cost (p : ℝ) : (tensor R).cost p = ∏ i, (R i).cost p := by
  have hn (i : Fin d) : 0 ≤ ∑ k, ((R i).ch k).mass * ∑ g, ((R i).ch k).env g ^ p :=
    sum_nonneg fun k _ => mul_nonneg ((R i).ch k).pos.le
      (sum_nonneg fun g _ => Real.rpow_nonneg ((R i).env_nonneg k g) _)
  simp only [cost, Channels.cost]
  rw [Real.finsetProd_rpow _ _ (fun i _ => hn i), Fintype.prod_sum]
  congr 1
  change (∑ k : ∀ i, (R i).K, (∏ i, ((R i).ch (k i)).mass) *
    ∑ y : ∀ i, ((R i).ch (k i)).G, (∏ i, ((R i).ch (k i)).env (y i)) ^ p) = _
  refine sum_congr rfl fun k _ => ?_
  rw [prod_mul_distrib, Fintype.prod_sum]
  congr 1
  exact sum_congr rfl fun y _ =>
    (Real.finsetProd_rpow _ _ (fun i _ => (R i).env_nonneg (k i) (y i)) _).symm

theorem tensor_coeff (p : ℝ) (x : ∀ i, I i) (z : ∀ i, (R i).Out) :
    (tensor R).coeff p x (tensorEquiv R z) = ∏ i, (R i).coeff p (x i) (z i) := by
  let c (i : Fin d) := (R i).ch (z i).1
  change (∏ i, (c i).mass)^p⁻¹ •
    ((∏ i, (c i).phase (x i)) * ∏ i, (c i).f ((z i).2 - (c i).a (x i))) = _
  rw [← Real.finsetProd_rpow _ _ (fun i _ => (c i).pos.le)]
  simp only [coeff, c, Complex.real_smul, Complex.ofReal_prod, prod_mul_distrib]

theorem tensor_envelope (σ : ∀ i, I i → ℝ) (p : ℝ) (x : ∀ i, I i) (z : ∀ i, (R i).Out) :
    (tensor R).envelope (fun j => ∏ i, σ i (j i)) p x (tensorEquiv R z) =
      ∏ i, (R i).envelope (σ i) p (x i) (z i) := by
  let c (i : Fin d) := (R i).ch (z i).1
  change (∏ i, (c i).mass)^p⁻¹ *
    ((∏ i, σ i (x i)) * ∏ i, (c i).env ((z i).2 - (c i).a (x i))) = _
  rw [← Real.finsetProd_rpow _ _ (fun i _ => (c i).pos.le)]
  simp only [envelope, c, prod_mul_distrib]

variable [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]

theorem tensor_read (p : ℝ) (x : (∀ i, I i) → ℂ) :
    (fun z => (tensor R).read p x (tensorEquiv R z)) =
      ComplexOps.tensor (fun i => (R i).read p) x := by
  have he : (LinearMap.funLeft ℂ ℂ (tensorEquiv R)).comp ((tensor R).read p) =
      ComplexOps.tensor (fun i => (R i).read p) := by
    apply ComplexOps.op_ext
    intro j
    funext z
    change (tensor R).read p (Pi.single j 1) (tensorEquiv R z) = _
    rw [read_single, tensor_coeff, ComplexOps.tensor_single]
    exact prod_congr rfl fun i _ => ((R i).read_single _ _ _).symm
  exact LinearMap.congr_fun he x

theorem tensor_env (σ : ∀ i, I i → ℝ) (p : ℝ) (x : (∀ i, I i) → ℝ) :
    (fun z => (tensor R).env (fun j => ∏ i, σ i (j i)) p x (tensorEquiv R z)) =
      Lattice.tensor (fun i => (R i).env (σ i) p) x := by
  have he : (LinearMap.funLeft ℝ ℝ (tensorEquiv R)).comp
      ((tensor R).env (fun j => ∏ i, σ i (j i)) p) =
      Lattice.tensor (fun i => (R i).env (σ i) p) := by
    apply op_ext
    intro j
    funext z
    change (tensor R).env (fun j => ∏ i, σ i (j i)) p (Pi.single j 1) (tensorEquiv R z) = _
    rw [env_single, tensor_envelope, Lattice.tensor_single]
    exact prod_congr rfl fun i _ => ((R i).env_single _ _ _ _).symm
  exact LinearMap.congr_fun he x

end Tensor
end Readings
end SCSUpdate.Lattice
