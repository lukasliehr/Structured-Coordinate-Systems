module

public import Lean_Code.Update.LatticeMeasureGrouping

@[expose] public section

/-! Identification of the channel matrices with the five-mode model. -/

noncomputable section
open Finset
namespace SCSUpdate.Lattice
open Channels
namespace MeasureSite
open SCSUpdate.SharpModel.Triples (phase phase_unit phase_sum)
variable {I J U : Type} [Fintype I] [AddCommGroup J] [Fintype J] [DecidableEq J]
  [Fintype U] [Nonempty U] {p : ℝ}

def lift (x : I → ℝ) (i : I) := (x i : ℂ)

theorem lift_norm (x : I → ℝ) (p : ℝ) : countNorm p (lift x) = countNorm p x := by
  simp [countNorm,lift]

def plus (χ : U → ℝ) (x : Input J U → ℂ) (q : Data J) : ℂ :=
  alt χ x 0 q.2.1 + alt χ x 1 q.2.2 + alt χ x 2 q.2.1

omit [DecidableEq J] in
theorem plus_bound (hp : 1 ≤ p) {χ : U → ℝ} (hc : ∀ u, |χ u| = 1) (x : Input J U → ℂ) :
    countNorm p (scale p J U • plus χ x) ≤ 15 * countNorm p x := by
  let M := countNorm p x / weight p U
  have hM : 0 ≤ M := div_nonneg (countNorm_nonneg _ _) (weight_pos _ _).le
  have hd (r : Fin 3) : countNorm p (alt χ x r) ≤ M :=
    (le_div_iff₀ (weight_pos _ _)).mpr (by rw [mul_comm]; exact alt_bound hp x r hc)
  have h (r : Fin 5) : countNorm p (fun q => plus χ x (r,q)) ≤ 3 * weight p J * M := by
    simpa only [one_mul] using! triple_bound hp (hd 0) (hd 1) (hd 2)
      (fun _ => 1) (fun _ => 1) (fun _ => norm_one) (fun _ => norm_one)
  have hJ := weight_pos p J
  have hU := weight_pos p U
  have hs := scale_pos p J U
  rw [countNorm_smul (zero_lt_one.trans_le hp), Real.norm_of_nonneg hs.le]
  refine (mul_le_mul_of_nonneg_left (norm_rows_le hp _ (by positivity) h) hs.le).trans_eq ?_
  rw [Fintype.card_fin, Nat.cast_ofNat, scale]
  unfold M
  field_simp
  ring

namespace Chart
variable (H : Chart I J U)

omit [Fintype I] [Fintype J] [DecidableEq J] [Nonempty U] in
theorem mask_at (m : Fin 5) (i j : J) (r : Fin 3) (u : U) :
    H.tone m (j-i) (r,loc i j r,u) = mask (H.β i) (H.chi u) m r := by
  rw [tone, (address_eq i j r _ u).mpr rfl]

omit [Fintype I] [Fintype J] [DecidableEq J] [Nonempty U] in
theorem model (x : Input J U → ℂ) (m : Fin 5) (i j : J) :
    ∑ r : Fin 3, av (fun u => H.tone m (j-i) (r,loc i j r,u) * x (r,loc i j r,u)) =
      mix H.β H.chi x (m,i,j) := by
  simp_rw [H.mask_at]
  rw [Fin.sum_univ_three]
  fin_cases m <;> simp [loc, mix, mix0, mask, mean, alt, av, neg_mul,
    Finset.sum_neg_distrib, ← mul_sum] <;> ring

theorem read_eq (x : I → ℂ) (p : ℝ) :
    (fun q => H.bank.read p x (H.idx q)) =
      scale p J U • mix H.β H.chi (x ∘ H.e.symm) := by
  funext ⟨m,i,j⟩
  change (∑ l, x l * H.bank.coeff p l (H.idx (m,i,j))) = _
  simp_rw [H.coeff]
  rw [collect H.e x i j (H.tone m (j-i))]
  rw [Pi.smul_apply, Complex.real_smul, ← H.model]
  rfl

theorem env_eq (x : I → ℝ) (p : ℝ) :
    (fun q => lift (H.bank.env H.sign p x) (H.idx q)) =
      scale p J U • plus H.chi (lift x ∘ H.e.symm) := by
  funext ⟨m,i,j⟩
  change ((∑ l, x l * H.bank.envelope H.sign p l (H.idx (m,i,j)) : ℝ) : ℂ) = _
  simp only [H.envelope, Complex.ofReal_sum, Complex.ofReal_mul, apply_ite Complex.ofReal,
    Complex.ofReal_zero]
  have h := collect H.e (lift x) i j (fun q => (H.chi q.2.2 : ℂ)) (scale p J U)
  simp only [lift, Complex.ofReal_mul] at h
  rw [h, Pi.smul_apply,Complex.real_smul, Fin.sum_univ_three]
  simp [plus,alt,loc,lift,add_assoc]

theorem upper (hp : 1 ≤ p) (x : I → ℂ) :
    countNorm p (H.bank.read p x) ≤ 15 * countNorm p x := by
  rw [← countNorm_reindex p H.idx, H.read_eq, ← countNorm_reindex p H.e.symm x]
  exact mix_bound hp H.hb H.hc _

theorem upperEnv (hp : 1 ≤ p) (x : I → ℝ) :
    countNorm p (H.bank.env H.sign p x) ≤ 15 * countNorm p x := by
  rw [← lift_norm, ← countNorm_reindex p H.idx, H.env_eq, ← lift_norm x,
    ← countNorm_reindex p H.e.symm (lift x)]
  exact plus_bound hp H.hc _

def vector (q : I) : ℝ := beta H.β (H.e q)

theorem kill (p : ℝ) : H.bank.read p (lift H.vector) = 0 := by
  apply funext
  intro u
  obtain ⟨q, rfl⟩ := H.idx.surjective u
  have he : lift H.vector ∘ H.e.symm = fun z => (beta H.β z : ℂ) := by
    funext z; simp [lift,vector]
  have h := congrFun (H.read_eq (lift H.vector) p) q
  rw [he, mixed_zero H.hsum, smul_zero] at h
  exact h

theorem killEnv (p : ℝ) : H.bank.env H.sign p H.vector = 0 := by
  have he : lift H.vector ∘ H.e.symm = fun z => (beta H.β z : ℂ) := by
    funext z; simp [lift,vector]
  have ha (r i) : alt H.chi (fun z => (beta H.β z : ℂ)) r i = 0 := by
    simp only [alt, beta, av_mul']
    have h : av (fun u => (H.chi u : ℂ)) = 0 := by simp [av, ← Complex.ofReal_sum,H.hsum]
    rw [h, zero_mul]
  funext u
  obtain ⟨q, rfl⟩ := H.idx.surjective u
  apply Complex.ofReal_injective
  have h := congrFun (H.env_eq H.vector p) q
  rw [he] at h
  simpa only [Pi.smul_apply, plus, ha, add_zero, smul_zero, lift, Pi.zero_apply, Complex.ofReal_zero]
    using h

end Chart
end MeasureSite
end SCSUpdate.Lattice
