module

public import Lean_Code.Update.PhysicalPlace
public import Lean_Code.Update.PhysicalApprox

@[expose] public section

/-! The origin term of the packet and the errors incurred by truncation. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology Function
namespace SCSUpdate.Lattice.Physical
open Density
variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {r m R : ℕ} {P : Packet r m}
  {A : Fin m → SignedList r} {T L δ ε τ M : ℝ} {v h : Raw} {x y u : X p}

def mass (P : Packet r m) : ℝ := 1 + ∑ k, P.c k
theorem mass_pos (P : Packet r m) : 0 < mass P :=
  add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ => P.hc _)

omit [Fact (1 ≤ p)] in
private theorem sum_ae {ι : Type} [Fintype ι] (w : ι → X p) (z : ι → Raw)
    (hw : ∀ i, w i =ᵐ[volume] z i) (a : ι → ℝ) :
    (∑ i, a i • w i : X p) =ᵐ[volume] fun t => ∑ i, a i * z i t := by
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i => a i • w i),
    ae_all_iff.mpr (fun i => Lp.coeFn_smul (a i) (w i)),ae_all_iff.mpr hw]
      with t ht he hh
  rw [ht]
  exact Finset.sum_congr rfl fun i _ => by rw [he,Pi.smul_apply,hh,smul_eq_mul]

def listed (A : SignedList r) (x : X p) := ∑ i, A.sign i • tr (A.offset i) x
theorem listed_ae (A : SignedList r) (hx : x =ᵐ[volume] v) :
    listed A x =ᵐ[volume] fun t => ∑ i, A.sign i * v (t-A.offset i) :=
  sum_ae (fun i => tr (A.offset i) x) (fun i t => v (t-A.offset i))
    (fun _ => ShowcaseProofs.translate_ae_congr _ _ hx) _

theorem listed_lip (A : SignedList r) (hxy : ‖x-y‖ ≤ ε) :
    ‖listed A x - listed A y‖ ≤ (r:ℝ)*ε := by
  rw [listed,listed,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hi (i : Fin r) : ‖A.sign i • tr (A.offset i) x - A.sign i • tr (A.offset i) y‖ ≤ ε := by
    rw [← smul_sub, ← map_sub, norm_smul,tr_norm]
    rcases A.signs i with h | h <;> simpa [h] using hxy
  simpa only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)

def gain (A : SignedList r) (q : ℝ) := A.wd * (r:ℝ)^(-(1/q))

theorem listed_close (hf : p ≠ ∞) {A : SignedList r}
    (hx : x =ᵐ[volume] v) (hu : u =ᵐ[volume] h)
    {B : ℝ} (ha : GoodList A v h B ε p.toReal) :
    ‖A.wd⁻¹ • listed A x - ‖u‖⁻¹ • u‖ ≤ ε := by
  have he : (A.wd⁻¹ • listed A x - ‖u‖⁻¹ • u : X p) =ᵐ[volume]
      (fun t => A.wd⁻¹ * (∑ i, A.sign i * v (t-A.offset i)) - (power p.toReal h)⁻¹ * h t) := by
    rw [power_norm hf hu]
    exact (Lp.coeFn_sub _ _).trans
      (((Lp.coeFn_smul _ _).trans ((listed_ae A hx).const_smul _)).sub
        ((Lp.coeFn_smul _ _).trans (hu.const_smul _)))
  exact (power_norm hf he).symm.trans_le ha.2.2.le

theorem center_error {A : SignedList r} {f : X p} {q : ℝ} (hr : 0 < r)
    (hp : 0 < p.toReal) (hxy : ‖x-y‖ ≤ τ)
    (he : ‖A.wd⁻¹ • listed A x - f‖ ≤ ε)
    (hsmall : (r:ℝ)*τ + gain A p.toReal * ε ≤ q) :
    ‖((r:ℝ)^(-(1/p.toReal))) • listed A y - gain A p.toReal • f‖ ≤ q := by
  let γ := (r:ℝ)^(-(1/p.toReal))
  have hg : 0 < γ := by unfold γ; positivity
  have hg' : γ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hr) (by
    exact neg_nonpos.mpr (by positivity))
  have hga : 0 < gain A p.toReal := mul_pos A.pos hg
  have heq : γ • listed A x = gain A p.toReal • (A.wd⁻¹ • listed A x) := by
    rw [gain,← mul_smul,mul_comm A.wd,mul_inv_cancel_right₀ A.pos.ne']
  apply (norm_sub_le_norm_sub_add_norm_sub _ (γ • listed A x) _).trans
  apply le_trans _ hsmall
  apply add_le_add
  · rw [← smul_sub,norm_smul_of_nonneg hg.le,norm_sub_rev]
    exact (mul_le_of_le_one_left (norm_nonneg _) hg').trans (listed_lip A hxy)
  · rw [heq,← smul_sub,norm_smul_of_nonneg hga.le]
    exact mul_le_mul_of_nonneg_left he hga.le

namespace Placement
variable (S : Placement P A R T L δ)

theorem engine_ae (hx : x =ᵐ[volume] v) :
    S.engine x =ᵐ[volume] Density.principal v 1 P.c S.shiftOf := by
  have hh := sum_ae (fun i => tr (S.shiftOf i) x) (fun i t => v (t-S.shiftOf i))
    (fun i => ShowcaseProofs.translate_ae_congr _ _ hx) P.c
  filter_upwards [Lp.coeFn_add x (∑ i, P.c i • tr (S.shiftOf i) x), hx, hh] with t ht he hs
  rw [engine, ht,Pi.add_apply,he,hs,Density.principal,one_mul]

theorem engine_linear (x y : X p) :
    S.engine (x-y) = S.engine x - S.engine y := by
  simp only [engine,map_sub,smul_sub,Finset.sum_sub_distrib]
  abel

theorem engine_shift (a : ℝ) (x : X p) : S.engine (tr a x) = tr a (S.engine x) := by
  simp only [engine,map_add,map_sum,map_smul,tr_trans,add_comm a]

theorem engine_norm (x : X p) : ‖S.engine x‖ ≤ mass P * ‖x‖ := by
  rw [mass,add_mul,one_mul]
  apply (norm_add_le _ _).trans
  apply add_le_add le_rfl
  rw [Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
    rw [norm_smul_of_nonneg (P.hc _),tr_norm])

theorem approximation (j : Fin m) (hxy : ‖x-y‖ ≤ τ)
    (hclose : ∀ a b, |a-b| < δ → ‖tr a x-tr b x‖ ≤ τ) (i : Fin P.n) :
    ‖tr (S.lam (j,i)) (S.engine x) - tr (S.reference j i) (S.engine y)‖ ≤
      mass P * (τ+τ) := by
  rw [← engine_shift,← engine_shift,← engine_linear]
  apply (S.engine_norm _).trans
  apply mul_le_mul_of_nonneg_left _ (mass_pos _).le
  apply (norm_sub_le_norm_sub_add_norm_sub _ (tr (S.reference j i) x) _).trans
  exact add_le_add (hclose _ _ (S.close j i)) (by rw [← map_sub,tr_norm]; exact hxy)

end Placement
end SCSUpdate.Lattice.Physical
