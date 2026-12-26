module

public import Lean_Code.Update.PhysicalCells

@[expose] public section

/-! Move the channel data into a disjoint interval after the locations are fixed. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology Function
namespace SCSUpdate.Lattice.Physical
open Channels Density
variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {r m : ℕ}
variable {P : Packet r m} {lam : Fin m × Fin P.n → ℝ} {w : Raw}
  {τ T : ℝ} {J : Set ℝ}

def mix (P : Packet r m) (lam : Fin m × Fin P.n → ℝ) (j : Fin m) (f : X p) (x : Vec P.n) :=
  ∑ i, (P.sign (j,i) * x i) • tr (lam (j,i)) f

theorem mix_add (P : Packet r m) (lam : Fin m × Fin P.n → ℝ) (j : Fin m)
    (f g : X p) (x : Vec P.n) :
    mix P lam j (f+g) x = mix P lam j f x + mix P lam j g x := by
  simp only [mix,map_add,smul_add,Finset.sum_add_distrib]

theorem mix_bound {v : Fin P.n → X p} {j : Fin m} {f : X p} (x : Vec P.n)
    (h : ∀ i, ‖tr (lam (j,i)) f - v i‖ ≤ τ) :
    ‖mix P lam j f x - (∑ i, (P.sign (j,i)*x i) • v i)‖ ≤ τ * ∑ i, |x i| := by
  rw [mix,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have hs : |P.sign (j,i)| = 1 := by rcases P.hs (j,i) with h | h <;> simp [h]
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_mul,hs,one_mul,mul_comm τ]
  exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)

theorem mix_change (P : Packet r m) (lam : Fin m × Fin P.n → ℝ) (j : Fin m)
    {f g : X p} (x : Vec P.n) (h : ‖f-g‖ ≤ τ) :
    ‖mix P lam j f x - mix P lam j g x‖ ≤ τ * ∑ i, |x i| :=
  mix_bound x fun i => by rw [← map_sub,tr_norm]; exact h

private theorem selector {ι : Type} [AddCommGroup ι] [Module ℝ ι]
    (j : Fin m) {n : ℕ} (f : Fin m × Fin n → ι) (x : Vec n) :
    ∑ i : Fin m × Fin n, (if i.1 = j then x i.2 else 0) • f i =
      ∑ i, x i • f (j,i) := by
  rw [Fintype.sum_prod_type]
  simp [ite_smul, Finset.sum_ite_irrel]

theorem aux_frame (h : Realization P.ch P.sign lam J τ 0 w T)
    (hp : p.toReal ∈ J) {z : X p} (hz : z =ᵐ[volume] w)
    (ξ : ℝ) (j : Fin m) :
    ∃ Z : Aux p P ξ T, ∀ x : Vec P.n,
      ‖mix P lam j (tr ξ z) x - Z.put (P.extras p.toReal j x)‖ ≤ τ * ∑ i, |x i| := by
  obtain ⟨U,D,hinv,hu,hd,hs,hkill,hmix,-⟩ := h.maps p hp
  refine ⟨⟨(tr ξ).toLinearMap.comp U, D.comp (tr (-ξ)).toLinearMap, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro y
    change D (tr (-ξ) (tr ξ (U y))) = y
    rw [tr_trans, neg_add_cancel,tr_zero,hinv]
  · intro y
    change ‖tr ξ (U y)‖ ≤ _
    rw [tr_norm]
    exact hu _
  · intro y
    change dataNorm P.ch p.toReal (D (tr (-ξ) y)) ≤ _
    simpa only [tr_norm] using hd (tr (-ξ) y)
  · intro y
    filter_upwards [tr_ae ξ (U y),
      (measurePreserving_sub_right volume ξ).quasiMeasurePreserving.ae (hs y)] with t ht he ht'
    change tr ξ (U y) t = 0
    rw [ht]
    by_contra hn
    obtain ⟨h0,h1⟩ := he hn
    exact ht' ⟨by linarith,by linarith⟩
  · intro y hy
    change D (tr (-ξ) y) = 0
    rw [← map_zero D]
    apply hkill
    filter_upwards [tr_ae (-ξ) y, Lp.coeFn_zero ℝ p volume,
      (measurePreserving_sub_right volume (-ξ)).quasiMeasurePreserving.ae hy] with t ht h0 he hm
    rw [ht,h0, Pi.zero_apply]
    exact he ⟨by linarith [hm.1],by linarith [hm.2]⟩
  · intro x
    let x' (i : Fin m × Fin P.n) := if i.1 = j then x i.2 else 0
    have ha : (∑ i, |x' i|) = ∑ i, |x i| := by
      rw [Fintype.sum_prod_type]
      simp [x', apply_ite abs, Finset.sum_ite_irrel]
    have hb : output P.ch P.sign p.toReal x' = P.extras p.toReal j x := by
      change ∑ i, x' i • column P.ch P.sign p.toReal i = _
      exact selector j _ x
    have hc : (∑ i, (P.sign i*x' i) • translateClass (lam i) z) = mix P lam j z x := by
      rw [Fintype.sum_prod_type]
      simp [x', mul_ite, ite_smul, Finset.sum_ite_irrel, mix, tr_eq]
    have hh := hmix z hz x'
    rw [ha,hb,hc] at hh
    have htr (a) : tr a (tr ξ z) = tr ξ (tr a z) := by rw [tr_trans,tr_trans,add_comm]
    have heq : mix P lam j (tr ξ z) x = tr ξ (mix P lam j z x) := by
      simp only [mix,map_sum,map_smul,htr]
    change ‖mix P lam j (tr ξ z) x - tr ξ (U (P.extras p.toReal j x))‖ ≤ _
    rw [heq, ← map_sub,tr_norm]
    exact hh

end SCSUpdate.Lattice.Physical
