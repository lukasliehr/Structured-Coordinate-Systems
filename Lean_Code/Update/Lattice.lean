module

public import Lean_Code.Update.LatticePackage
public import Lean_Code.Update.LatticeBank
public import Lean_Code.Update.LatticeAux
public import Lean_Code.Update.LatticeDecoder
public import Lean_Code.Update.LatticeOrder
public import Lean_Code.Update.LatticeScale

@[expose] public section

/-!
# Uniform lattice packets on a compact exponent interval

Choose the window and dimension first. All comparison constants precede
the signed lists. After the lists, choose the penalty and the small parameter,
then the sizes shared by all exponents in the window.
-/

noncomputable section
namespace SCSUpdate.Lattice
open Finset Filter Density
open scoped Topology

private lemma choose_budget (F : Scale) (r : ℕ) {s δ : ℝ} (A B : ℝ)
    (hs : 0 < s) (hδ : 0 < δ) :
    ∃ H ε : ℝ, 1 ≤ H ∧ 0 < ε ∧ ε ≤ 1/100 ∧ H*ε ≤ 1 ∧
      (B+2)^F.d * ε ≤ 1 ∧ A * H * ε < δ ∧
      (r:ℝ) * ((Setup.numFaces F)^2 * (7*ε) + H⁻¹) ≤ δ ∧
      (1+(2*ε)^s)^F.d-1 ≤ δ^s := by
  let H := 1 + (r:ℝ) / δ
  have hh : 1 ≤ H := le_add_of_nonneg_right (by positivity)
  have hh' := zero_lt_one.trans_le hh
  have hsmall : (r:ℝ) * H⁻¹ < δ := by
    rw [← div_eq_mul_inv, div_lt_iff₀ hh']
    unfold H
    rw [mul_add, mul_one, mul_div_cancel₀ _ hδ.ne']
    linarith
  let f (x : ℝ) := (1+(2*x)^s)^F.d-1
  have hf : Continuous f := by
    exact (continuous_const.add ((Real.continuous_rpow_const hs.le).comp
      (continuous_const.mul continuous_id'))).pow _ |>.sub continuous_const
  have hnear {g : ℝ → ℝ} {a : ℝ} (hg : Continuous g) (ha : g 0 < a) :
      ∀ᶠ x in 𝓝[>] (0:ℝ), g x < a :=
    hg.continuousWithinAt.eventually (gt_mem_nhds ha)
  have h₀ : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
  have h₁ := hnear (g := fun x => x) continuous_id' (by norm_num : (0:ℝ) < 1/100)
  have h₂ := hnear (g := fun x => H*x) (a:=1) (by fun_prop) (by simp)
  have h₃ := hnear (g := fun x => (B+2)^F.d*x) (a:=1) (by fun_prop) (by simp)
  have h₄ := hnear (g := fun x => A*H*x) (a:=δ) (by fun_prop) (by simpa)
  have h₅ := hnear (g := fun x => (r:ℝ) * ((Setup.numFaces F)^2 * (7*x) + H⁻¹))
    (a:=δ) (by fun_prop) (by simpa)
  have h₆ := hnear hf (a:=δ^s) (by simpa [f,Real.zero_rpow hs.ne'] using Real.rpow_pos_of_pos hδ s)
  obtain ⟨ε,hε,u,v,w,x,y,z⟩ :=
    (h₀.and (h₁.and (h₂.and (h₃.and (h₄.and (h₅.and h₆)))))).exists
  exact ⟨H, ε, hh, hε, u.le, v.le, w.le, x, y.le, z.le⟩

private lemma valid_of_window {F : Scale} {s p : ℝ} (hs : 1 < s)
    (h : p ∈ Set.Ioo s (s/(s-1))) (hp : F.W.covers p) : Setup.Valid F s p := by
  have hsp := (lt_div_iff₀ (sub_pos.mpr hs)).mp h.2
  refine ⟨hp, h.1.le, ?_⟩
  rw [Real.conjExponent, le_div_iff₀ (sub_pos.mpr (hs.trans h.1))]
  linarith

theorem singleDensity : SingleDensity := by
  intro s p₀ hs hsp hp₀
  obtain ⟨d,F,hd,hcover,hsize⟩ := scaleChoice s p₀ hs hsp hp₀
  obtain ⟨B,hB⟩ := F.exists_rules
  obtain ⟨A,hA,haux⟩ := auxiliary F s hs
  obtain ⟨D,hD,hdec⟩ := fullDecoder F s hs
  obtain ⟨K,hK,hord⟩ := orderBoxes F _ (Setup.boxLoss_large hB)
  let C := max K (max (Setup.numFaces F * 6^F.d + A) (D*A))
  have hk : K ≤ C := le_max_left _ _
  have hu : Setup.numFaces F * 6^F.d + A ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have hl : D*A ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨d,hd,?_⟩
  intro J _ _ _ hJ h₀
  refine ⟨C,hK.trans hk,?_⟩
  intro r m hr hm lists δ hδ
  let : NeZero r := ⟨hr.ne'⟩
  let : NeZero m := ⟨hm.ne'⟩
  obtain ⟨H,ε,hH,hε,hε',hsmall,htest,hcost,hcenter,htail⟩ :=
    choose_budget F r A B (zero_lt_one.trans hs) hδ
  obtain ⟨a,_,_,ha⟩ := hsize ε hε 1
  obtain ⟨k,n,L,_,_,_,hb⟩ := ha 1
  let P : Setup F s ε := ⟨k,n,a,L,hb,hs,hε'⟩
  obtain ⟨U,hU,hpeak,hread⟩ := haux P r m lists H hH hsmall
  obtain ⟨e,he⟩ := hord P r
  obtain ⟨g⟩ := P.placement
  refine ⟨P.pack e U g, P.coordCost r, P.coordCost_pos, P.pack_off e U g δ hδ.le htail,
    hU.trans_lt hcost, fun k u => (hpeak k u).trans hcost.le, ?_⟩
  intro p hp j
  have hp' : Setup.Valid F s p := valid_of_window hs (hJ hp) (hcover p (h₀ hp))
  have hσ (i : Fin r) : |(lists j).sign i| = 1 :=
    (abs_eq zero_le_one).mpr ((lists j).signs i)
  have hQ := hdec P hp' (P.physical_bound hp') r _ hσ H hH hsmall
  have hcut := he _ hp' (P.boxes hB hp' _ hσ hH hsmall)
  exact P.pack_model e U g hB hp' hσ (zero_lt_one.trans_le hH) hA
    (hread hp' j) hQ hcut hk hu hl htest hcenter

/-- Uniform discrete families for every requested list and exponent. -/
theorem discreteDensity : DiscreteDensity := discrete_of_banks singleDensity

end SCSUpdate.Lattice
