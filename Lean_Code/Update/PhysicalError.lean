module

public import Lean_Code.Update.PhysicalEngine

@[expose] public section

/-! Error of the translated generator, with uniform tolerances paid in model norm. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology Function
namespace SCSUpdate.Lattice.Physical
open Density
variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {r m R : ℕ} {P : Packet r m}
  {A : Fin m → SignedList r} {T L δ ε τ M C B q α ξ H : ℝ} {j : Fin m}
  {x y f z g : X p}

namespace Placement
variable (S : Placement P A R T L δ)
  (E : P.Model (A j).sign j p.toReal C ε B)

def ideal (y : X p) (j : Fin m) (b : Vec P.n) := mix P (fun k => S.reference k.1 k.2) j y b

theorem ideal_main (hf : p ≠ ∞)
    (hy : ∀ᵐ t : ℝ, T < |t| → y t = 0) (hm : ‖y‖ ≤ M)
    (G : Main p P R S.H M) (hG : G.put = synth (S.mainTiles j y))
    (hcenter : ‖((r:ℝ)^(-(1/p.toReal))) • listed (A j) y - α • f‖ ≤ q/4)
    (he : M * ε ≤ q/4) (hq : 0 < q) (b : Vec P.n) :
    ‖S.ideal (S.engine y) j b - (G.put (E.Y b) + (α*E.u b) • f)‖ ≤ q/2 * E.W b := by
  obtain ⟨e,he',hh⟩ := E.expansion b
  let err := ∑ l, ∑ k, e l k • S.tile j y (P.place k) l
  have herr : ‖err‖ ≤ q/4 * E.W b := by
    refine (S.error_array j y hf hy e).trans ?_
    have hl := mul_le_mul hm he' (Finset.sum_nonneg fun _ _ => countNorm_nonneg _ _)
      ((norm_nonneg _).trans hm)
    rw [← mul_assoc] at hl
    exact hl.trans (mul_le_mul_of_nonneg_right he (E.nonneg _))
  have hmid : ∑ l, (A j).sign l • S.tile j y 0 l = listed (A j) y := by
    simp only [tile,mul_zero,zero_add,listed]
  have houter : ∑ k, E.Y b k • S.tile j y (P.site k) (P.tag j k) = G.put (E.Y b) := by
    rw [hG]; rfl
  let d := ((r:ℝ)^(-(1/p.toReal))) • listed (A j) y - α • f
  have hex : S.ideal (S.engine y) j b - (G.put (E.Y b) + (α*E.u b) • f) =
      E.u b • d + err := by
    have hh' := hh (X p) (S.tile j y)
    rw [hmid,houter] at hh'
    unfold ideal mix
    simp only [S.transmit]
    rw [hh']
    unfold d err
    rw [smul_sub,← mul_smul,← mul_smul,mul_comm (E.u b) α]
    abel
  rw [hex]
  apply (norm_add_le _ _).trans
  have hmain : ‖E.u b • d‖ ≤ q/4 * E.W b := by
    rw [norm_smul,Real.norm_eq_abs,mul_comm]
    exact mul_le_mul hcenter (E.functional _) (abs_nonneg _) (by positivity)
  linarith

theorem raw_error (hf : p ≠ ∞)
    (hy : ∀ᵐ t : ℝ, T < |t| → y t = 0) (hm : ‖y‖ ≤ M)
    (G : Main p P R S.H M) (hG : G.put = synth (S.mainTiles j y))
    (Z : Aux p P ξ H) (hξ : S.H < ξ)
    (haux : ∀ b : Vec P.n, ‖mix P S.lam j z b - Z.put (P.extras p.toReal j b)‖ ≤
      τ * ∑ i, |b i|)
    (hcenter : ‖((r:ℝ)^(-(1/p.toReal))) • listed (A j) y - α • f‖ ≤ q/4)
    (he : M * ε ≤ q/4) (hq : 0 < q)
    (hg : ‖g - (x + z)‖ ≤ τ)
    (hx : ∀ i, ‖tr (S.lam (j,i)) x - tr (S.reference j i) (S.engine y)‖ ≤ τ)
    (ht : 0 < τ) (hB : 3 * τ * B ≤ q/2) :
    (combine G Z hξ E S.lam).Error g f α q := by
  intro b
  have ha := S.ideal_main E hf hy hm G hG hcenter he hq b
  have hb : ‖mix P S.lam j x b - S.ideal (S.engine y) j b‖ ≤ τ * ∑ i, |b i| := mix_bound b hx
  have hc := mix_change P S.lam j b hg
  rw [mix_add] at hc
  change ‖mix P S.lam j g b -
     (G.put (E.Y b) + Z.put (P.extras p.toReal j b) + (α*E.u b) • f)‖ ≤ q * E.W b
  have hh := (norm_add_le _ _).trans (add_le_add hb ha)
  have hh' := (norm_add_le _ _).trans (add_le_add hh (haux b))
  have htotal := (norm_add_le _ _).trans (add_le_add hc hh')
  have heq : mix P S.lam j g b - (G.put (E.Y b) + Z.put (P.extras p.toReal j b) + (α * E.u b) • f) =
      (mix P S.lam j g b - (mix P S.lam j x b + mix P S.lam j z b)) +
        ((mix P S.lam j x b - S.ideal (S.engine y) j b +
          (S.ideal (S.engine y) j b - (G.put (E.Y b) + (α*E.u b) • f))) +
          (mix P S.lam j z b - Z.put (P.extras p.toReal j b))) := by abel
  rw [heq]
  apply htotal.trans
  have hcc := mul_le_mul_of_nonneg_left (E.coords b) (by positivity : 0 ≤ 3*τ)
  have hl := mul_le_mul_of_nonneg_right hB (E.nonneg b)
  linarith

end Placement
end SCSUpdate.Lattice.Physical
