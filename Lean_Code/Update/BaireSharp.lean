module

public import Lean_Code.Update.BaireRay
public import Lean_Code.Update.HilbertAssembly
public import Lean_Code.Update.Rank

@[expose] public section

/-! The auxiliary family test is open even when the witness generator is
chosen before every tolerance. -/
noncomputable section
open MeasureTheory Filter Set SCSUpdate.Hilbert
open scoped ENNReal Topology
namespace SCSUpdate.Density
variable {X : Type} [TopologicalSpace X] {D J : Set ℝ} {ι : X → Raw}

def SharpEditable (E : Bool) (ι : X → Raw) : Prop :=
  ∀ (U : Set X), IsOpen U → U.Nonempty → ∃ x ∈ U, Center (ι x) ∧ Cyclic (ι x) ∧
    (E = true → Function.Even (ι x)) ∧ Accepts 2 {2} E (ι x) (ι '' U)

def SharpReady (v : Raw) : Prop :=
  ∃ g : L ℝ 2, g =ᵐ[volume] v ∧ g ≠ 0 ∧ HilbertSupply g

lemma scale_ok {j m : ℕ} (hj : 11 ≤ j) (hm : 0 < m) :
    0 < scale j m ∧ scale j m < 1 / 10 ∧ 0 < slack j m ∧ slack j m < 1 / 10 := by
  have hj' : (11 : ℝ) ≤ j := by exact_mod_cast hj
  have hj0 : (0 : ℝ) < j := by linarith
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hq := Real.one_le_sqrt.mpr hm'
  unfold scale slack
  exact ⟨by positivity, one_div_lt_one_div_of_lt (by norm_num) (by nlinarith),
    by positivity, one_div_lt_one_div_of_lt (by norm_num) (by nlinarith)⟩

def AllSharp (v : Raw) : Prop :=
  ∀ j n R m : ℕ, 11 ≤ j → 0 < n → 0 < R → 0 < m →
  ∀ i : Request R, SharpTest v (bank R i.val) R m (scale j n) (slack j n)

lemma ready_of_allSharp {v : Raw} (a : AllSharp v) (hv : MemLp v 2)
    (h0 : ¬ v =ᵐ[volume] 0) : SharpReady v := by
  let g := hv.toLp v
  have hg : (g : Raw) =ᵐ[volume] v := hv.coeFn_toLp
  have hn : g ≠ 0 := by
    intro he
    rw [he] at hg
    exact h0 (hg.symm.trans (Lp.coeFn_zero _ _ _))
  refine ⟨g,hg,hn,?_⟩
  intro j n R hj hn hR x hx ε he
  have hpos := (scale_ok hj hn).1
  obtain ⟨i,y,hy,hd⟩ := dense_targets (by simp) hx
    (div_pos (half_pos he) (by positivity : 0 < 4 * scale j n))
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt (half_pos he)
  obtain ⟨u,w,F,e,-,hu,-,hw,-,he',-, -, hF⟩ := a j n R (k+1) hj hn hR (Nat.succ_pos k) i
  have eu : u = g := Lp.ext (hu.trans hg.symm)
  have ew : w = y := Lp.ext (hw.trans hy.symm)
  subst u w
  refine ⟨F, hilbert_retarget hF x ?_⟩
  rw [lt_div_iff₀ (by positivity)] at hd
  rw [Nat.cast_add, Nat.cast_one] at he'
  linarith

theorem residual_allSharp (S : SharpDensity) (H : Realizes D ι) (hD : (2:ℝ) ∈ D)
    {E : Bool} (G : SharpEditable E ι) : ∀ᶠ x in residual X, AllSharp (ι x) := by
  unfold AllSharp
  refine eventually_countable_forall.mpr fun j => eventually_countable_forall.mpr fun n =>
    eventually_countable_forall.mpr fun R => eventually_countable_forall.mpr fun m =>
    eventually_countable_forall.mpr fun hj => eventually_countable_forall.mpr fun hn =>
    eventually_countable_forall.mpr fun hR => eventually_countable_forall.mpr fun hm =>
    eventually_countable_forall.mpr fun i => ?_
  obtain ⟨h₁,h₂,h₃,h₄⟩ := scale_ok hj hn
  apply residual_of_dense_open (sharp_open H hD)
  apply dense_iff_inter_open.mpr
  intro U ho hu
  obtain ⟨x,hx,hc,cy,ev,ed⟩ := G U ho hu
  have ht := valid R i
  have hl := lists_of_cyclic ht hc cy (isCompact_singleton (x := (2:ℝ)))
    (singleton_nonempty _) (singleton_subset_iff.mpr (by norm_num))
  obtain ⟨V,⟨y,hy,rfl⟩,hV⟩ := S _ _ h₁ h₂ h₃ h₄ _ _ hR hm _ _ hc ht hl E ev _ ed
  exact ⟨y,hy,hV⟩

theorem even_selection (S : SharpDensity) (T : EntireSpaces) : EvenSelection := by
  obtain ⟨X,top,baire,ne,ι,A⟩ := T.2
  have G : SharpEditable true ι := by
    intro U ho hn
    obtain ⟨x,hx,hc,hy,hev,-,ha⟩ := A.dense U ho hn
    exact ⟨x,hx,hc,hy,hev,ha rfl⟩
  have H := residual_allSharp S ⟨A.mem,A.uniform⟩ (Set.mem_Ici.mpr le_rfl) G
  obtain ⟨x,hx,h⟩ := (dense_of_mem_residual
    (inter_mem A.residual_good (show {x | AllSharp (ι x)} ∈ residual X from H))).nonempty
  have hm : MemLp (ι x) 2 := by simpa using A.mem x 2 (mem_Ici.mpr le_rfl)
  obtain ⟨v,hv,hn,hs⟩ := ready_of_allSharp h hm (eligible_nonzero hx)
  obtain ⟨⟨F,hF,he⟩,-⟩ := hx
  exact ⟨F,ι x,v,he rfl,hF,hv,hn,hs⟩

theorem sharp_witness (S : SharpDensity) (T : EntireSpaces) :
    ∃ (F : ℂ → ℂ) (g : Raw), Function.Even F ∧ EntireOnReal F g ∧ Sharp g := by
  obtain ⟨F,g,v,hF,hg,hv,hn,hs⟩ := even_selection S T
  exact ⟨F,g,hF,hg,(hilbertAssembly v hn hs).congr hv⟩

end SCSUpdate.Density
