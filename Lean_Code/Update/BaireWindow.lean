module

public import Lean_Code.Update.OpenTests
public import Lean_Code.Update.CyclicLists

@[expose] public section

/-! Second countability is needed for the real exponent set, not for the
uncountable intersection of tests within a single window. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace SCSUpdate.Density

variable {X : Type} [TopologicalSpace X] {D J : Set ℝ} {ι : X → Raw} {s : ℝ}

def Ready (r : ℝ) (v : Raw) : Prop :=
  ∃ (_ : Fact (1 ≤ ENNReal.ofReal r)) (g : L ℝ (.ofReal r)),
    g =ᵐ[volume] v ∧ g ≠ 0 ∧ ∃ C : ℝ, 2 ≤ C ∧ Supply g univ C false

def Editable (s : ℝ) (D : Set ℝ) (ι : X → Raw) : Prop :=
  ∀ (U : Set X), IsOpen U → U.Nonempty → ∃ x ∈ U, Center (ι x) ∧ Cyclic (ι x) ∧
    ∀ t : ℝ, 1 < t → t < s → ∀ J : Set ℝ, IsCompact J → J ⊆ D →
      Accepts t J false (ι x) (ι '' U)

def GoodWindow (s : ℝ) (D J : Set ℝ) : Prop :=
  J.Nonempty ∧ IsCompact J ∧ OrdConnected J ∧ J ⊆ D ∧
  ∃ t : ℝ, 1 < t ∧ t < s ∧ ∀ M : ℝ, 2 ≤ M → ∃ C : ℝ, 2 ≤ C ∧
    ∀ R m : ℕ, 0 < R → 0 < m → ∀ v h : Raw, Center v → TestTarget R h →
      HasLists v h J → inside M J v → ∀ U : Set Raw, Accepts t J false v U →
        ∃ V ∈ U, UniformTest (ENNReal.ofReal '' J) V h R m Set.univ C false

lemma ready_of_tests {r C : ℝ} (hr : 1 < r) (v : Raw) (hv : MemLp v (.ofReal r))
    (h0 : ¬ v =ᵐ[volume] 0) (hC : 2 ≤ C) (hrJ : r ∈ J)
    (pass : ∀ R : ℕ, 0 < R → ∀ i : Request R, ∀ m : ℕ, 0 < m →
      UniformTest (ENNReal.ofReal '' J) v (bank R i.val) R m univ C false) :
    Ready r v := by
  let inst : Fact (1 ≤ ENNReal.ofReal r) := ⟨(ENNReal.one_lt_ofReal.mpr hr).le⟩
  let g := hv.toLp v
  have hg : (g : Raw) =ᵐ[volume] v := hv.coeFn_toLp
  have hg0 : g ≠ 0 := by
    intro he
    rw [he] at hg
    exact h0 (hg.symm.trans (Lp.coeFn_zero _ _ _))
  refine ⟨inst, g, hg, hg0, C, hC, supply_of_approx ?_⟩
  intro R hR x hx _ η hη
  have hC0 : 0 < C := by linarith
  obtain ⟨i,y,hy,hd⟩ := dense_targets ENNReal.ofReal_lt_top hx (div_pos (half_pos hη) hC0)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hη)
  obtain ⟨-, -, -, -, -, e, B, -, he, -, test⟩ := pass R hR i (m+1) (Nat.succ_pos m)
  obtain ⟨g',y',hg',-,hy',-, -, F,hF,-,hpos⟩ :=
    test (.ofReal r) (mem_image_of_mem _ hrJ)
  have eg : g' = g := Lp.ext (hg'.trans hg.symm)
  have ey : y' = y := Lp.ext (hy'.trans hy.symm)
  subst g' y'
  refine ⟨_, F, e, hF, hpos, ?_⟩
  rw [Nat.cast_add, Nat.cast_one] at he
  rw [lt_div_iff₀ hC0] at hd
  linarith

lemma residual_ready_on (H : Realizes D ι) (G : Editable s D ι)
    (hD : D ⊆ Ioi 1) (hj : GoodWindow s D J) :
    ∀ᶠ x in residual X, ¬ ι x =ᵐ[volume] 0 → ∀ r ∈ J, Ready r (ι x) := by
  obtain ⟨hne,hc,hord,hJ,t,ht,hts,dens⟩ := hj
  have hm (M : ℕ) (hM : 2 ≤ M) :
      ∀ᶠ x in residual X, x ∈ band M J ι → ¬ ι x =ᵐ[volume] 0 → ∀ r ∈ J, Ready r (ι x) := by
    have hm : (2 : ℝ) ≤ M := by exact_mod_cast hM
    obtain ⟨C,hC,hd⟩ := dens M hm
    have test : ∀ᶠ x in residual X, ∀ R : ℕ, 0 < R → ∀ i : Request R, ∀ m : ℕ, 0 < m →
        x ∈ band M J ι → UniformTest (ENNReal.ofReal '' J) (ι x) (bank R i.val) R m univ C false := by
      refine eventually_countable_forall.mpr fun R => eventually_countable_forall.mpr fun hR =>
        eventually_countable_forall.mpr fun i => eventually_countable_forall.mpr fun m =>
        eventually_countable_forall.mpr fun hmk => ?_
      let O := band M J ι
      let F := {x | UniformTest (ENNReal.ofReal '' J) (ι x) (bank R i.val) R m univ C false}
      have op : IsOpen (O ∩ F) := passed_open H hJ hc (by linarith)
      have hdens : O ⊆ closure (O ∩ F) := by
        intro x hx
        rw [mem_closure_iff]
        intro U hU hxu
        obtain ⟨y, ⟨hy, hyo⟩, hcy, hty, hyacc⟩ :=
          G (U ∩ O) (hU.inter isOpen_interior) ⟨x,hxu,hx⟩
        obtain ⟨w, ⟨z, ⟨hz, hzo⟩, rfl⟩, hw⟩ := hd R m hR hmk _ _ hcy (valid R i)
          (lists_of_cyclic (valid R i) hcy hty hc hne (hJ.trans hD))
          (band_in hyo) _ (hyacc t ht hts J hc hJ)
        exact ⟨z,hz,hzo,hw⟩
      have hh := residual_windows (fun _ : Unit => O) (fun _ => O ∩ F)
        (fun _ => op) (fun _ => hdens)
      exact Filter.mem_of_superset hh fun x hx h => (hx () h).2
    filter_upwards [test] with x hx ho h0 r hr
    exact ready_of_tests (hD (hJ hr)) _ (H.mem x r (hJ hr)) h0 hC hr
      (fun R hR i m hm => hx R hR i m hm ho)
  have all := eventually_countable_forall.mpr fun M => eventually_countable_forall.mpr (hm M)
  filter_upwards [all] with x hx h0
  obtain ⟨M,hM,hxM⟩ := exists_band H hD hJ hc hne hord h0
  exact hx M hM hxM h0

end SCSUpdate.Density
