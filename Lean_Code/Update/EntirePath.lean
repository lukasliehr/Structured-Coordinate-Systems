module

public import Lean_Code.Update.EntireSeed

@[expose] public section

/-! A complete parameter space of successive finite approximations. The
discrete topology on the seed alphabet makes the compatibility conditions
closed. Every neighborhood admits a stationary continuation and one more
sufficiently small edit. -/

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace SCSUpdate.Density.Entire
variable {s : ℝ} {D : Set ℝ} {even : Bool} {n m : ℕ}

/-- The exponents checked at each step, and a countable cofinal sequence
of exponents to exclude. -/
structure Ray (s : ℝ) (D : Set ℝ) (even : Bool) where
  lower : 1 < s
  exp : ℕ → ℝ
  exp_ge : ∀ n, s ≤ exp n
  anti : Antitone exp
  cofinal : ∀ a ∈ D, ∃ n, exp n ≤ a
  excl : ℕ → ℝ
  excl_gt : ∀ k, 1 < excl k
  excl_lt : ∀ k n, excl k < exp n
  outside : ∀ r : ℝ, 1 < r → r ∉ D → ∃ k, r ≤ excl k
  hilbert : even = true → s = 2

def closedRay (hs : 1 < s) (h : even = true → s = 2) : Ray s (Ici s) even where
  lower := hs
  exp _ := s
  exp_ge _ := le_rfl
  anti _ _ _ := le_rfl
  cofinal _ h := ⟨0,h⟩
  excl k := s - (s-1)/((k:ℝ)+2)
  excl_gt k := by
    have := div_lt_self (by linarith : 0 < s-1) (by linarith [Nat.cast_nonneg (α := ℝ) k] :
      1 < (k:ℝ)+2)
    linarith
  excl_lt k _ := sub_lt_self _ (div_pos (by linarith) (by positivity))
  outside r _ hr := by
    have hlim : Tendsto (fun k : ℕ => s - (s-1)/((k:ℝ)+2)) atTop (𝓝 s) := by
      have h := (tendsto_const_div_atTop_nhds_zero_nat (s-1)).comp (tendsto_add_atTop_nat 2)
      simpa [Function.comp_def] using h.const_sub s
    exact (hlim.eventually (le_mem_nhds (not_le.mp hr))).exists
  hilbert := h

def openRay (hs : 1 < s) : Ray s (Ioi s) false where
  lower := hs
  exp n := s + 1/((n:ℝ)+1)
  exp_ge _ := le_add_of_nonneg_right (by positivity)
  anti := by
    intro i j h
    exact add_le_add le_rfl (one_div_le_one_div_of_le (by positivity) (by gcongr))
  cofinal r hr := by
    have h : Tendsto (fun k : ℕ => s + 1/((k:ℝ)+1)) atTop (𝓝 s) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add s
    exact (h.eventually (ge_mem_nhds hr)).exists
  excl _ := s
  excl_gt _ := hs
  excl_lt _ _ := lt_add_of_pos_right _ (by positivity)
  outside _ _ h := ⟨0,not_lt.mp h⟩
  hilbert := by simp

def cap (n : ℕ) : ℝ := (1/2:ℝ)^n
theorem cap_pos (n : ℕ) : 0 < cap n := by unfold cap; positivity
theorem cap_succ (n : ℕ) : cap (n+1) = cap n / 2 := by rw [cap, pow_succ, cap]; ring
theorem cap_lim : Tendsto cap atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
theorem cap_le {n m : ℕ} (h : n ≤ m) : cap m ≤ cap n :=
  pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) h

/-- The factor 1+cap protects strict positivity at every real point in
the limit. The norm and disk bounds telescope. -/
structure Edit (p : ℝ) (n : ℕ) (u v : Seed even) : Prop where
  disk : ∀ z : ℂ, ‖z‖ ≤ n → ‖v.F z - u.F z‖ ≤ cap (n+1)
  uniform : ∀ x, ‖v.v x - u.v x‖ ≤ cap (n+1)
  lp : eLpNorm (v.v-u.v) (.ofReal p) volume ≤ .ofReal (cap (n+1))
  protect : ∀ x, (1 + cap (n+1)) * u.v x ≤ (1 + cap n) * v.v x

theorem edit_self (p : ℝ) (n : ℕ) (u : Seed even) : Edit p n u u := by
  refine ⟨by simp [(cap_pos _).le], by simp [(cap_pos _).le], by simp, fun x => ?_⟩
  exact mul_le_mul_of_nonneg_right (add_le_add le_rfl (cap_le (Nat.le_succ n))) (u.good.nonneg x)

namespace Ray
variable (A : Ray s D even)

theorem one_lt (n : ℕ) : 1 < A.exp n := A.lower.trans_le (A.exp_ge n)

def admissible : Set (ℕ → Seed even) :=
  {u | ∀ n, Edit (A.exp n) n (u n) (u (n+1))}

abbrev Path := ↥A.admissible

theorem closed : IsClosed A.admissible := by
  rw [admissible, ofPred_forall]
  refine isClosed_iInter fun n => ?_
  let f (u : ℕ → Seed even) := (u n, u (n+1))
  exact (isClosed_discrete {q : Seed even × Seed even | Edit (A.exp n) n q.1 q.2}).preimage
    (show Continuous f from (continuous_apply _).prodMk (continuous_apply _))

instance : TopologicalSpace.IsCompletelyMetrizableSpace A.Path :=
  A.closed.isCompletelyMetrizableSpace

def flat (u : Seed even) : A.Path := ⟨fun _ => u, fun _ => edit_self _ _ _⟩

end Ray

namespace Ray.Path
variable {A : Ray s D even} (x : A.Path)

/-- Replace all terms strictly after n by the same seed. -/
def extend (n : ℕ) (u : Seed even) (h : Edit (A.exp n) n (x.val n) u) : A.Path := by
  refine ⟨fun k => if k ≤ n then x.val k else u, fun k => ?_⟩
  dsimp only
  rcases lt_trichotomy k n with hk | rfl | hk
  · rw [ite_eq_left hk.le, ite_eq_left (Nat.succ_le_of_lt hk)]
    exact x.property k
  · rw [ite_eq_left le_rfl, ite_eq_right (by omega)]
    exact h
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    exact edit_self _ _ _

theorem cylinder {U : Set A.Path} (h : U ∈ 𝓝 x) :
    ∃ n, ∀ y : A.Path, (∀ k ≤ n, y.val k = x.val k) → y ∈ U := by
  by_contra! hbad
  choose y hy hnot using hbad
  have ht : Tendsto y atTop (𝓝 x) := by
    apply tendsto_subtype_rng.mpr
    exact tendsto_pi_nhds.mpr fun k => tendsto_const_nhds.congr'
      ((eventually_ge_atTop k).mono fun n hn => (hy n k hn).symm)
  obtain ⟨n,hn⟩ := (ht.eventually h).exists
  exact hnot n hn

theorem agree (n : ℕ) : ∀ᶠ y in 𝓝 x, (y : A.Path).val n = x.val n := by
  have ht := ((continuous_apply n).comp continuous_subtype_val :
    Continuous (fun y : A.Path => y.val n)).tendsto x
  exact ht.eventually (isOpen_discrete {x.val n} |>.mem_nhds (mem_singleton _))

end Ray.Path
end SCSUpdate.Density.Entire
