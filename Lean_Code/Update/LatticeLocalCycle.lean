module

public import Lean_Code.Update.LatticeLocalBasic

@[expose] public section

/-! The two cyclic coefficient kernels. A difference has bounded ℓ¹ norm.
The transposed inverse is positive, and its sum can be calculated exactly. -/

noncomputable section
namespace SCSUpdate.Lattice
open Finset Sites ShowcaseProofs.D
namespace Local
variable {N : ℕ} [NeZero N] {θ : ℝ}

def diffK (N : ℕ) [NeZero N] (θ : ℝ) : ZMod N → ℝ := diff N θ (Pi.single 0 1)
def labelK (N : ℕ) [NeZero N] (θ : ℝ) (i : ZMod N) : ℝ :=
  anti N θ (Pi.single 0 1) (-i)

theorem anti_shift (ha : 0 < θ) (hb : θ < 1) (x : ZMod N → ℝ) (t : ZMod N) :
    anti N θ (fun i => x (i-t)) = fun i => anti N θ x (i-t) := by
  funext i
  simp only [anti_apply ha hb]
  exact sum_congr rfl fun k _ => by rw [sub_right_comm]

theorem diff_shift (ha : 0 < θ) (hb : θ < 1) (x : ZMod N → ℝ) (t : ZMod N) :
    diff N θ (fun i => x (i-t)) = fun i => diff N θ x (i-t) := by
  have h := anti_shift ha hb (diff N θ x) t
  rw [anti_diff ha hb] at h
  exact (congrArg (diff N θ) h.symm).trans (diff_anti ha hb _)

omit [NeZero N] in
theorem single_shift (t : ZMod N) :
    (Pi.single t 1 : ZMod N → ℝ) = fun i => (Pi.single 0 1 : ZMod N → ℝ) (i-t) := by
  funext i
  simp [Pi.single_apply,sub_eq_zero]

theorem diff_single (ha : 0 < θ) (hb : θ < 1) (t z : ZMod N) :
    diff N θ (Pi.single t 1) z = diffK N θ (z-t) := by
  rw [single_shift, diff_shift ha hb]
  rfl

theorem label_roll (ha : 0 < θ) (hb : θ < 1) (x : ZMod N → ℝ) :
    roll (labelK N θ) x = label N θ x := by
  funext z
  change _ = ∑ t, x t * anti N θ (Pi.single z 1) t
  rw [single_shift, anti_shift ha hb]
  simp [roll,labelK,neg_sub]

theorem labelK_nonneg (ha : 0 < θ) (hb : θ < 1) (t : ZMod N) : 0 ≤ labelK N θ t := by
  rw [labelK, anti_apply ha hb]
  refine sum_nonneg fun k _ => mul_nonneg (periodizedInverseCoeff_bounds N ha hb k).1 ?_
  simp only [Pi.single_apply]
  split <;> norm_num

theorem sum_labelK (ha : 0 < θ) (hb : θ < 1) :
    ∑ t, labelK N θ t = (1 - cycleDamping N) ^ (-θ) := by
  have h := congrFun (label_roll (N := N) ha hb (fun _ => 1)) 0
  rw [label_one ha hb] at h
  simpa only [roll_shift, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_one] using h

theorem sum_diffK (ha : 0 < θ) (hb : θ < 1) :
    ∑ t, |diffK N θ t| ≤ 2 := by
  have h := diff_bound (N := N) le_rfl ha hb (Pi.single 0 1)
  rw [countNorm_unit zero_lt_one, mul_one] at h
  simpa [countNorm,diffK,Real.norm_eq_abs] using h

theorem nu_lt (F : Scale) : F.ν < 1 := F.hv'.trans
  (sub_lt_self _ (inv_pos.mpr (zero_lt_one.trans F.W.lower)))

theorem alpha_lt (F : Scale) : F.α < 1 :=
  F.ha'.trans (inv_lt_one_of_one_lt₀ (F.W.lower.trans F.W.order))

end Local
end SCSUpdate.Lattice
