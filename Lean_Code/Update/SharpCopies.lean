module

public import Lean_Code.Update.SharpInactive
public import Lean_Code.Update.SharpLift

@[expose] public section

/-! The kernel is a product over slots. Only one slot is active in each
column. The other copies can be made arbitrarily cheap after fixing the list. -/
noncomputable section
open Finset Filter
open scoped Topology
namespace SCSUpdate.SharpModel
namespace Bank.Bounds
open Axis
variable {r m : ℕ} {σ : Fin r → ℝ} {S ω η ε : ℝ} {A : Bank r}
  (h : A.Bounds σ S ω η ε m)
include h

lemma norm_kernel : (∑ z ∈ A.kernel.support.erase 0, A.kernel z ^ 2) = energy A.F ^ r - 1 := by
  rw [pulled (A := A) (fun _ hz => A.kernel_range (Finsupp.mem_support_iff.mp hz))
    _ (fun z hz => by simp [not_ne_iff.mp (mt Finsupp.mem_support_iff.mpr hz)])]
  simp only [kernel_lift]
  exact tensor_tail h.zero

lemma norm_model (x : Coeff A.n) :
    A.model.mass x = A.mass x + (energy A.F ^ (r-1) - 1) * Axis.total (A.obs x) := by
  rw [Discrete.mass,pulled (A := A) (fun _ => h.cover) _
    (fun z hz => by simp [A.outside x z hz])]
  simp only [h.read]
  exact mass_tail _ h.zero

lemma mixed_model (x : Coeff A.n) {t : ℝ} (ht : 0 < t)
    (hs : energy A.F ^ (r-1) - 1 ≤ t^2) (hb : energy A.F ^ (r-1) ≤ 2) :
    A.model.overlap x ≤ 6*r*t*Axis.total (A.obs x) := by
  rw [Discrete.overlap,pulled (A := A) (fun _ => h.cover) _
    (fun z hz => by simp [A.outside x z hz])]
  simp only [h.read]
  exact mixed _ h.zero ht hs hb

lemma replicate {t : ℝ} (ht : 0 < t) (hω : 0 < ω) (hη : 0 < η) (hc : 60*r*t ≤ ω/8)
    (hsmall : energy A.F ^ r - 1 < min η (min (t^2) (min 1 (ω/160)))) :
    A.model.Bounds σ S ω η m := by
  have he : energy A.F ^ (r-1) ≤ energy A.F ^ r :=
    pow_le_pow_right₀ (energy_ge h.zero) (Nat.sub_le _ _)
  obtain ⟨hb,h₁,h₂,h₃⟩ := (show _ ∧ _ ∧ _ ∧ _ from by
    simpa only [lt_min_iff] using hsmall : energy A.F ^ r - 1 < η ∧ energy A.F ^ r - 1 < t^2 ∧
      energy A.F ^ r - 1 < 1 ∧ energy A.F ^ r - 1 < ω/160)
  refine ⟨h.pos_kernel,h.even_kernel,?_,h.norm_kernel.trans_lt hb,?_,?_,h.cost_lt,h.env_le,
    h.pos,h.V_nonneg,h.cuts,h.coords,h.upper,h.test,?_,?_,?_⟩
  · have hh := A.kernel_lift 0
    simp [tensor,h.zero] at hh
    change |A.kernel 0 - 1| < η
    simpa [hh] using hη
  · exact A.lift.injective.comp h.mark_inj
  · exact fun i hi => h.mark_ne i (A.lift.injective (hi.trans A.lift_zero.symm))
  · intro x
    simp_rw [h.at_zero]
    exact h.central x
  · intro x
    change |S ^ 2 * A.model.mass x + channelEnergy A.C x - A.V x ^ 2| ≤ ω / 8 * A.V x ^ 2
    rw [h.norm_model]
    have hn : 0 ≤ energy A.F ^ (r-1) - 1 := sub_nonneg.mpr (one_le_pow₀ (energy_ge h.zero))
    have ht' : S^2 * Axis.total (A.obs x) ≤ 10 * A.V x ^ 2 := h.total x
    have hu := mul_le_mul (show energy A.F ^ (r-1) - 1 ≤ ω/160 by linarith) ht'
      (mul_nonneg (sq_nonneg _) (total_pos _)) (by positivity)
    have hl := mul_nonneg hn (mul_nonneg (sq_nonneg S) (total_pos (A.obs x)))
    exact abs_le.mpr (by constructor <;> linarith [abs_le.mp (h.compare x),mul_nonneg hω.le (sq_nonneg (A.V x))])
  · intro x
    have hu := mul_le_mul_of_nonneg_left (h.mixed_model x ht (by linarith) (by linarith)) (sq_nonneg S)
    have ht' : S^2 * Axis.total (A.obs x) ≤ 10 * A.V x ^ 2 := h.total x
    change S^2 * A.model.overlap x ≤ ω/8 * A.V x^2
    linarith [mul_le_mul_of_nonneg_right hc (sq_nonneg (A.V x)),
      mul_le_mul_of_nonneg_left ht' (by positivity : 0 ≤ 6*(r:ℝ)*t)]

end Bank.Bounds

theorem discrete_of_bank (H : BankSupply) : DiscreteSupply := by
  intro r hr σ hσ S ω η hS hω hω' hη m hm
  let t := ω/8 / (60*r)
  have ht : 0 < t := by unfold t; positivity
  have hc : 60*r*t ≤ ω/8 := (mul_div_cancel₀ _ (by positivity : 60*(r:ℝ) ≠ 0)).le
  let D := min η (min (t^2) (min 1 (ω/160)))
  have hD : 0 < D := by unfold D; positivity
  have he : ∀ᶠ u in 𝓝[>] (0:ℝ), (u+1)^r - 1 < D :=
    (show Continuous (fun u : ℝ => (u+1)^r - 1) by fun_prop).continuousWithinAt.tendsto.eventually
      (gt_mem_nhds (by simpa using hD))
  obtain ⟨ε,hε,hε'⟩ := ((show ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < u from self_mem_nhdsWithin).and he).exists
  obtain ⟨A,h⟩ := H r hr σ hσ S ω η ε hS hω hω' hη hε m hm
  refine ⟨A.model,h.replicate ht hω hη hc ?_⟩
  apply lt_of_le_of_lt _ hε'
  refine sub_le_sub ?_ le_rfl
  have hh : Axis.tail A.F < ε := h.small
  refine pow_le_pow_left₀ (Axis.energy_pos A.F) ?_ _
  rw [Axis.split,h.zero,one_pow]
  exact add_le_add hh.le le_rfl

end SCSUpdate.SharpModel
