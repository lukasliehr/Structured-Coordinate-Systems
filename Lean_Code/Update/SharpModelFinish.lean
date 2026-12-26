module

public import Lean_Code.Update.DensityInputs
public import Lean_Code.Update.Models

@[expose] public section

/-!
# Passing from a finite Hilbert model to the normalized test

This file handles attainment of the norm of the scalar functional, control of
the prefix constant after comparison, and rescaling a packet by the reciprocal
norm of the final generator.
-/
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter
open scoped ENNReal Topology
namespace SCSUpdate
namespace Block

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] (F : Block p)

theorem synth_smul (t : ℝ) (x : Fin F.n → ℝ) :
    F.synth (t • x) = t • F.synth x := by
  simp only [synth, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

theorem synth_ne {x : Fin F.n → ℝ} (hx : x ≠ 0) : F.synth x ≠ 0 := by
  intro h
  exact hx (funext ((Fintype.linearIndependent_iff.mp F.lin) x h))

/-- The coordinate bound makes the inverse image of the synthesis sphere compact. -/
theorem exists_functionalNorm {C : ℝ} (hC : 0 ≤ C) (h : F.Coordinates C) :
    ∃ d : ℝ, F.FunctionalNorm d := by
  let S := {x : Fin F.n → ℝ | ‖F.synth x‖ = 1}
  have hcompact : IsCompact S := by
    refine (isCompact_closedBall (0 : Fin F.n → ℝ) C).of_isClosed_subset ?_ ?_
    · apply isClosed_eq _ continuous_const
      unfold synth
      fun_prop
    · intro x hx
      rw [Metric.mem_closedBall, dist_zero_right]
      apply (pi_norm_le_iff_of_nonneg hC).mpr
      intro i
      rw [Real.norm_eq_abs]
      change ‖F.synth x‖ = 1 at hx
      refine (Finset.single_le_sum (f := fun j => |x j|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans ?_
      simpa only [hx, mul_one] using h x
  have hscale (x : Fin F.n → ℝ) (hx : x ≠ 0) : ‖F.synth x‖⁻¹ • x ∈ S := by
    change ‖F.synth _‖ = 1
    rw [synth_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (F.synth_ne hx))
  have hne : S.Nonempty := by
    let i : Fin F.n := ⟨0, F.hn⟩
    exact ⟨_, hscale (fun _ => 1) (fun h => one_ne_zero (congrFun h i))⟩
  obtain ⟨y, hy, hmax⟩ := hcompact.exists_isMaxOn hne
    F.ell.continuous_of_finiteDimensional.continuousOn
  have hle (x : Fin F.n → ℝ) : F.ell x ≤ F.ell y * ‖F.synth x‖ := by
    by_cases hx : x = 0
    · simp [hx, synth]
    have hm : F.ell (‖F.synth x‖⁻¹ • x) ≤ F.ell y := hmax (hscale _ hx)
    rw [map_smul, smul_eq_mul, inv_mul_le_iff₀ (norm_pos_iff.mpr (F.synth_ne hx)),
      mul_comm ‖F.synth x‖] at hm
    exact hm
  refine ⟨F.ell y, ?_, y, hy, rfl⟩
  intro x
  refine abs_le.mpr ⟨?_, hle x⟩
  have hn := hle ((-1 : ℝ) • x)
  rw [map_smul, synth_smul, norm_smul, norm_neg, norm_one, one_mul, smul_eq_mul, neg_one_mul] at hn
  exact neg_le.mp hn

end Block

namespace SharpModel
open Density

abbrev X := L ℝ 2
abbrev Coeff (n : ℕ) := Fin n → ℝ

/-- All columns are listed in the final order, after the sign changes. -/
structure Packet where
  n : ℕ
  hn : 0 < n
  a : Fin n → ℝ
  Y : Coeff n →ₗ[ℝ] X
  u : Coeff n →ₗ[ℝ] ℝ
  V : Coeff n → ℝ

namespace Packet
variable (P : Packet)

def Geo (R : ℕ) : Prop :=
  (∀ i, (R : ℝ) < |P.a i|) ∧ (∀ i j, i ≠ j → (R : ℝ) < |P.a i - P.a j|) ∧
  ∃ L : ℝ, R < L ∧ ∀ i, ∀ᵐ x, P.Y (Pi.single i 1) x ≠ 0 → R < |x| ∧ |x| ≤ L

structure Estimates (B ω : ℝ) : Prop where
  pos : 0 < B
  nonneg : 0 ≤ ω
  small : ω ≤ 1 / 8
  V_nonneg : ∀ x, 0 ≤ P.V x
  compare : ∀ x, |‖P.Y x‖ - P.V x| ≤ ω * P.V x
  cuts : ∀ k x, P.V (Block.trunc k x) ≤ (1 + ω) * P.V x
  coords : ∀ x, ∑ i, |x i| ≤ B * P.V x
  upper : ∀ x, |P.u x| ≤ P.V x
  test : ∃ x, P.u x = 1 ∧ P.V x ≤ 1 + ω

theorem columns (x : Coeff P.n) :
    ∑ i, x i • P.Y (Pi.single i 1) = P.Y x := by
  simp only [← map_smul, ← map_sum]
  congr 1
  funext i
  simp [Finset.sum_apply, Pi.single_apply]

namespace Estimates
variable {P} {B ω : ℝ} (h : P.Estimates B ω)
include h

theorem lower (x : Coeff P.n) : (1 - ω) * P.V x ≤ ‖P.Y x‖ := by
  linarith [(abs_le.mp (h.compare x)).1]

theorem inverse (x : Coeff P.n) : P.V x ≤ 2 * ‖P.Y x‖ := by
  nlinarith [h.V_nonneg x, h.small, h.lower x]

theorem coefficients (x : Coeff P.n) : ∑ i, |x i| ≤ 2 * B * ‖P.Y x‖ :=
  (h.coords x).trans ((mul_le_mul_of_nonneg_left (h.inverse x) h.pos.le).trans_eq (by ring))

theorem independent (z : ℝ) (hz : 0 < z) :
    LinearIndependent ℝ (fun i => z • P.Y (Pi.single i 1)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro x hx i
  simp only [smul_comm (x _) z, ← Finset.smul_sum, P.columns] at hx
  have hY := (smul_eq_zero.mp hx).resolve_left hz.ne'
  have hu := (Finset.single_le_sum (f := fun j => |x j|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ i)).trans (h.coefficients x)
  simpa only [hY, norm_zero, mul_zero, abs_nonpos_iff] using hu

def block (z α : ℝ) (hz : 0 < z) : Block 2 where
  n := P.n
  hn := P.hn
  a := P.a
  y i := z • P.Y (Pi.single i 1)
  lin := h.independent z hz
  ell := (z * α) • P.u

variable {z α : ℝ} (hz : 0 < z)

theorem synth (x : Coeff P.n) : (h.block z α hz).synth x = z • P.Y x := by
  change ∑ i, x i • (z • P.Y (Pi.single i 1)) = _
  simp only [smul_comm (x _) z, ← Finset.smul_sum, P.columns]

theorem norm_synth (x : Coeff P.n) : ‖(h.block z α hz).synth x‖ = z * ‖P.Y x‖ := by
  rw [h.synth, norm_smul, Real.norm_of_nonneg hz.le]

theorem geometry {R : ℕ} (hg : P.Geo R) : (h.block z α hz).Geometry R Set.univ := by
  obtain ⟨hl, hd, L, hL, hY⟩ := hg
  refine ⟨fun i => ⟨Set.mem_univ _, hl i⟩, hd, L, hL, ?_⟩
  intro i
  filter_upwards [hY i, Lp.coeFn_smul z (P.Y (Pi.single i 1))] with x hx hs
  change (z • P.Y (Pi.single i 1)) x ≠ 0 → _
  rw [hs, Pi.smul_apply]
  exact fun hne => hx (fun he => hne (by rw [he, smul_zero]))

theorem bound_coords : (h.block z α hz).Coordinates (2 * B / z) := by
  intro x
  change Coeff P.n at x
  change ∑ i : Fin P.n, |x i| ≤ _
  rw [h.norm_synth]
  exact (h.coefficients x).trans_eq (by field_simp)

theorem prefix_bound : (h.block z α hz).Cuts ((1 + ω)^2 / (1 - ω)) := by
  have hw : 0 < 1 - ω := by linarith [h.small]
  have hw' := h.nonneg
  intro k x
  change Coeff P.n at x
  change ‖(h.block z α hz).synth (Block.trunc (n := P.n) k x)‖ ≤ _
  rw [h.norm_synth, h.norm_synth, mul_left_comm _ z]
  apply mul_le_mul_of_nonneg_left _ hz.le
  calc
    ‖P.Y (Block.trunc k x)‖ ≤ (1 + ω) * P.V (Block.trunc k x) := by
      linarith [(abs_le.mp (h.compare (Block.trunc k x))).2]
    _ ≤ (1 + ω) * ((1 + ω) * P.V x) := mul_le_mul_of_nonneg_left (h.cuts k x) (by positivity)
    _ = (1 + ω)^2 / (1 - ω) * ((1 - ω) * P.V x) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (h.lower x) (by positivity)

theorem functional {c : ℝ} (hc : 0 < c) (hα : α ∈ Set.Ioo c (2 * c)) :
    ∃ d ∈ Set.Ioo (c/2) (4*c), (h.block z α hz).FunctionalNorm d := by
  have hB := h.pos
  have hα₀ := hc.trans hα.1
  obtain ⟨d, hd⟩ := (h.block z α hz).exists_functionalNorm (by positivity : 0 ≤ 2 * B / z)
    (h.bound_coords hz)
  refine ⟨d, ⟨?_, ?_⟩, hd⟩
  · obtain ⟨x, hx, hV⟩ := h.test
    have hu : ‖P.Y x‖ < 2 := by
      have hh := (abs_le.mp (h.compare x)).2
      have hw := h.small
      nlinarith [h.V_nonneg x]
    have hm := hd.1 x
    rw [h.norm_synth] at hm
    change |z * α * P.u x| ≤ _ at hm
    rw [hx, mul_one, abs_of_pos (mul_pos hz hα₀), mul_left_comm d z] at hm
    have hle := le_of_mul_le_mul_left hm hz
    by_contra! hbad
    have hbound := mul_le_mul_of_nonneg_right hbad (norm_nonneg (P.Y x))
    nlinarith [hα.1]
  · obtain ⟨x, hx, he⟩ := hd.2
    change Coeff P.n at x
    rw [h.norm_synth] at hx
    change z * α * P.u x = d at he
    have hu := (le_abs_self _).trans ((h.upper x).trans (h.inverse x))
    calc
      d = z * α * P.u x := he.symm
      _ ≤ z * α * (2 * ‖P.Y x‖) := mul_le_mul_of_nonneg_left hu (by positivity)
      _ = 2 * α * (z * ‖P.Y x‖) := by ring
      _ < _ := by rw [hx]; linarith [hα.2]

end Estimates

/-- The error separates the central cell from a uniform perturbation of columns. -/
def RawError (g f : X) (α q τ : ℝ) : Prop :=
  ∀ x : Coeff P.n, ‖(∑ i, x i • translateClass (P.a i) g) - (P.Y x + (α * P.u x) • f)‖ ≤
    q * P.V x + τ * ∑ i, |x i|

theorem raw_error_of_columns (g f : X) (α q τ : ℝ) (w : Fin P.n → X)
    (hcol : ∀ i, ‖translateClass (P.a i) g - w i‖ ≤ τ)
    (hc : ∀ x : Coeff P.n, ‖(∑ i, x i • w i) - (P.Y x + (α * P.u x) • f)‖ ≤ q * P.V x) :
    P.RawError g f α q τ := by
  intro x
  rw [add_comm (q * P.V x)]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∑ i, x i • w i) _).trans
    (add_le_add ?_ (hc x))
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_comm τ]
  exact mul_le_mul_of_nonneg_left (hcol i) (abs_nonneg _)

namespace Estimates
variable {P} {B ω : ℝ} (h : P.Estimates B ω)
include h

theorem error {g f : X} {α q τ : ℝ} (he : P.RawError g f α q τ)
    (hq : 0 ≤ q) (hτ : 0 ≤ τ) (hg : 0 < ‖g‖) :
    (h.block ‖g‖⁻¹ α (inv_pos.mpr hg)).Error g f (2 * (q + τ * B)) := by
  let z := ‖g‖⁻¹
  have hz : 0 < z := inv_pos.mpr hg
  intro x
  change Coeff P.n at x
  change ‖(∑ i, x i • translateClass (P.a i) (z • g)) -
    ((h.block z α hz).synth x + (z * α * P.u x) • f)‖ ≤ _
  have hsc (a : ℝ) : translateClass a (z • g) = z • translateClass a g :=
    (Lp.compMeasurePreservingₗ ℝ (fun x : ℝ => x - a) (measurePreserving_sub_right volume a)).map_smul z g
  simp only [hsc, smul_comm (x _) z, ← Finset.smul_sum]
  rw [h.synth, mul_assoc z α, mul_smul z, ← smul_add, ← smul_sub, norm_smul, norm_smul,
    Real.norm_of_nonneg hz.le, mul_left_comm _ z]
  apply mul_le_mul_of_nonneg_left _ hz.le
  have hB := h.pos
  refine (he x).trans ?_
  calc
    _ ≤ q * P.V x + τ * (B * P.V x) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (h.coords x) hτ)
    _ = (q + τ * B) * P.V x := by ring
    _ ≤ (q + τ * B) * (2 * ‖P.Y x‖) :=
      mul_le_mul_of_nonneg_left (h.inverse x) (by positivity)
    _ = _ := by ring

/-- Passage to a Hilbert family, including the strict cut and functional margins. -/
theorem finish {g f : X} {α c δ τ : ℝ} {R m : ℕ} (hm : 0 < m)
    (hc : 0 < c) (hα : α ∈ Set.Ioo c (2 * c)) (hδ : 0 < δ) (hw : ω ≤ δ/20)
    (hg : g ≠ 0) (hgeo : P.Geo R) (hτ : 0 ≤ τ) (hτB : τ * B ≤ 1 / (8 * m))
    (he : P.RawError g f α (1 / (4 * m)) τ) :
    ∃ (F : Block 2) (e C : ℝ), 0 < e ∧ e < 1 / (m : ℝ) ∧ 0 < C ∧ F.Coordinates C ∧
      F.HilbertFamily g f R c δ e := by
  have hg' := norm_pos_iff.mpr hg
  have hz := inv_pos.mpr hg'
  have hB := h.pos
  refine ⟨h.block ‖g‖⁻¹ α hz, 2 * (1 / (4 * m) + τ * B), 2 * B / ‖g‖⁻¹,
    by positivity, ?_, by positivity, h.bound_coords hz,
    h.geometry hz hgeo, ⟨_, ?_, h.prefix_bound hz⟩,
    h.error he (by positivity) hτ hg', h.functional hz hc hα⟩
  · have hs : 2 * (1 / (4 * (m : ℝ)) + 1 / (8 * m)) < 1 / m := by
      field_simp
      norm_num
    linarith
  · rw [div_lt_iff₀ (by linarith [h.small] : 0 < 1 - ω)]
    nlinarith [h.nonneg, h.small]

end Estimates
end Packet
end SharpModel
end SCSUpdate
