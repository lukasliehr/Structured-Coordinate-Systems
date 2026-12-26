module

public import Lean_Code.Update.HilbertAssemblySpace

@[expose] public section

/-! Graph spaces supplied by a single visit. The exterior vectors are
orthogonal to the whole central window. The graph is therefore isometric
to the synthesis norm augmented by the square of the functional. -/
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter StructuredBases
open scoped ENNReal Topology RealInnerProductSpace
namespace SCSUpdate.Hilbert

def factor (c δ : ℝ) : ℝ := (1 + δ) * Real.sqrt (1 + (4 * c)^2)

structure Graph (F : Block 2) (f : X) (R : ℕ) : Prop where
  target : Target R f
  geom : F.Geometry R Set.univ

namespace Graph

variable {F : Block 2} {f : X} {R : ℕ}

theorem orth (h : Graph F f R) {x : X} (hx : x ∈ window R) (i : Fin F.n) :
    ⟪x,F.y i⟫ = 0 := by
  obtain ⟨_, _, hF⟩ := h.geom.2.2
  exact disjoint_orth hx ((hF i).mono fun _ ht hy => (ht hy).1)

theorem orth_mix (h : Graph F f R) {x : X} (hx : x ∈ window R) (a : Fin F.n → ℝ) :
    ⟪x,F.synth a⟫ = 0 := by
  rw [Block.synth, inner_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [real_inner_smul_right, h.orth hx, mul_zero]

def packet (h : Graph F f R) : Packet where
  n := F.n
  hn := F.hn
  a := F.a
  v i := F.y i + F.ell (Pi.single i 1) • f
  ne i := by
    have ho : ⟪F.y i,F.ell (Pi.single i 1) • f⟫ = 0 := by
      rw [real_inner_comm, real_inner_smul_left, h.orth h.target.2, mul_zero]
    intro he
    have hs := ortho_sq ho
    rw [he, norm_zero] at hs
    nlinarith [norm_pos_iff.mpr (F.lin.ne_zero i), sq_nonneg ‖F.ell (Pi.single i 1) • f‖]

theorem mix (h : Graph F f R) (a : Fin F.n → ℝ) :
    h.packet.mix a = F.synth a + F.ell a • f := by
  have he : ∑ i, a i • Pi.single i (1 : ℝ) = a := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [hi.symm]
    · simp
  change (∑ i, a i • (F.y i + F.ell (Pi.single i 1) • f)) = _
  simp only [smul_add, Finset.sum_add_distrib, smul_smul, ← Finset.sum_smul]
  have hmap := congrArg F.ell he
  rw [map_sum] at hmap
  simp only [map_smul, smul_eq_mul] at hmap
  rw [hmap]
  rfl

theorem norm_sq (h : Graph F f R) (a : Fin F.n → ℝ) :
    ‖h.packet.mix a‖ ^ 2 = ‖F.synth a‖ ^ 2 + |F.ell a| ^ 2 := by
  rw [h.mix, ortho_sq ?_, norm_smul, Real.norm_eq_abs, h.target.1, mul_one]
  rw [real_inner_comm, real_inner_smul_left, h.orth_mix h.target.2, mul_zero]

theorem lower (h : Graph F f R) (a : Fin F.n → ℝ) : ‖F.synth a‖ ≤ ‖h.packet.mix a‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), h.norm_sq]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem upper (h : Graph F f R) {c d : ℝ} (hd : d ≤ 4 * c) (hF : F.FunctionalNorm d)
    (a : Fin F.n → ℝ) : ‖h.packet.mix a‖ ≤ Real.sqrt (1 + (4*c)^2) * ‖F.synth a‖ := by
  have hs : |F.ell a| ≤ 4 * c * ‖F.synth a‖ :=
    (hF.1 a).trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), h.norm_sq, mul_pow, Real.sq_sqrt (by positivity)]
  nlinarith [pow_le_pow_left₀ (abs_nonneg _) hs 2]

theorem cuts (h : Graph F f R) {c d K δ : ℝ} (hd : d ≤ 4 * c) (hF : F.FunctionalNorm d)
    (hk : K ≤ 1 + δ) (hδ : 0 ≤ δ) (hc : F.Cuts K) : h.packet.Cuts (factor c δ) := by
  intro k a
  calc
    _ ≤ Real.sqrt (1 + (4*c)^2) * ‖F.synth (fun i => if i.val < k then a i else 0)‖ :=
      h.upper hd hF _
    _ ≤ Real.sqrt (1 + (4*c)^2) * ((1+δ) * ‖h.packet.mix a‖) := by
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      exact (hc k a).trans (mul_le_mul hk (h.lower a) (norm_nonneg _) (by positivity))
    _ = _ := by unfold factor; ring

theorem error (h : Graph F f R) {g : X} {e : ℝ} (he : 0 ≤ e) (hE : F.Error g f e) :
    h.packet.Error (‖g‖⁻¹ • g) e := by
  intro a
  conv_lhs => rw [h.mix a]
  exact (hE a).trans (mul_le_mul_of_nonneg_left (h.lower a) he)

theorem bounded (h : Graph F f R) : ∃ r : ℝ, R < r ∧ h.packet.space ≤ window r := by
  obtain ⟨r, hr, hy⟩ := h.geom.2.2
  refine ⟨r, hr, Submodule.span_le.mpr ?_⟩
  rintro _ ⟨i,rfl⟩
  have hys : F.y i ∈ window r := by
    change ∀ᵐ t : ℝ, r < |t| → F.y i t = 0
    filter_upwards [hy i] with t ht using fun h' => by
      by_contra hn
      exact h'.not_ge (ht hn).2
  exact (window r).add_mem hys ((window r).smul_mem _ (window_mono hr.le h.target.2))

theorem stays_orth (h : Graph F f R) {s : State} (hr : s.radius ≤ R)
    (hf : ∀ x ∈ s.E, ⟪x,f⟫ = 0) : ∀ x ∈ s.E, ∀ y ∈ h.packet.space, ⟪x,y⟫ = 0 := by
  intro x hx y hy
  obtain ⟨a,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hy
  change Fin F.n → ℝ at a
  change ⟪x,h.packet.mix a⟫ = 0
  rw [h.mix a, inner_add_right, h.orth_mix (window_mono hr (s.support hx)),
    real_inner_smul_right, hf _ hx, mul_zero, add_zero]

/-- Correct the central residual along a vector at which the functional
attains its norm. This also applies when that residual is zero. -/
theorem gain (h : Graph F f R) {s t : State} {w : X}
    (ht : t.E = s.E ⊔ h.packet.space)
    (hf : ‖w - s.E.starProjection w‖ • f = w - s.E.starProjection w)
    {c d : ℝ} (hc : 0 < c) (hd : c/2 ≤ d) (hF : F.FunctionalNorm d) :
    t.distSq w * (1 + (c/2)^2) ≤ s.distSq w := by
  obtain ⟨a, ha, he⟩ := hF.2
  let r := ‖w - s.E.starProjection w‖
  let z := r * d / (1 + d^2)
  have hy : s.E.starProjection w + z • h.packet.mix a ∈ t.E := by
    rw [ht]
    exact Submodule.add_mem_sup (s.E.starProjection_apply_mem _) (h.packet.space.smul_mem z
      (h.packet.mix_mem a))
  have hv : w - (s.E.starProjection w + z • h.packet.mix a) =
      (r - z * d) • f + (-z) • F.synth a := by
    rw [sub_add_eq_sub_sub, ← hf, h.mix, he, smul_add, smul_smul]
    unfold r
    module
  have ho : ⟪(r - z * d) • f, (-z) • F.synth a⟫ = 0 := by
    rw [real_inner_smul_left, real_inner_smul_right, h.orth_mix h.target.2, mul_zero, mul_zero]
  have hle := t.distSq_le w hy
  rw [hv, ortho_sq ho, norm_smul, norm_smul, h.target.1, ha, mul_one, mul_one, norm_neg,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at hle
  have hd' : (c/2)^2 ≤ d^2 := pow_le_pow_left₀ (by positivity) hd _
  calc
    _ ≤ ((r - z*d)^2 + z^2) * (1 + d^2) :=
      mul_le_mul hle (by linarith) (by positivity) (by positivity)
    _ = r^2 := by
      unfold z
      have hp : 0 < 1 + d ^ 2 := by positivity
      field_simp
      ring
    _ = s.distSq w := rfl

end Graph
end SCSUpdate.Hilbert
