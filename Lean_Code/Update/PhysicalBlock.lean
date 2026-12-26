module

public import Lean_Code.Update.SharpModelFinish
public import Lean_Code.Update.LatticeInputs

@[expose] public section

/-! Transfer a finite model to a normalized block on the line. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter
open scoped ENNReal Topology
namespace SCSUpdate.Lattice
namespace Physical

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {n : ℕ}

abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev X (p : ℝ≥0∞) := L ℝ p

/-- All estimates in this record concern unnormalized columns. -/
structure Plan (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) where
  hn : 0 < n
  a : Vec n
  σ : Vec n
  signs : ∀ i, σ i = 1 ∨ σ i = -1
  Y : Vec n →ₗ[ℝ] X p
  D : X p →ₗ[ℝ] Vec n
  u : Vec n →ₗ[ℝ] ℝ
  W : Vec n → ℝ
  inverse : ∀ x, D (Y x) = x

def transferConst (C U : ℝ) := max (8*U*U) (U*C*U)

namespace Plan
variable (P : Plan p n)

def Bound (C U B : ℝ) :=
  (∀ x, ‖P.Y x‖ ≤ U * P.W x) ∧ (∀ y, P.W (P.D y) ≤ U * ‖y‖) ∧
  (∀ k x, P.W (Block.trunc k x) ≤ C * P.W x) ∧
  (∀ x, ∑ i, |x i| ≤ B * P.W x) ∧
  (∀ x, |P.u x| ≤ P.W x) ∧ ∃ x, P.u x = 1 ∧ P.W x ≤ 2

def Geometry (R : ℕ) : Prop :=
  (∀ i, (R:ℝ) < |P.a i|) ∧ (∀ i j, i ≠ j → (R:ℝ) < |P.a i-P.a j|) ∧
  ∃ L : ℝ, (R:ℝ) < L ∧ ∀ x, ∀ᵐ t, P.Y x t ≠ 0 → R < |t| ∧ |t| ≤ L

def Error (g f : X p) (α q : ℝ) : Prop :=
  ∀ x, ‖(∑ i, (P.σ i * x i) • translateClass (P.a i) g) -
    (P.Y x + (α*P.u x) • f)‖ ≤ q * P.W x

def flip : Vec n →ₗ[ℝ] Vec n where
  toFun x i := P.σ i * x i
  map_add' x y := by ext; simp [mul_add]
  map_smul' t x := by ext; simp [mul_left_comm]

theorem flip_apply (x : Vec n) (i : Fin n) : P.flip x i = P.σ i * x i := rfl
theorem flip_sign (x : Vec n) (i : Fin n) : P.σ i * P.flip x i = x i := by
  rw [P.flip_apply]; rcases P.signs i with h | h <;> simp [h]

theorem flip_flip (x : Vec n) : P.flip (P.flip x) = x := funext (P.flip_sign x)

theorem flip_abs (x : Vec n) (i : Fin n) : |P.flip x i| = |x i| := by
  rw [P.flip_apply]; rcases P.signs i with h | h <;> simp [h]

theorem flip_trunc (k : ℕ) (x : Vec n) :
    P.flip (Block.trunc k x) = Block.trunc k (P.flip x) := by
  ext i
  simp [Block.trunc,flip_apply]

def columns (z : ℝ) (i : Fin n) : X p := z⁻¹ • P.Y (P.flip (Pi.single i 1))

theorem synth (z : ℝ) (x : Vec n) :
    ∑ i, x i • P.columns z i = z⁻¹ • P.Y (P.flip x) := by
  simp only [columns,smul_comm (x _) z⁻¹,← Finset.smul_sum,← map_smul,← map_sum]
  congr 3
  ext i
  simp [Finset.sum_apply,Pi.single_apply]

def decoder (z : ℝ) : X p →ₗ[ℝ] Vec n :=
  P.flip.comp (P.D.comp (z • LinearMap.id))

theorem decode {z : ℝ} (hz : 0 < z) (x : Vec n) :
    P.decoder z (∑ i, x i • P.columns z i) = x := by
  rw [synth]
  change P.flip (P.D (z • z⁻¹ • P.Y (P.flip x))) = x
  rw [smul_inv_smul₀ hz.ne', P.inverse, flip_flip]

def block (z α : ℝ) (hz : 0 < z) : Block p where
  n := n
  hn := P.hn
  a := P.a
  y := P.columns z
  lin := Block.independent_of_decoder _ _ (P.decode hz)
  ell := (z⁻¹ * α) • P.u.comp P.flip

theorem block_synth {z : ℝ} (α : ℝ) (hz : 0 < z) (x : Vec n) :
    (P.block z α hz).synth x = z⁻¹ • P.Y (P.flip x) := P.synth z x

theorem block_norm {z : ℝ} (α : ℝ) (hz : 0 < z) (x : Vec n) :
    ‖(P.block z α hz).synth x‖ = z⁻¹ * ‖P.Y (P.flip x)‖ := by
  rw [block_synth, norm_smul_of_nonneg (by positivity : 0 ≤ z⁻¹)]

variable {C U B α z q e : ℝ} {R : ℕ} {g f : X p}

theorem geometry (hz : 0 < z) (h : P.Geometry R) :
    (P.block z α hz).Geometry R Set.univ := by
  obtain ⟨ha,hsep, L,hL,hs⟩ := h
  refine ⟨fun i => ⟨trivial,ha i⟩,hsep,L,hL,?_⟩
  intro i
  let x := P.flip (Pi.single i 1)
  filter_upwards [hs x,Lp.coeFn_smul z⁻¹ (P.Y x)] with t ht he hn
  change (z⁻¹ • P.Y x) t ≠ 0 at hn
  exact ht (fun h => hn (by rw [he, Pi.smul_apply,h,smul_zero]))

theorem lower (h : P.Bound C U B) (x) : P.W x ≤ U * ‖P.Y x‖ := by
  simpa only [P.inverse] using h.2.1 (P.Y x)

theorem read (h : P.Bound C U B) (hz : 0 < z) (v) :
    P.W (P.flip (P.decoder z v)) ≤ (U*z) * ‖v‖ := by
  change P.W (P.flip (P.flip (P.D (z • v)))) ≤ _
  rw [P.flip_flip]
  simpa only [norm_smul_of_nonneg hz.le, mul_assoc] using h.2.1 (z • v)

theorem comparison (h : P.Bound C U B) (hC : 1 ≤ C) (hU : 0 < U)
    (hB : 0 < B) (hz : 0 < z) (α : ℝ) :
    (P.block z α hz).Comparison (fun x => P.W (P.flip x)) (z⁻¹*U) (U*z) C B := by
  refine ⟨⟨by positivity,by positivity,by linarith,hB.le⟩, ?_, ?_, ?_, ?_⟩
  · intro x
    change Vec n at x
    rw [block_norm, mul_assoc z⁻¹]
    exact mul_le_mul_of_nonneg_left (h.1 _) (by positivity)
  · intro x
    change Vec n at x
    rw [block_norm, mul_assoc, mul_inv_cancel_left₀ hz.ne']
    exact P.lower h _
  · intro k x
    change Vec n at x
    rw [P.flip_trunc]
    exact h.2.2.1 _ _
  · intro x
    change Vec n at x
    change ∑ i : Fin n, |x i| ≤ B * P.W (P.flip x)
    simpa only [flip_abs] using h.2.2.2.1 (P.flip x)


theorem functional (h : P.Bound C U B) (hC : 1 ≤ C) (hU : 0 < U)
    (hB : 0 < B) (hz : 0 < z) (hα : α ∈ Set.Ioo (4*U) (8*U)) :
    ∃ d ∈ Set.Icc (2:ℝ) (transferConst C U), (P.block z α hz).FunctionalNorm d := by
  have ha := hα.1
  have ha' := hα.2
  have hα0 : 0 < α := by linarith
  obtain ⟨d,hd⟩ := (P.block z α hz).exists_functionalNorm (by positivity)
    (P.comparison h hC hU hB hz α).transfer.2
  refine ⟨d,⟨?_,?_⟩,hd⟩
  · obtain ⟨x,hx,hw⟩ := h.2.2.2.2.2
    have hu := hd.1 (P.flip x)
    change |z⁻¹ * α * P.u (P.flip (P.flip x))| ≤ _ at hu
    rw [P.block_norm, flip_flip,hx,mul_one,abs_of_pos (by positivity : 0 < z⁻¹*α),
      mul_left_comm d z⁻¹] at hu
    have hle := le_of_mul_le_mul_left hu (inv_pos.mpr hz)
    by_contra! hbad
    have ht := (h.1 x).trans (mul_le_mul_of_nonneg_left hw hU.le)
    nlinarith [norm_nonneg (P.Y x)]
  · obtain ⟨x,hx,he⟩ := hd.2
    change Vec n at x
    rw [P.block_norm] at hx
    change z⁻¹ * α * P.u (P.flip x) = d at he
    have hh := (le_abs_self _).trans ((h.2.2.2.2.1 _).trans (P.lower h (P.flip x)))
    calc
      d = z⁻¹ * α * P.u (P.flip x) := he.symm
      _ ≤ z⁻¹ * α * (U * ‖P.Y (P.flip x)‖) := mul_le_mul_of_nonneg_left hh (by positivity)
      _ = α * U * (z⁻¹ * ‖P.Y (P.flip x)‖) := by ring
      _ ≤ 8*U*U := by rw [hx,mul_one]; exact mul_le_mul_of_nonneg_right ha'.le hU.le
      _ ≤ _ := le_max_left _ _

theorem error (h : P.Bound C U B) (hg : 0 < ‖g‖) (hraw : P.Error g f α q)
    (hq : 0 ≤ q) (he : q * U ≤ e) :
    (P.block ‖g‖ α hg).Error g f e := by
  intro x
  change Vec n at x
  change ‖(∑ i : Fin n, x i • translateClass (P.a i) (‖g‖⁻¹ • g)) -
    ((P.block ‖g‖ α hg).synth x + (‖g‖⁻¹ * α * P.u (P.flip x)) • f)‖ ≤ _
  have hs (a : ℝ) : translateClass a (‖g‖⁻¹ • g) = ‖g‖⁻¹ • translateClass a g :=
    (Lp.compMeasurePreservingₗ ℝ (fun x : ℝ => x-a)
      (measurePreserving_sub_right volume a)).map_smul _ g
  simp only [hs, smul_comm (x _) ‖g‖⁻¹, ← Finset.smul_sum]
  rw [P.block_norm,P.block_synth, mul_assoc ‖g‖⁻¹ α, mul_smul ‖g‖⁻¹, ← smul_add, ← smul_sub,
    norm_smul_of_nonneg (inv_nonneg.mpr hg.le), mul_left_comm e ‖g‖⁻¹]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hg.le)
  have he' := hraw (P.flip x)
  simp only [P.flip_sign] at he'
  apply he'.trans
  apply (mul_le_mul_of_nonneg_left (P.lower h _) hq).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right he (norm_nonneg _)

theorem nonzero (h : P.Bound C U B) (hU : 0 < U) (hgeo : P.Geometry R) (hf : Target R f)
    (hraw : P.Error g f α q) (hq : q * U < 1) : g ≠ 0 := by
  intro hg
  obtain ⟨x,hx,-⟩ := h.2.2.2.2.2
  have hw : 0 < P.W x := by
    have hh := h.2.2.2.2.1 x
    rw [hx,abs_one] at hh
    exact zero_lt_one.trans_le hh
  have hl : ‖P.Y x‖ ≤ ‖P.Y x + (α*P.u x) • f‖ := by
    obtain ⟨-, -, L, -, hs⟩ := hgeo
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hs x, hf.2, Lp.coeFn_smul (α*P.u x) f,
      Lp.coeFn_add (P.Y x) ((α*P.u x) • f)] with t ht ht' he ha
    by_cases hz : P.Y x t = 0
    · simp [hz]
    rw [ha, Pi.add_apply, he, Pi.smul_apply, ht' (ht hz).1, smul_zero,add_zero]
  have he := hraw x
  have ht (a) : translateClass (p := p) a 0 = 0 := map_zero (Lp.compMeasurePreserving
    (fun x : ℝ => x-a) (measurePreserving_sub_right volume a))
  simp only [hg, ht, smul_zero,Finset.sum_const_zero,zero_sub,norm_neg] at he
  have hh := (P.lower h x).trans (mul_le_mul_of_nonneg_left (hl.trans he) hU.le)
  nlinarith [mul_lt_mul_of_pos_right hq hw]

theorem finish (h : P.Bound C U B) (hC : 1 ≤ C) (hU : 0 < U)
    (hB : 0 < B) (hα : α ∈ Set.Ioo (4*U) (8*U))
    (hgeo : P.Geometry R) (hf : Target R f) (hraw : P.Error g f α q)
    (hq : 0 ≤ q) (he : q * U ≤ e) (he' : e < 1)
    (hZ : ‖g‖ ≤ z) :
    g ≠ 0 ∧ ∃ F : Block p, F.Family g f R Set.univ (transferConst C U) e ∧
      F.Coordinates (B * (U * z)) := by
  have hg := P.nonzero h hU hgeo hf hraw (he.trans_lt he')
  have hz := norm_pos_iff.mpr hg
  obtain ⟨d, hd, hfunc⟩ := P.functional h hC hU hB hz hα
  have hcmp := P.comparison h hC hU hB hz α
  have hc : ‖g‖⁻¹ * U * C * (U * ‖g‖) ≤ transferConst C U := by
    apply le_trans _ (le_max_right _ _)
    apply le_of_eq
    field_simp
  have hu : ‖g‖⁻¹ * U * (U * ‖g‖) ≤ transferConst C U := by
    apply le_trans _ hc
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hC) (by positivity)
  obtain ⟨hF,hco⟩ := hcmp.family (P.geometry hz hgeo) (P.error h hz hraw hq he)
    (P.decoder ‖g‖) (P.decode hz) (P.read h hz) hfunc hd hc hu
  refine ⟨hg,P.block ‖g‖ α hz,hF,?_⟩
  intro x
  apply (hco x).trans
  gcongr

end Plan
end Physical
end SCSUpdate.Lattice
