module

public import Lean_Code.Update.LatticePairGrid

@[expose] public section

/-! Blockwise removal of phases. Each cyclic correction has a bounded
inverse. The product estimate follows by comparing it to the identity
in both directions before tensorizing. -/
noncomputable section
set_option autoImplicit false

open Finset Filter ShowcaseProofs.D
open scoped ENNReal Topology ComplexConjugate
namespace SCSUpdate.Lattice
namespace Pairing

open Readings

variable {I J : Type} [Fintype I] [Fintype J] {m n d : ℕ} [NeZero m] [NeZero n]
  {p K C : ℝ}

def Good (p K : ℝ) (U : COp I I) : Prop :=
  (∀ x, countNorm p (U x) ≤ K * countNorm p x) ∧ (∀ x, countNorm p x ≤ K * countNorm p (U x))

theorem good_id (hK : 1 ≤ K) : Good p K (LinearMap.id : COp I I) :=
  ⟨fun _ => le_mul_of_one_le_left (countNorm_nonneg _ _) hK,
    fun _ => le_mul_of_one_le_left (countNorm_nonneg _ _) hK⟩

theorem Good.pair {U : COp I I} {V : COp J J} (hp : 0 < p) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hu : Good p K U) (hv : Good p C V) : Good p (K*C) (ComplexOps.pair U V) := by
  refine ⟨ComplexOps.pair_bound hp hK hC U V hu.1 hv.1, fun x => ?_⟩
  exact ComplexOps.pair_replace hp hK hC LinearMap.id LinearMap.id U V hu.2 hv.2 x

theorem good_tensor [DecidableEq I] {U : Fin d → COp I I}
    (hp : 0 < p) (hK : 0 ≤ K) (hu : ∀ i, Good p K (U i)) :
    Good p (K^d) (ComplexOps.tensor U) := by
  constructor
  · intro x
    simpa only [prod_const, card_univ, Fintype.card_fin] using
      ComplexOps.tensor_bound (I := fun _ => I) (J := fun _ => I) hp U
        (fun _ => K) (fun _ => hK) (fun i => (hu i).1) x
  · intro x
    simpa only [prod_const, card_univ, Fintype.card_fin, ComplexOps.tensor_id,
      LinearMap.id_apply] using
      ComplexOps.tensor_replace (I := fun _ => I) (J := fun _ => I) (H := fun _ => I)
        hp (fun _ => LinearMap.id) U (fun _ => K) (fun _ => hK) (fun i => (hu i).2) x

theorem good_phase (W : Window) (θ : ℝ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (N : ℕ) [NeZero N], 2 ≤ N → ∀ p : ℝ, W.covers p →
      Good p B (phase N θ) := by
  obtain ⟨A,hA,h⟩ := phase_bound W θ
  obtain ⟨D,hD,h'⟩ := phase_bound W (-θ)
  refine ⟨1 + A + D, by linarith, fun N _ hN p hp => ⟨fun x => ?_,fun x => ?_⟩⟩
  · exact (h N hN p hp x).trans (mul_le_mul_of_nonneg_right (by linarith) (countNorm_nonneg _ _))
  · have hh := h' N hN p hp (phase N θ x)
    rw [← LinearMap.comp_apply, phase_inverse, LinearMap.id_apply] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (by linarith) (countNorm_nonneg _ _))

def Normal (p K : ℝ) (A : Op I I) (B : COp I I) : Prop :=
  ∃ U : COp I I, Good p K U ∧ U.comp (extend A) = B

def biv (v : ZMod m × ZMod n) (x : ZMod m × ZMod n) : ℂ :=
  wave v.1 x.1 * wave v.2 x.2

def LineFactor (p K : ℝ) (A : Op (ZMod m) (ZMod m)) (a c : ℝ) : Prop :=
  ∃ U : COp (ZMod m) (ZMod m), Good p K U ∧
    ∀ v, U (extend A (wave v)) = ((c:ℂ) * mag a v) • wave v

def BiFactor (p K : ℝ) (A : Op (ZMod m × ZMod n) (ZMod m × ZMod n)) (a b c : ℝ) : Prop :=
  ∃ U : COp (ZMod m × ZMod n) (ZMod m × ZMod n), Good p K U ∧
    ∀ v, U (extend A (biv v)) = ((c:ℂ) * (mag a v.1 * mag b v.2)) • biv v

theorem mag_zero (u : ZMod m) : mag 0 u = 1 := by simp [mag]

theorem line_id (hK : 1 ≤ K) : LineFactor p K (LinearMap.id : Op (ZMod m) (ZMod m)) 0 1 := by
  refine ⟨LinearMap.id, good_id hK, fun v => ?_⟩
  rw [extend_id, mag_zero]
  simp

theorem line_diff {θ : ℝ} (hθ : 0 < θ) (ht : θ < 1) (h : Good p K (phase m θ)) :
    LineFactor p K (diff m θ) θ 1 := by
  refine ⟨phase m θ,h,fun u => ?_⟩
  rw [wave_diff hθ ht, map_smul, wave_phase, smul_smul, mul_comm, rot_mul, Complex.ofReal_one, one_mul]

theorem line_label {θ : ℝ} (hθ : 0 < θ) (ht : θ < 1) (h : Good p K (phase m θ)) (c : ℝ) :
    LineFactor p K (c • label m θ) (-θ) c := by
  refine ⟨phase m θ,h,fun u => ?_⟩
  rw [extend_smul, LinearMap.smul_apply, wave_label hθ ht, map_smul, map_smul, wave_phase,
    smul_smul _ (rot θ u), mul_comm _ (rot θ u), rot_label, smul_smul]

theorem line_pair {A : Op (ZMod m) (ZMod m)} {B : Op (ZMod n) (ZMod n)}
    {a b s t : ℝ} (hp : 0 < p) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (ha : LineFactor p K A a s) (hb : LineFactor p C B b t) :
    BiFactor p (K*C) (Lattice.pair A B) a b (s*t) := by
  obtain ⟨U,hu,hA⟩ := ha
  obtain ⟨V,hv,hB⟩ := hb
  refine ⟨ComplexOps.pair U V, Good.pair hp hK hC hu hv, fun u => ?_⟩
  rw [← extend_pair, ← LinearMap.comp_apply, ComplexOps.pair_comp]
  funext x
  unfold biv
  rw [ComplexOps.pure_pair _ _ (wave u.1) (wave u.2), LinearMap.comp_apply, LinearMap.comp_apply, hA, hB]
  simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  ring

theorem bi_scalar (hK : 1 ≤ K) (c : ℝ) :
    BiFactor p K (c • LinearMap.id : Op (ZMod m × ZMod n) (ZMod m × ZMod n)) 0 0 c := by
  refine ⟨LinearMap.id, good_id hK, fun u => ?_⟩
  rw [extend_smul, extend_id, mag_zero, mag_zero]
  simp

theorem normal_tensor {A : Fin d → Op (ZMod m × ZMod n) (ZMod m × ZMod n)}
    {a b c : Fin d → ℝ} (hp : 0 < p) (hK : 0 ≤ K)
    (ha : ∀ i, BiFactor p K (A i) (a i) (b i) (c i))
    {w : ℝ} (hc : 0 < w * ∏ i, c i) :
    Normal p (K^d) (w • Lattice.tensor A) (posOp m n a b (w * ∏ i, c i)) := by
  choose U hu hU using ha
  refine ⟨ComplexOps.tensor U, good_tensor hp hK hu, ?_⟩
  rw [extend_smul, ← extend_tensor, LinearMap.comp_smul, ComplexOps.tensor_comp]
  apply biWave_ext
  intro u
  rw [posOp_wave a b hc, LinearMap.smul_apply]
  funext z
  have he : biWave u = fun t => ∏ i, biv (u i) (t i) := rfl
  rw [he, Pi.smul_apply, ComplexOps.tensor_pure _ (fun i => biv (u i))]
  simp only [LinearMap.comp_apply, hU, Pi.smul_apply, smul_eq_mul, prod_mul_distrib,
    Complex.ofReal_mul, Complex.ofReal_prod, mul_assoc]

end Pairing
end SCSUpdate.Lattice
