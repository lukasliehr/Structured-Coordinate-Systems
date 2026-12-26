module

public import Lean_Code.Update.LatticeDecodeInput
public import Lean_Code.Update.LatticePair

@[expose] public section

/-! Reconstruction for one nonempty face. Project the simultaneous
decoder back onto the correct component before synthesis. -/
noncomputable section
set_option autoImplicit false

open Finset
namespace SCSUpdate.Lattice
namespace Decode

open Setup
variable {F : Scale} {s ε p H B C : ℝ} {r : ℕ} (P : Setup F s ε)

def faceLoss (F : Scale) (B : ℝ) :=
  (13:ℝ)^F.d + (B+2)^F.d * (27*B+48)^F.d

def loss (F : Scale) (B C : ℝ) :=
  faceLoss F B * C * (1 + (27*B+48)^F.d)

theorem loss_nonneg (hB : F.Rules B) (hC : 0 ≤ C) : 0 ≤ loss F B C := by
  have hb : 0 ≤ B := by linarith [hB.large]
  unfold loss faceLoss
  positivity

def returnMap (T : Finset P.Dims) := (P.restore T).comp (P.component T)

theorem return_eq (T : Finset P.Dims) :
    returnMap P T = tensor (fun i => if i ∈ T then P.fill.comp P.μ else P.R) := by
  simp only [returnMap, restore, component, tensor_comp, synth_split]

theorem fixed_correct (T : Finset P.Dims) (y : P.Rows → ℝ) :
    tensor (P.correct T) (tensor (P.correct T) y) = tensor (P.correct T) y := by
  rw [← LinearMap.comp_apply, tensor_comp]
  have he (i : P.Dims) : (P.correct T i).comp (P.correct T i) = P.correct T i :=
    LinearMap.ext (P.correct_idem T i)
  simp only [he]

theorem face_vanish {T : Finset P.Dims} (hT : T ≠ univ) (p : ℝ) (y : P.Rows → ℝ)
    (hy : tensor (P.correct T) y = y) : P.face p univ (P.restore T y) = 0 := by
  obtain ⟨i,hi⟩ : ∃ i, i ∉ T := by
    by_contra! h
    exact hT (eq_univ_of_forall h)
  rw [← hy, face, observe, restore, ← LinearMap.comp_apply _ (tensor (P.correct T)),
    tensor_comp, ← LinearMap.comp_apply, tensor_comp]
  funext z
  rw [tensor_apply]
  apply sum_eq_zero
  intro t _
  apply mul_eq_zero_of_left
  refine prod_eq_zero (mem_univ i) ?_
  simp only [faceWord, mem_univ, ite_true, letter, LinearMap.comp_apply, marked,
    μ_correct_out _ hi, map_zero, Pi.zero_apply]

theorem corr_face (hp : Valid F s p) (T U : Finset P.Dims) (y : P.Rows → ℝ) :
    countNorm p (P.face p U (P.restore T (tensor (P.correct T) y))) ≤
      13^F.d * countNorm p (tensor (P.mag p T) y) := by
  refine (P.face_restore hp T U _ (fixed_correct P T y)).trans ?_
  have h := tensor_replace (F.W.pos hp.covers)
    (fun i => (P.mag p T i).comp (P.correct T i)) (P.mag p T)
    (fun _ => 13) (fun _ => by norm_num) (P.correct_mag hp T) y
  simpa only [← tensor_comp, LinearMap.comp_apply, prod_const, card_univ, Fintype.card_fin] using h

theorem corr_guard (hB : F.Rules B) (hp : Valid F s p)
    {T : Finset P.Dims} {l : P.Dims} (hl : First (F := F) T l)
    (j : P.Dims) (U : Finset P.Dims) (y : P.Rows → ℝ) :
    countNorm p (P.guard p j U (P.restore T (tensor (P.correct T) y))) ≤
      (B+2)^F.d * (27*B+48)^F.d * countNorm p (tensor (P.guardMag p T l) y) := by
  have hb : 0 ≤ B := by linarith [hB.large]
  refine (P.guard_restore hB hp hl j U _ (fixed_correct P T y)).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h := tensor_replace (F.W.pos hp.covers)
    (fun i => (P.guardMag p T l i).comp (P.correct T i)) (P.guardMag p T l)
    (fun _ => 27*B+48) (fun _ => by positivity) (P.correct_guard hB hp hl) y
  simpa only [← tensor_comp, LinearMap.comp_apply, prod_const, card_univ, Fintype.card_fin] using h

abbrev RawPair (J : Type) := (J → ℝ) × (J → ℝ)

def Rebuild (p w K : ℝ) (T : Finset P.Dims) (l : P.Dims) : Prop :=
  ∃ D : RawPair P.Rows →ₗ[ℝ] (P.Array → ℝ),
    (∀ x, D (w • P.face p T x, P.guard p l T x) = returnMap P T x) ∧
    (∀ y z U, w * countNorm p (P.face p U (D (y,z))) ≤ K * (countNorm p y + countNorm p z)) ∧
    (∀ y z j U, countNorm p (P.guard p j U (D (y,z))) ≤ K * (countNorm p y + countNorm p z)) ∧
    (T ≠ univ → ∀ y z, P.face p univ (D (y,z)) = 0)

theorem rebuild (hB : F.Rules B) (hp : Valid F s p)
    {T : Finset P.Dims} {l : P.Dims} (hl : First (F := F) T l)
    {w : ℝ} (hw : 0 < w) (hC : 0 ≤ C)
    (h : Pairing.Packed (w • tensor (P.mag p T)) (tensor (P.guardMag p T l)) p C) :
    Rebuild P p w (loss F B C) T l := by
  obtain ⟨D,hi,hu⟩ := h
  let L : RawPair P.Rows →ₗ[ℝ] (P.Rows → ℝ) :=
    D.comp (LinearMap.id.prodMap (P.selectGuard l))
  let V := (P.restore T).comp ((tensor (P.correct T)).comp L)
  have hb : 0 ≤ B := by linarith [hB.large]
  have hk : 0 ≤ faceLoss F B := by unfold faceLoss; positivity
  have bound (y z : P.Rows → ℝ) :
      w * countNorm p (tensor (P.mag p T) (L (y,z))) +
        countNorm p (tensor (P.guardMag p T l) (L (y,z))) ≤
      C * ((1 + (27*B+48)^F.d) * (countNorm p y + countNorm p z)) := by
    have hh := hu y (P.selectGuard l z)
    rw [LinearMap.smul_apply, countNorm_smul (F.W.pos hp.covers), Real.norm_of_nonneg hw.le] at hh
    refine hh.trans (mul_le_mul_of_nonneg_left ?_ hC)
    nlinarith only [P.selectGuard_bound hB hp l z, countNorm_nonneg p z,
      mul_nonneg (by positivity : 0 ≤ (27*B+48)^F.d) (countNorm_nonneg p y)]
  refine ⟨V, ?_, ?_, ?_, ?_⟩
  · intro x
    have hz : P.selectGuard l (P.guard p l T x) = tensor (P.guardMag p T l) (P.component T x) :=
      LinearMap.congr_fun (P.selectGuard_eq hl p) x
    change P.restore T (tensor (P.correct T) (D (w • P.face p T x,
      P.selectGuard l (P.guard p l T x)))) = _
    rw [hz, face_eq, LinearMap.comp_apply]
    have hx := hi (P.component T x)
    rw [LinearMap.smul_apply] at hx
    rw [hx, correct_component]
    rfl
  · intro y z U
    refine (mul_le_mul_of_nonneg_left (corr_face P hp T U (L (y,z))) hw.le).trans ?_
    have ht := (le_add_of_nonneg_right (countNorm_nonneg p _)).trans (bound y z)
    rw [mul_left_comm]
    have hh : (13:ℝ)^F.d ≤ faceLoss F B := le_add_of_nonneg_right (by positivity)
    exact (mul_le_mul hh ht (mul_nonneg hw.le (countNorm_nonneg _ _)) hk).trans_eq (by unfold loss; ring)
  · intro y z j U
    refine (corr_guard P hB hp hl j U (L (y,z))).trans ?_
    have ht := (le_add_of_nonneg_left (mul_nonneg hw.le (countNorm_nonneg p _))).trans (bound y z)
    have hh : (B+2)^F.d * (27*B+48)^F.d ≤ faceLoss F B := le_add_of_nonneg_left (by positivity)
    exact (mul_le_mul hh ht (countNorm_nonneg _ _) hk).trans_eq (by unfold loss; ring)
  · exact fun hT y z => face_vanish P hT p _ (fixed_correct P T (L (y,z)))

end Decode
end SCSUpdate.Lattice
