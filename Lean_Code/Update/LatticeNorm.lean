module

public import Lean_Code.Update.LatticeCompare
public import Lean_Code.Update.LatticeSingle

@[expose] public section

/-!
# The scalar constraint and the norm on the coefficient arrays
-/

noncomputable section
namespace SCSUpdate.Lattice
open Finset Density

namespace Penalty
variable {r : ℕ} (σ : Fin r → ℝ) (H p : ℝ)

def direction (i : Fin r) : ℝ := (r:ℝ) ^ (-(1/p)) * σ i

def dual : (Fin r → ℝ) →ₗ[ℝ] ℝ where
  toFun x := (r:ℝ) ^ (p⁻¹-1) * ∑ i, σ i * x i
  map_add' x y := by simp [mul_add, sum_add_distrib]
  map_smul' t x := by simp [mul_sum, mul_left_comm]

def along : Op (Fin r) (Fin r) where
  toFun x i := σ i * ((r:ℝ)⁻¹ * ∑ l, σ l * x l)
  map_add' x y := by funext i; simp [mul_add, sum_add_distrib]
  map_smul' t x := by funext i; simp [mul_sum, mul_left_comm]

def perp : Op (Fin r) (Fin r) := LinearMap.id - along σ

def penalty : Op (Fin r) (Fin r) := H • perp σ

variable [NeZero r]

lemma along_dual (x : Fin r → ℝ) :
    along σ x = dual σ p x • direction σ p := by
  have hr : (0:ℝ) < r := by exact_mod_cast NeZero.pos r
  funext i
  change _ * (_ * _) = ((r:ℝ)^(p⁻¹-1) * _) * ((r:ℝ)^(-(1/p)) * σ i)
  rw [Real.rpow_neg hr.le, one_div, Real.rpow_sub_one hr.ne']
  have hu := (Real.rpow_pos_of_pos hr p⁻¹).ne'
  field_simp

lemma perp_idem (hs : ∀ i, |σ i| = 1) (x : Fin r → ℝ) :
    perp σ (perp σ x) = perp σ x := by
  have hr : (r:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne r
  have hsq (i) : σ i * σ i = 1 := by rw [← sq, ← sq_abs, hs, one_pow]
  have hid : along σ (along σ x) = along σ x := by
    funext j
    simp only [along, LinearMap.coe_mk, AddHom.coe_mk, ← mul_assoc, hsq, one_mul,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  simp [perp, hid]

lemma dual_direction (hs : ∀ i, |σ i| = 1) :
    dual σ p (direction σ p) = 1 := by
  have hr : (0:ℝ) < r := by exact_mod_cast NeZero.pos r
  have hs' (i) : σ i * direction σ p i = (r:ℝ)^(-(1/p)) := by
    rw [direction, mul_left_comm, ← sq, ← sq_abs, hs, one_pow, mul_one]
  change (r:ℝ) ^ (p⁻¹ - 1) * (∑ i, σ i * direction σ p i) = _
  simp only [hs', sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [one_div, Real.rpow_neg hr.le, Real.rpow_sub_one hr.ne']
  have hu := (Real.rpow_pos_of_pos hr p⁻¹).ne'
  field_simp

lemma direction_norm (hs : ∀ i, |σ i| = 1) (hp : 0 < p) :
    countNorm p (direction σ p) = 1 := by
  have hr : (0:ℝ) < r := by exact_mod_cast NeZero.pos r
  have he : countNorm p σ = (r:ℝ)^p⁻¹ := by simp [countNorm, hs]
  change countNorm p ((r:ℝ)^(-(1/p)) • σ) = _
  rw [countNorm_smul hp, Real.norm_of_nonneg (by positivity), he,
    ← Real.rpow_add hr, one_div, neg_add_cancel, Real.rpow_zero]

lemma dual_bound (hs : ∀ i, |σ i| = 1) (hp : 1 < p) (x : Fin r → ℝ) :
    |dual σ p x| ≤ countNorm p x := by
  have hr : (0:ℝ) < r := by exact_mod_cast NeZero.pos r
  have hpq := Real.HolderConjugate.conjExponent hp
  have he := abs_sum_le_countNorm hpq (fun i => σ i * x i)
  have he' : countNorm p (fun i => σ i * x i) = countNorm p x := by
    simp [countNorm, hs]
  rw [he', Fintype.card_fin] at he
  change |(r:ℝ) ^ (p⁻¹-1) * _| ≤ _
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (r:ℝ) ^ (p⁻¹-1))]
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq ?_
  rw [← mul_assoc, ← Real.rpow_add hr, show p⁻¹ - 1 + (Real.conjExponent p)⁻¹ = 0 by
    linarith [hpq.inv_add_inv_eq_one], Real.rpow_zero, one_mul]

lemma penalty_direction (hs : ∀ i, |σ i| = 1) (p : ℝ) :
    penalty σ H (direction σ p) = 0 := by
  rw [penalty, LinearMap.smul_apply, perp, LinearMap.sub_apply, LinearMap.id_apply,
    along_dual σ p, dual_direction σ p hs, one_smul, sub_self, smul_zero]

lemma along_bound (hs : ∀ i, |σ i| = 1) (hp : 1 < p) (x : Fin r → ℝ) :
    countNorm p (along σ x) ≤ countNorm p x := by
  rw [along_dual σ p, countNorm_smul (zero_lt_one.trans hp),
    direction_norm _ _ hs (zero_lt_one.trans hp), mul_one, Real.norm_eq_abs]
  exact dual_bound _ _ hs hp _

lemma perp_bound (hs : ∀ i, |σ i| = 1) (hp : 1 < p) (x : Fin r → ℝ) :
    countNorm p (perp σ x) ≤ 2 * countNorm p x := by
  rw [perp, LinearMap.sub_apply, LinearMap.id_apply, two_mul]
  exact (countNorm_sub_le hp.le _ _).trans (add_le_add_right (along_bound _ _ hs hp _) _)

lemma penalty_bound (hs : ∀ i, |σ i| = 1) (hp : 1 < p) (hH : 0 ≤ H) (x : Fin r → ℝ) :
    countNorm p (penalty σ H x) ≤ 2 * H * countNorm p x := by
  rw [penalty, LinearMap.smul_apply, countNorm_smul (zero_lt_one.trans hp),
    Real.norm_of_nonneg hH, mul_comm 2 H, mul_assoc]
  exact mul_le_mul_of_nonneg_left (perp_bound _ _ hs hp _) hH

end Penalty

inductive Row (d : ℕ) where
  | face (T : Finset (Fin d))
  | guard (l : Fin d) (U : Finset (Fin d))
  | penalty
  deriving DecidableEq

instance (d : ℕ) : Nonempty (Row d) := ⟨.penalty⟩

def rowEquiv (d : ℕ) : Row d ≃ (Finset (Fin d) ⊕ Fin d × Finset (Fin d)) ⊕ Unit where
  toFun
    | .face T => .inl (.inl T)
    | .guard l U => .inl (.inr (l,U))
    | .penalty => .inr ()
  invFun
    | .inl (.inl T) => .face T
    | .inl (.inr (l,U)) => .guard l U
    | .inr _ => .penalty
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with (a|⟨b,c⟩)|⟨⟩ <;> rfl

instance (d : ℕ) : Fintype (Row d) := Fintype.ofEquiv _ (rowEquiv d).symm

namespace Setup
variable {F : Scale} {s ε p H : ℝ} (P : Setup F s ε) {r : ℕ}

abbrev Input (r : ℕ) := P.Array × Fin r
abbrev Output (r : ℕ) := P.Rows × Fin r

def channelRow (σ : Fin r → ℝ) (p H : ℝ) : Row F.d → Op (P.Input r) (P.Output r)
  | .face T => left (P.face p T) _
  | .guard j T => left (P.guard p j T) _
  | .penalty => pair (P.face p univ) (Penalty.penalty σ H)

/-- The finite maximum is convenient for recording constants. -/
def W (σ : Fin r → ℝ) (p H : ℝ) (x : P.Input r → ℝ) : ℝ :=
  univ.sup' univ_nonempty (fun row => countNorm p (P.channelRow σ p H row x))

lemma W_le {σ : Fin r → ℝ} {x : P.Input r → ℝ} {C : ℝ} :
    P.W σ p H x ≤ C ↔ ∀ row, countNorm p (P.channelRow σ p H row x) ≤ C := by
  simp [W, sup'_le_iff]

lemma W_ge (σ : Fin r → ℝ) (p H : ℝ) (x : P.Input r → ℝ) (row : Row F.d) :
    countNorm p (P.channelRow σ p H row x) ≤ P.W σ p H x :=
  (P.W_le.mp le_rfl) row

lemma W_nonneg (σ : Fin r → ℝ) (p H : ℝ) (x : P.Input r → ℝ) :
    0 ≤ P.W σ p H x := (countNorm_nonneg _ _).trans (P.W_ge σ p H x .penalty)

lemma face_le (σ : Fin r → ℝ) (p H : ℝ) (x : P.Input r → ℝ) (T : Finset P.Dims) :
    countNorm p (left (P.face p T) (Fin r) x) ≤ P.W σ p H x := P.W_ge σ p H x (.face T)

lemma guard_le (σ : Fin r → ℝ) (p H : ℝ) (x : P.Input r → ℝ) (j : P.Dims) (T : Finset P.Dims) :
    countNorm p (left (P.guard p j T) (Fin r) x) ≤ P.W σ p H x :=
  P.W_ge σ p H x (.guard j T)

lemma penalty_le (σ : Fin r → ℝ) (p H : ℝ) (x : P.Input r → ℝ) :
    countNorm p (pair (P.face p univ) (Penalty.penalty σ H) x) ≤ P.W σ p H x :=
  P.W_ge σ p H x .penalty

lemma W_add (hp : 1 ≤ p) (σ : Fin r → ℝ) (H : ℝ) (x y : P.Input r → ℝ) :
    P.W σ p H (x+y) ≤ P.W σ p H x + P.W σ p H y := by
  apply P.W_le.mpr
  intro i
  rw [map_add]
  exact (countNorm_add_le hp _ _).trans (add_le_add (P.W_ge _ _ _ _ _) (P.W_ge _ _ _ _ _))

lemma W_sum {I : Type} (hp : 1 ≤ p) (σ : Fin r → ℝ) (H : ℝ) (t : Finset I)
    (x : I → P.Input r → ℝ) :
    P.W σ p H (∑ i ∈ t, x i) ≤ ∑ i ∈ t, P.W σ p H (x i) := by
  apply P.W_le.mpr
  intro j
  rw [map_sum]
  exact (countNorm_sum_le hp _ _).trans (sum_le_sum fun i _ => P.W_ge _ _ _ _ _)

lemma left_decompose (x : P.Input r → ℝ) :
    ∑ T, left (P.restore T) (Fin r) (left (P.component T) (Fin r) x) = x := by
  funext z
  rw [Finset.sum_apply]
  have he := congrFun (P.decompose (fun i => x (i,z.2))) z.1
  rw [Finset.sum_apply] at he
  exact he

lemma mag_read (p : ℝ) {σ : Fin r → ℝ} (H : ℝ)
    (T : Finset P.Dims) (x : P.Input r → ℝ) :
    countNorm p (left (tensor (P.mag p T)) (Fin r) (left (P.component T) (Fin r) x)) ≤
      P.W σ p H x := by
  have he := P.face_le σ p H x T
  rw [face_eq] at he
  exact he

lemma guard_read {B : ℝ} (hB : F.Rules B) (hp : Valid F s p) {σ : Fin r → ℝ} (H : ℝ)
    {T : Finset P.Dims} {l : P.Dims} (hl : First (F := F) T l) (x : P.Input r → ℝ) :
    countNorm p (left (tensor (P.guardMag p T l)) (Fin r) (left (P.component T) (Fin r) x)) ≤
      (27*B+48)^F.d * P.W σ p H x := by
  have hc : 0 ≤ (27*B+48)^F.d := pow_nonneg (by linarith [hB.large]) _
  have he : left (tensor (P.guardMag p T l)) (Fin r) (left (P.component T) (Fin r) x) =
      left (P.selectGuard l) (Fin r) (left (P.guard p l T) (Fin r) x) := by
    funext j
    exact congrFun (LinearMap.congr_fun (P.selectGuard_eq hl p).symm (fun i => x (i,j.2))) j.1
  rw [he]
  exact (left_bound (F.W.pos hp.covers) hc _ (P.selectGuard_bound hB hp l) _).trans
    (mul_le_mul_of_nonneg_left (P.guard_le σ p H x l T) hc)

end Setup
end SCSUpdate.Lattice
