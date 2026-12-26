module

public import Lean_Code.Update.LatticeWords
public import Lean_Code.Update.LatticeAxisInverse

@[expose] public section

/-! # Bounds for the elementary measurements and embeddings -/

noncomputable section
namespace SCSUpdate.Lattice
open Finset Sites ShowcaseProofs.D

namespace Scale

/-- A common constant chosen before the dimensions of the finite model. -/
structure Rules (F : Scale) (B : ℝ) : Prop where
  large : 100 ≤ B
  point : ∀ {N : ℕ} [NeZero N] {p : ℝ}, F.W.covers p →
    ∀ x : ZMod N → ℝ, ∀ i, |x i| ≤ B * countNorm p (diff N F.α x)
  dcut : ∀ {N : ℕ} [NeZero N] {p : ℝ}, F.W.covers p →
    ∀ {I : Finset (ZMod N)}, Cut I → ∀ x,
      countNorm p (diff N F.α (mask I x)) ≤ B * countNorm p (diff N F.α x)
  unit : ∀ {k : ℕ} [NeZero k] {p : ℝ}, F.W.covers p →
    ∀ i : ZMod k, countNorm p (label k F.ν (Pi.single i 1)) ≤ B
  mcut : ∀ {k : ℕ} [NeZero k] {p : ℝ}, F.W.covers p →
    ∀ {I : Finset (ZMod k)}, Cut I → ∀ x,
      countNorm p (label k F.ν (mask I x)) ≤ B * countNorm p (label k F.ν x)

lemma exists_rules (F : Scale) : ∃ B, F.Rules B := by
  obtain ⟨A,hA,hD⟩ := uniform_difference F.W F.ha F.ha'
  obtain ⟨B,hB,hM⟩ := uniform_label F.W F.hv F.hv'
  refine ⟨100 + A + B, ?_⟩
  constructor
  · linarith
  · intro N _ p hp x i
    exact ((hD hp x).1 i).trans (mul_le_mul_of_nonneg_right (by linarith) (countNorm_nonneg _ _))
  · intro N _ p hp I hI x
    exact ((hD hp x).2 hI).trans (mul_le_mul_of_nonneg_right (by linarith) (countNorm_nonneg _ _))
  · intro k _ p hp i
    exact ((hM hp).1 i).trans (by linarith)
  · intro k _ p hp I hI x
    exact ((hM hp).2 hI x).trans (mul_le_mul_of_nonneg_right (by linarith) (countNorm_nonneg _ _))

lemma alpha_lt (F : Scale) {p : ℝ} (hp : F.W.covers p) : F.α < 1 / p := by
  rw [one_div]
  exact F.ha'.trans_le (inv_anti₀ (F.W.pos hp) (F.W.upper_gt hp).le)

lemma alpha_lt_one (F : Scale) : F.α < 1 :=
  F.ha'.trans (inv_lt_one_of_one_lt₀ (F.W.lower.trans F.W.order))

lemma nu_lt_one (F : Scale) : F.ν < 1 :=
  F.hv'.trans (sub_lt_self _ (inv_pos.mpr (zero_lt_one.trans F.W.lower)))

end Scale

namespace Setup
variable {F : Scale} {s ε p : ℝ} (P : Setup F s ε)

lemma pscale_pos (p : ℝ) : 0 < Scale.P P.n P.a p := by
  have hn : (0 : ℝ) < size P.n P.a := by exact_mod_cast NeZero.pos _
  exact Real.rpow_pos_of_pos hn _

lemma tscale_pos (p : ℝ) : 0 < F.T P.k p := by
  have hk := P.k_one
  have hρ := sub_pos.mpr (cycleDamping_lt_one P.k)
  unfold Scale.T
  positivity

lemma tscale_one (hp : Valid F s p) : 1 ≤ F.T P.k p :=
  (P.bounds.E_one p hp.covers).trans (P.bounds.E_le p hp.covers)

lemma tscale_le (hp : Valid F s p) : F.T P.k p ≤ Scale.P P.n P.a p := by
  have h := (div_le_iff₀ (P.pscale_pos p)).mp (P.bounds.penalty p hp.covers)
  exact (le_self_pow₀ (P.tscale_one hp) F.hd.ne').trans
    (h.trans (mul_le_of_le_one_left (P.pscale_pos p).le (P.small.trans (by norm_num))))

lemma M_sum (p : ℝ) (x : P.K → ℝ) :
    ∑ i, P.M p x i = (P.k : ℝ) ^ (1-p⁻¹) * ∑ i, x i := by
  have hn := sub_pos.mpr (cycleDamping_lt_one P.k)
  simp only [M, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, ← mul_sum]
  rw [sum_label F.hv F.nu_lt_one, Scale.T, mul_assoc,
    ← mul_assoc ((1-cycleDamping P.k) ^ F.ν), ← Real.rpow_add hn, add_neg_cancel, Real.rpow_zero,
    one_mul]

lemma M_one (p : ℝ) :
    P.M p (fun _ => 1) = (P.k:ℝ) ^ (1-p⁻¹) • (fun _ => 1) := by
  have hn := sub_pos.mpr (cycleDamping_lt_one P.k)
  rw [M, LinearMap.smul_apply, label_one F.hv F.nu_lt_one, smul_smul, Scale.T,
    mul_assoc, ← Real.rpow_add hn, add_neg_cancel, Real.rpow_zero, mul_one]

lemma M_read (hp : Valid F s p) (x : P.K → ℝ) :
    |∑ i, x i| ≤ countNorm p (P.M p x) := by
  have h := Real.HolderConjugate.conjExponent (F.W.one_lt hp.covers)
  have he := abs_sum_le_countNorm h (P.M p x)
  rw [P.M_sum, abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _), ZMod.card,
    show (Real.conjExponent p)⁻¹ = 1-p⁻¹ by linarith [h.inv_add_inv_eq_one]] at he
  exact le_of_mul_le_mul_left he (Real.rpow_pos_of_pos (zero_lt_one.trans_le P.k_one) _)

lemma M_lower (hp : Valid F s p) (x : P.K → ℝ) :
    F.T P.k p * countNorm p x ≤ 2 * countNorm p (P.M p x) := by
  rw [M, LinearMap.smul_apply, countNorm_smul (F.W.pos hp.covers),
    Real.norm_of_nonneg (P.tscale_pos p).le, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (label_lower (F.W.one_lt hp.covers) F.hv F.nu_lt_one x)
    (P.tscale_pos p).le

lemma pad_norm (hp : 0 < p) (x : P.K → ℝ) :
    countNorm p (P.pad x) = countNorm p x := push_norm hp P.axis_inj x

lemma unpad_norm (hp : 0 < p) (x : P.Grid → ℝ) :
    countNorm p (P.unpad x) ≤ countNorm p x := pull_norm hp P.axis_inj x

lemma unpad_pad (x : P.K → ℝ) : P.unpad (P.pad x) = x := funext (push_apply P.axis_inj x)

lemma extend_norm (hp : 0 < p) (x : P.Col → ℝ) :
    countNorm p (P.extendSites x) = countNorm p x := by
  rw [countNorm_prod hp, countNorm_prod hp x]
  exact congrArg (countNorm (ι := P.K) (E := ℝ) p) (funext fun i =>
    put_norm hp (fun t => x (i,t)))

lemma restrict_norm (hp : 0 < p) (x : P.Grid → ℝ) :
    countNorm p (P.restrictSites x) ≤ countNorm p x :=
  (right_bound hp zero_le_one get (fun y => (get_norm hp y).trans_eq (one_mul _).symm)
    x).trans_eq (one_mul _)

lemma restrict_extend (x : P.Col → ℝ) : P.restrictSites (P.extendSites x) = x :=
  funext fun i => congrFun (get_put (fun t => x (i.1,t))) i.2

lemma R_add (x : P.Col → ℝ) : P.R x + P.fill (P.μ x) = x :=
  funext fun i => congrFun (rest_add_mean (fun t => x (i.1,t))) i.2

lemma μ_fill (x : P.K → ℝ) : P.μ (P.fill x) = x := by
  funext j
  change mean (x j • (profile (n:=P.n) (a:=P.a))) = x j
  rw [map_smul, mean_profile, smul_eq_mul, mul_one]

lemma μ_R (x : P.Col → ℝ) : P.μ (P.R x) = 0 :=
  funext fun i => mean_rest (fun t => x (i,t))

lemma R_fill (x : P.K → ℝ) : P.R (P.fill x) = 0 := by
  have he := P.R_add (P.fill x)
  rw [μ_fill, add_eq_right] at he
  exact he

lemma R_R (x : P.Col → ℝ) : P.R (P.R x) = P.R x := by
  have he := P.R_add (P.R x)
  rw [μ_R, map_zero, add_zero] at he
  exact he

lemma R_bound (hp : Valid F s p) (x : P.Col → ℝ) :
    countNorm p (P.R x) ≤ 13 * countNorm p x :=
  right_bound (F.W.pos hp.covers) (by norm_num) _ (rest_bound (F.W.one_lt hp.covers)) x

lemma D_bound (hp : Valid F s p) (x : P.Col → ℝ) :
    countNorm p (P.D x) ≤ 2 * countNorm p x := by
  have hp0 := F.W.pos hp.covers
  refine right_bound hp0 (by norm_num) _ ?_ x
  intro v
  exact (diff_bound (F.W.one_lt hp.covers).le F.ha F.alpha_lt_one (put v)).trans_eq
    (congrArg (2 * ·) (put_norm hp0 v))

lemma scaled_bound (hp : Valid F s p) (x : P.Col → ℝ) :
    countNorm p (P.scaled p x) ≤ 12 * countNorm p x := by
  have hp0 := F.W.pos hp.covers
  rw [countNorm_prod hp0 x, ← Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 12),
    ← countNorm_smul hp0]
  apply countNorm_mono hp0
  intro j
  change ‖Scale.P P.n P.a p * mean (fun t => x (j,t))‖ ≤ ‖(12:ℝ) * countNorm p (fun t => x (j,t))‖
  rw [norm_mul, Real.norm_of_nonneg (P.pscale_pos p).le, Real.norm_eq_abs,
    Real.norm_of_nonneg (mul_nonneg (by norm_num) (countNorm_nonneg _ _))]
  exact mean_bound (F.W.one_lt hp.covers) _

lemma D_fill {B : ℝ} (hB : F.Rules B) (hp : Valid F s p) (x : P.K → ℝ) :
    countNorm p (P.D (P.fill x)) ≤ (B+2) * F.T P.k p * countNorm p x := by
  have hp0 := F.W.pos hp.covers
  have hb : 0 ≤ B := by linarith [hB.large]
  have he : P.D (P.fill x) = fun z =>
      x z.1 * diff (size P.n P.a) F.α (put (profile (n:=P.n) (a:=P.a))) z.2 := by
    funext z
    change diff _ _ (put (x z.1 • profile)) z.2 = _
    rw [map_smul, map_smul]
    rfl
  rw [he, countNorm_pure p x _, mul_comm]
  exact mul_le_mul_of_nonneg_right
    ((profile_diff_bound (F.W.one_lt hp.covers) F.ha (F.alpha_lt hp.covers) hb
        (fun {_} hI => hB.dcut hp.covers hI)).trans
      (mul_le_mul_of_nonneg_left (P.bounds.E_le p hp.covers) (by positivity)))
    (countNorm_nonneg _ _)

lemma μ_D (hp : Valid F s p) (x : P.Col → ℝ) :
    countNorm p (P.μ x) ≤ 24 * countNorm p (P.D x) := by
  have hp0 := F.W.pos hp.covers
  rw [countNorm_prod hp0 (P.D x), ← Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 24),
    ← countNorm_smul hp0]
  apply countNorm_mono hp0
  intro i
  rw [Pi.smul_apply, smul_eq_mul, Real.norm_of_nonneg
    (mul_nonneg (by norm_num) (countNorm_nonneg _ _)), Real.norm_eq_abs]
  have he := mean_get_diff (F.W.one_lt hp.covers) F.ha F.alpha_lt_one
    (put (fun t => x (i,t)))
  rw [get_put] at he
  exact (le_mul_of_one_le_left (abs_nonneg _) (P.bounds.E_one p hp.covers)).trans he

end Setup
end SCSUpdate.Lattice
