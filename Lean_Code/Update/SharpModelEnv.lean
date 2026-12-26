module

public import Lean_Code.Update.SharpModelGuardChannel

@[expose] public section

/-! Bounds on modulated envelopes of the one-variable readings. -/
noncomputable section
set_option autoImplicit false
open Matrix Finset
open scoped MatrixOrder Kronecker
namespace SCSUpdate.SharpModel
open Form SCSUpdate.Lattice SCSUpdate.SharpModel.Dyadic

theorem norm_sq_coords {N : ℕ} (x : Fin N → ℝ) :
    ‖(WithLp.toLp 2 x : Vec N)‖^2 = ∑ i, (x i)^2 := by
  simp [PiLp.norm_sq_eq_of_L2]

theorem haar_env {N m : ℕ} (hd : 2^m ∣ N) {q : ℝ} (hq : 0 ≤ q) :
    env (Read.haar N m hq) ≤ (∑ i ∈ range (m+1), q^i) • (1 : Form (Fin N)) := by
  refine le_of_eval (Matrix.nonneg_iff_posSemidef.mp (env_nonneg _)).1
    (isHermitian_one.smul (star_trivial _)) ?_
  intro x
  rw [eval_smul, eval_one, ← norm_sq_coords, sum_mul]
  change Read.form (Read.E (Read.haar N m hq)) x ≤ _
  rw [show Read.E (Read.haar N m hq) = fun i j =>
      ∑ l ∈ range (m+1), q^l * Read.matrix (if l < m then 2^(l+1) else 2^l) i j from
        funext fun _ => funext (Read.E_haar hq _)]
  rw [Read.form_sum _ _ (fun l => Read.matrix (if l < m then 2^(l+1) else 2^l))]
  refine sum_le_sum fun i hi => ?_
  let L := if i < m then 2^(i+1) else 2^i
  have hp : 0 < L := by unfold L; split <;> positivity
  have hw : L ∣ N := by
    have := mem_range.mp hi
    unfold L
    split <;> exact (pow_dvd_pow _ (by omega)).trans hd
  let A := averages 1 N (fun _ => L) (fun _ _ => hp) (fun _ _ => hw) (fun _ _ _ _ => dvd_refl _)
  rw [Read.form_matrix hp hw]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (A.contraction (Nat.lt_succ_self 0) _) 2) (pow_nonneg hq i)

namespace Config
variable {k n r Q : ℕ} [NeZero Q] (C : Config k n r Q)

def mx (Q k n : ℕ) (i : Pair k n) := Scalar.mask Q n i.2

theorem HaarD :
    Has (mx Q k n) C.D ((1-C.q)⁻¹ • (1 : Form (Pair k n))) := by
  have hsum : ∑ i ∈ range (C.m+1), C.q^i ≤ (1-C.q)⁻¹ :=
    ((hasSum_geometric_of_lt_one C.qpos.le C.qhi).summable.sum_le_tsum _
      (fun i _ => pow_nonneg C.qpos.le _)).trans_eq (hasSum_geometric_of_lt_one C.qpos.le C.qhi).tsum_eq
  have hh : Has (Scalar.mask Q n) C.D₀ ((1-C.q)⁻¹ • (1 : Form (Fin (2*n)))) := by
    refine ⟨_, rfl, ?_⟩
    have he := twistGram_le (Scalar.mask Q n) ((haar_env (dvd_of_eq C.sites.symm) C.qpos.le).trans
      (scalar_mono hsum nonneg_one))
    rwa [twistGram_scale, twistGram_one (σ := Scalar.mask Q n) (fun i => Scalar.χ_abs _)] at he
  have hh' := (Has.unit k (σ := fun _ => 1) (fun _ => abs_one)).tensor hh
  simpa only [one_mul, kronecker_smul, one_kronecker_one, mx, D] using! hh'


theorem HaarM₀ (hsm : (k:ℝ)/(2*n) ≤ (C.p - 1)/2) :
    Has (fun _ => 1) C.M₀ (1 : Form (Fin k)) := by
  have hp := C.ppos
  have hs : 0 ≤ C.σ := by unfold σ; positivity
  have he : C.σ * ∑ i ∈ range (C.d+1), C.p^i ≤ 1 := by
    have hu := geom_sum_mul C.p (C.d+1)
    have h₀ : 0 < C.p - 1 := sub_pos.mpr C.plo
    apply le_of_mul_le_mul_right _ h₀
    rw [mul_assoc, hu, pow_succ, one_mul]
    refine (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) hs).trans ?_
    rw [← mul_assoc, σ, div_mul_cancel₀ _ (by positivity)]
    nlinarith [C.phi]
  have h := haar_env (dvd_of_eq C.labels.symm) C.ppos.le
  have hu : Has (fun _ => 1) (main (Read.haar k C.d C.ppos.le))
      ((∑ i ∈ range (C.d+1), C.p^i) • (1 : Form (Fin k))) :=
    ⟨_, rfl, by rw [twistGram_const]; exact h⟩
  apply (hu.scale hs).mono
  rw [smul_smul]
  simpa only [one_smul] using scalar_mono he nonneg_one

omit [NeZero Q] in
theorem maskUnit : ∀ i, |Scalar.mask Q n i| = 1 := fun _ => Scalar.χ_abs _

omit [NeZero Q] in
theorem masked_bound (R : Readings (Fin (2*n))) {D : ℝ}
    (h : ∀ v : Vec (2*n), Read.form (Read.E R) v.ofLp ≤ D * ‖v‖^2) :
    Has (Scalar.mask Q n) (main R) (D • (1 : Form (Fin (2*n)))) := by
  refine ⟨R, rfl, ?_⟩
  have he : env R ≤ D • (1 : Form (Fin (2*n))) := by
    refine le_of_eval (Matrix.nonneg_iff_posSemidef.mp (env_nonneg R)).1
      (isHermitian_one.smul (star_trivial D)) ?_
    intro x
    rw [eval_smul, eval_one, ← norm_sq_coords]
    exact h (WithLp.toLp 2 x)
  have := twistGram_le (Scalar.mask Q n) he
  rwa [twistGram_scale, twistGram_one (maskUnit (Q := Q) (n := n))] at this


def Coarsest (A : ℕ) : Prop :=
  ∃ l : ℕ, A = 2^(l+1) ∧ (∀ i ∈ C.scales, i ≤ l) ∧ A ∣ 2*n

theorem coarse_bound {A : ℕ} (hA : C.Coarsest A) {E : Form (Fin (2*n))} {D : ℝ} (hd : 0 ≤ D)
    (hE : 0 ≤ E) (h : ∀ v : Vec (2*n), eval E v.ofLp ≤ D * ‖Dyadic.C A v‖^2) :
    twistGram (Scalar.mask Q n) E ≤ (D / C.T^2) • C.Z₀ := by
  obtain ⟨l,rfl,h,hdv⟩ := hA
  have ht := C.Tpos
  refine le_of_eval (twistGram_symm _ (Matrix.nonneg_iff_posSemidef.mp hE).1)
    ((Matrix.nonneg_iff_posSemidef.mp C.Z₀_nonneg).1.smul (star_trivial _)) ?_
  intro x
  rw [eval_smul, eval_Z₀, twistGram_eval]
  let v : Vec (2*n) := WithLp.toLp 2 x
  have hu := guards_coarse C.nonempty h hdv C.T v (χ := Scalar.mask Q n)
  have he := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ D / C.T^2)
  rw [← mul_assoc, div_mul_cancel₀ _ (by positivity)] at he
  exact (by assumption : ∀ v : Vec (2*n), eval E v.ofLp ≤ D * ‖Dyadic.C (2^(l+1)) v‖^2)
    (twist (Scalar.mask Q n) v) |>.trans he

theorem coef_unit (hs : C.P + C.U ≤ (2:ℝ) • (1 : Form (Pair k n))) :
    (2*(n:ℝ)) * C.a ^ 2 ≤ 2 := by
  let i : Fin k := ⟨0,C.hk⟩
  let x (j : Pair k n) : ℝ := if j.1 = i then 1 else 0
  have he := eval_mono ((le_add_of_nonneg_left C.P_nonneg).trans hs) x
  rw [C.eval_U, eval_smul, eval_one] at he
  have hh : C.μ (fun t => x (i,t))^2 ≤ 2 * ∑ j : Pair k n, (x j)^2 :=
    (Finset.single_le_sum (f := fun j : Fin k => C.μ (fun t => x (j,t))^2)
      (fun _ _ => sq_nonneg _) (mem_univ i)).trans he
  have hx : ∑ j : Pair k n, (x j)^2 = 2*(n:ℝ) := by
    change ∑ j : Fin k × Fin (2*n), (x j)^2 = _
    rw [Fintype.sum_prod_type]
    simp only [x, ite_pow, one_pow, zero_pow (by decide : (2:ℕ) ≠ 0), sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat, mul_ite, mul_one, mul_zero,
      sum_ite_eq', mem_univ, ite_true]
  rw [hx] at hh
  simp [μ, x] at hh
  have hn := C.hn
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 2*(n:ℝ))
  linarith

theorem mean_read {A : ℕ} (hA : C.Coarsest A)
    (hs : C.P + C.U ≤ (2:ℝ) • (1 : Form (Pair k n))) :
    Has (Scalar.mask Q n) C.U₀ ((2 / C.T^2) • C.Z₀) := by
  have hn := C.hn
  have hp : 0 < 2*n := by positivity
  let R := Read.block (2*n) (2*n) hp
  have hcoef := C.coef_unit hs
  have hA' : 0 < A := by obtain ⟨l,rfl,_⟩ := hA; positivity
  have hdiv : A ∣ 2*n := by obtain ⟨_,_,_,hd⟩ := hA; exact hd
  let S := Read.scale R (Real.sqrt_nonneg (2*(n:ℝ) * C.a^2))
  have hg (i j : Fin (2*n)) :
      2*(n:ℝ)*C.a^2 * Read.matrix (2*n) i j = C.a^2 := by
    rw [Read.matrix, Nat.div_eq_of_lt i.isLt, Nat.div_eq_of_lt j.isLt, ite_eq_left rfl,
      Nat.cast_mul, Nat.cast_ofNat]
    field_simp
  have he : env S = C.U₀ := by
    ext i j
    simp only [env, S, R, Matrix.of_apply, Read.E_scale, Read.E_block, U₀,
      Real.sq_sqrt (by positivity : 0 ≤ 2*(n:ℝ)*C.a^2)]
    exact hg _ _
  refine ⟨S, ?_, ?_⟩
  · ext i j
    simp only [main, S, R, Matrix.of_apply, Read.A_scale, Read.A_block, U₀,
      Real.sq_sqrt (by positivity : 0 ≤ 2*(n:ℝ)*C.a^2)]
    exact hg _ _
  · rw [he]
    apply C.coarse_bound hA (by norm_num) C.U₀_nonneg
    intro v
    have hu := Read.form_block (N := 2*n) hp (dvd_refl _) v.ofLp
    have hmain : main S = C.U₀ := by
      ext i j
      simp only [main, S, R, Matrix.of_apply, Read.A_scale, Read.A_block, U₀,
        Real.sq_sqrt (by positivity : 0 ≤ 2*(n:ℝ)*C.a^2)]
      exact hg _ _
    have ht : C.U₀ = (2 * (n:ℝ) * C.a^2) • main R := by
      rw [← hmain]
      ext i j
      simp only [main, S, Matrix.of_apply, Read.A_scale, Matrix.smul_apply, smul_eq_mul, Real.sq_sqrt (by positivity : 0 ≤ 2*(n:ℝ)*C.a^2)]
    rw [ht, eval_smul]
    have hr : eval (main R) v.ofLp = ‖Dyadic.C (2*n) v‖^2 := hu
    rw [hr]
    let B := averages 1 (2*n) (fun _ => 2*n) (fun _ _ => hp) (fun _ _ => dvd_refl _)
      (fun _ _ _ _ => dvd_refl _)
    have hcontract : ‖Dyadic.C (2*n) (Dyadic.C A v)‖ ≤ ‖Dyadic.C A v‖ :=
      B.contraction (Nat.lt_succ_self 0) _
    rw [C_coarse hA' hdiv hdiv] at hcontract
    gcongr


omit [NeZero Q] in
theorem expand_site {G Z : Form (Fin (2*n))} {t : ℝ}
    (h : Has (Scalar.mask Q n) G (t • Z)) (k : ℕ) :
    Has (mx Q k n) ((1 : Form (Fin k)) ⊗ₖ G) (t • ((1 : Form (Fin k)) ⊗ₖ Z)) := by
  have hh := (Has.unit k (σ := fun _ => 1) (fun _ => abs_one)).tensor h
  simpa only [one_mul, kronecker_smul] using! hh

theorem mean_pair {A : ℕ} (hA : C.Coarsest A)
    (hs : C.P + C.U ≤ (2:ℝ) • (1 : Form (Pair k n))) :
    Has (mx Q k n) C.U ((2 / C.T^2) • C.Z) :=
  expand_site (C.mean_read hA hs) _

theorem M_pair {A : ℕ} (hA : C.Coarsest A)
    (hs : C.P + C.U ≤ (2:ℝ) • (1 : Form (Pair k n)))
    (hsm : (k:ℝ)/(2*n) ≤ (C.p - 1)/2) :
    Has (mx Q k n) C.M ((2 / C.T^2) • C.Z) := by
  have hh := (C.HaarM₀ hsm).tensor (C.mean_read hA hs)
  simpa only [one_mul, kronecker_smul] using! hh

theorem M_pair_unit (hs : C.P + C.U ≤ (2:ℝ) • (1 : Form (Pair k n)))
    (hsm : (k:ℝ)/(2*n) ≤ (C.p - 1)/2) :
    Has (mx Q k n) C.M ((2:ℝ) • (1 : Form (Pair k n))) := by
  have hn := C.hn
  have hp : 0 < 2*n := by positivity
  let R := Read.block (2*n) (2*n) hp
  have hcoef := C.coef_unit hs
  have hg (i j : Fin (2*n)) :
      2*(n:ℝ)*C.a^2 * Read.matrix (2*n) i j = C.a^2 := by
    rw [Read.matrix, Nat.div_eq_of_lt i.isLt, Nat.div_eq_of_lt j.isLt, ite_eq_left rfl,
      Nat.cast_mul, Nat.cast_ofNat]
    field_simp
  have hw : Has (Scalar.mask Q n) (main R) ((1:ℝ) • (1 : Form (Fin (2*n)))) := by
    apply masked_bound
    intro v
    rw [show Read.E R = Read.matrix (2*n) from funext fun _ => funext (Read.E_block hp _),
      Read.form_matrix hp (dvd_refl _), one_mul]
    let B := averages 1 (2*n) (fun _ => 2*n) (fun _ _ => hp) (fun _ _ => dvd_refl _)
      (fun _ _ _ _ => dvd_refl _)
    exact pow_le_pow_left₀ (norm_nonneg _) (B.contraction (Nat.lt_succ_self 0) v) _
  have hs' := hw.scale (by positivity : 0 ≤ 2*(n:ℝ)*C.a^2)
  have he : (2*(n:ℝ)*C.a^2) • main R = C.U₀ := by
    ext i j
    simp only [main, R, Matrix.of_apply, Read.A_block, U₀, Matrix.smul_apply, smul_eq_mul]
    exact hg _ _
  rw [he, one_smul] at hs'
  have hu := (C.HaarM₀ hsm).tensor (hs'.mono (scalar_mono hcoef nonneg_one))
  simpa only [one_mul, kronecker_smul, one_kronecker_one] using! hu

end Config
end SCSUpdate.SharpModel
