module

public import Lean_Code.Update.LatticeMeasureSharpSites
public import Lean_Code.Update.SharpGramSum
public import Lean_Code.Update.SharpChannel
public import Lean_Code.Update.SharpScalarSample

@[expose] public section

/-! Aggregate the profile-annihilating readings at the selected coarse scales.
The readings at scale one provide the full-space comparison. -/
noncomputable section
namespace SCSUpdate.SharpModel.Scalar
open SCSUpdate.Lattice
open SCSUpdate.SharpModel.Dyadic
open SCSUpdate.SharpModel.Cycle (punctured)
open Finset
open scoped InnerProductSpace

structure Captures {N : ℕ} (u : Vec N) (A : ℕ) (γ : ℝ) (target : Vec N → ℝ)
    (R : Readings (Fin N)) : Prop where
  kill : Read.form (Read.A R) u.ofLp = 0
  cost : R.cost 2 ^ 2 ≤ 1/(A:ℝ)
  upper : ∀ x : Vec N, Read.form (Read.A R) x.ofLp ≤ 3 * ‖x‖^2
  upperEnv : ∀ x : Vec N, Read.form (Read.E R) x.ofLp ≤ 3 * ‖x‖^2
  coarse : ∀ x : Vec N, Read.form (Read.E R) x.ofLp ≤ 3 * ‖C A x‖^2
  estimate : ∀ x : Vec N, (∑ i, x i) = 0 →
    |Read.form (Read.A R) x.ofLp - target x| ≤ γ * ‖x‖^2

variable {Q n a w s A L : ℕ} [NeZero Q] {b : Arr Q} {γ : ℝ}

private theorem coarse_contract {N : ℕ} (hL : 0 < L) (hd : L ∣ N) (x : Vec N) :
    ‖C L x‖^2 ≤ ‖x‖^2 := by
  let G := averages 1 N (fun _ => L) (fun _ _ => hL) (fun _ _ => hd)
    (fun _ _ _ _ => dvd_refl _)
  exact pow_le_pow_left₀ (norm_nonneg _) (G.contraction (Nat.lt_succ_self 0) x) _

private theorem coarse_decrease {N : ℕ} (hA : 0 < A) (hL : 0 < L) (hd : L ∣ N) (ha : A ∣ L)
    (x : Vec N) : ‖C L x‖^2 ≤ ‖C A x‖^2 := by
  have hh := coarse_contract hL hd (C A x)
  rwa [C_coarse hA (ha.trans hd) ha] at hh


private theorem capture_at (hb : ProfileBounds Q n a w b) (hQ : 2*n < Q)
    (hA : 0 < A) (hL : 0 < L) (hd : L ∣ n) (ha : A ∣ L)
    (hsize : 16*(2*a*w+L) ≤ 2*n)
    (hγ : 40*(2*(a:ℝ)*w+L)/(2*n) ≤ γ) :
    ∃ R : Readings (Fin (2*n)),
      Captures (sample n b) A γ (fun x => ‖C L x‖^2) R := by
  let f (i : Fin (2*n)) := b (punctured Q n i)
  have hmid (i : Fin (2*n)) (hi : 2*a*w ≤ i.val) (hj : i.val + 2*a*w < 2*n) :
      f i = 1 := by
    apply hb.inner
    rw [Cycle.punctured_valMin hQ]
    rw [Nat.mul_assoc] at hi hj
    split <;> omega
  have hd' : L ∣ 2*n := dvd_mul_of_dvd_right hd _
  have hev : 2 ∣ 2*n/L := by
    obtain ⟨k,hk⟩ := hd
    rw [hk,mul_comm L,← Nat.mul_assoc,Nat.mul_div_cancel _ hL]
    exact dvd_mul_right _ _
  obtain ⟨R,hR⟩ := Triples.exists_readings f (fun _ => hb.good _) hmid hL hd' hev hsize
  refine ⟨R,?_,?_,?_,?_,?_,?_⟩
  · have hh : (fun i => (sample n b i : ℂ)) =
        (((Real.sqrt (2*(n:ℝ)))⁻¹:ℝ) : ℂ) • (fun i => (f i:ℂ)) := by
      funext i
      rw [Pi.smul_apply,smul_eq_mul,sample_apply,Complex.ofReal_mul]
    rw [Read.form_A,hh,map_smul,hR.kill,smul_zero]
    simp
  · have he := pow_le_pow_left₀ (R.cost_nonneg 2) hR.cost 2
    rw [div_pow,one_pow,Real.sq_sqrt (by positivity)] at he
    exact he.trans (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.le_of_dvd hL ha))
  · intro x
    rw [Read.form_A]
    exact (hR.upper x).trans (mul_le_mul_of_nonneg_left (coarse_contract hL hd' x) (by norm_num))
  · intro x
    rw [Read.form_E]
    exact (hR.upperEnv x).trans (mul_le_mul_of_nonneg_left (coarse_contract hL hd' x) (by norm_num))
  · intro x
    rw [Read.form_E]
    exact (hR.upperEnv x).trans
      (mul_le_mul_of_nonneg_left (coarse_decrease hA hL hd' ha x) (by norm_num))
  · intro x hx
    rw [Read.form_A]
    apply (hR.estimate x hx).trans
    have hγ' : 0 ≤ γ := (by positivity : 0 ≤ 40*(2*(a:ℝ)*w+L)/(2*n)).trans hγ
    apply mul_le_mul _ (coarse_contract hL hd' x) (sq_nonneg _) hγ'
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using hγ

private def weighted {N s : ℕ} (R : Fin s → Readings (Fin N)) :=
  Read.stack fun k => Read.scale (R k) (Real.sqrt_nonneg (theta s k.val))

private theorem weighted_A {N : ℕ} (R : Fin s → Readings (Fin N)) (x : Vec N) :
    Read.form (Read.A (weighted R)) x.ofLp =
      ∑ i : Fin s, theta s i.val * Read.form (Read.A (R i)) x.ofLp := by
  rw [← Read.form_sum univ (fun i : Fin s => theta s i.val) (fun i => Read.A (R i))]
  have hh (i : Fin s) : Real.sqrt (theta s i.val) ^ 2 = theta s i.val :=
    Real.sq_sqrt (theta_nonneg i.isLt)
  apply congrArg (fun M => Read.form M x.ofLp)
  ext i j
  simp only [weighted,Read.A_stack,Read.A_scale,hh]

private theorem weighted_E {N : ℕ} (R : Fin s → Readings (Fin N)) (x : Vec N) :
    Read.form (Read.E (weighted R)) x.ofLp =
      ∑ i : Fin s, theta s i.val * Read.form (Read.E (R i)) x.ofLp := by
  rw [← Read.form_sum univ (fun i : Fin s => theta s i.val) (fun i => Read.E (R i))]
  have hh (i : Fin s) : Real.sqrt (theta s i.val) ^ 2 = theta s i.val :=
    Real.sq_sqrt (theta_nonneg i.isLt)
  apply congrArg (fun M => Read.form M x.ofLp)
  ext i j
  simp only [weighted,Read.E_stack,Read.E_scale,hh]

private theorem weight_sum_le (hs : 0 < s) {f : Fin s → ℝ} {M : ℝ} (h : ∀ i, f i ≤ M) :
    ∑ i : Fin s, theta s i * f i ≤ M := by
  apply (Finset.sum_le_sum (fun i _ =>
    mul_le_mul_of_nonneg_left (h i) (theta_nonneg i.isLt))).trans_eq
  rw [← sum_mul,Fin.sum_univ_eq_sum_range (theta s),theta_sum hs,one_mul]


private theorem weighted_captures {N : ℕ} (u : Vec N) (hs : 0 < s) (hN : 0 < N)
    (R : Fin s → Readings (Fin N)) (t : ℕ → Vec N → ℝ)
    (h : ∀ i : Fin s, Captures u A γ (t i.val) (R i)) :
    Captures u A γ (fun x => ∑ i ∈ range s, theta s i * t i x) (weighted R) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [weighted_A]
    exact sum_eq_zero fun i _ => by rw [(h i).kill,mul_zero]
  · let z : Fin N := ⟨0,hN⟩
    rw [← Read.E_diag _ z, weighted,Read.E_stack]
    apply le_trans _ (weight_sum_le hs (f := fun i => (R i).cost 2^2) (fun i => (h i).cost))
    exact Finset.sum_le_sum fun i _ => by
      rw [Read.E_scale,Real.sq_sqrt (theta_nonneg i.isLt),Read.E_diag]
  · intro x
    rw [weighted_A]
    exact weight_sum_le hs fun i => (h i).upper x
  · intro x
    rw [weighted_E]
    exact weight_sum_le hs fun i => (h i).upperEnv x
  · intro x
    rw [weighted_E]
    exact weight_sum_le hs fun i => (h i).coarse x
  · intro x hx
    dsimp only
    rw [weighted_A,← Fin.sum_univ_eq_sum_range (fun i => theta s i * t i x) s,
      ← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply le_trans _ (weight_sum_le hs (f := fun i =>
      |Read.form (Read.A (R i)) x.ofLp - t i.val x|) (fun i => (h i).estimate x hx))
    exact sum_le_sum fun i _ => by
      rw [← mul_sub,abs_mul,abs_of_nonneg (theta_nonneg i.isLt)]

/-- The weighted collection of coarse readings and the single fine reading.
Their costs and errors are independent of the number of scales. -/
theorem aggregates (hb : ProfileBounds Q n a w b) (hQ : 2*n < Q)
    (H : ℕ → ℕ) (hs : 0 < s) (hA : 0 < A) (hH : ∀ i < s, 0 < H i)
    (hd : ∀ i < s, H i ∣ n) (ha : ∀ i < s, A ∣ H i)
    (hsize : ∀ i < s, 16*(2*a*w+H i) ≤ 2*n)
    (hγ : ∀ i < s, 40*(2*(a:ℝ)*w+H i)/(2*n) ≤ γ) :
    ∃ Rc Ro : Readings (Fin (2*n)),
      Captures (sample n b) A γ (fun x => ∑ i ∈ range s, theta s i * ‖C (H i) x‖^2) Rc ∧
      Captures (sample n b) 1 γ (fun x => ‖x‖^2) Ro := by
  have hc (i : Fin s) :=
    capture_at hb hQ hA (hH i i.isLt) (hd i i.isLt) (ha i i.isLt)
      (hsize i i.isLt) (hγ i i.isLt)
  choose R hR using hc
  have h1 : 1 ≤ H 0 := hH 0 hs
  have hn : 0 < 2*n := by have := hsize 0 hs; omega
  have hsize' : 16*(2*a*w+1) ≤ 2*n := by have := hsize 0 hs; omega
  have hγ' : 40*(2*(a:ℝ)*w+(↑(1:ℕ):ℝ))/(2*n) ≤ γ := by
    apply le_trans _ (hγ 0 hs)
    gcongr
  obtain ⟨Ro,ho⟩ := capture_at hb hQ (A := 1) one_pos (L := 1) one_pos
    (one_dvd _) (one_dvd _) hsize' hγ'
  refine ⟨weighted R,Ro,weighted_captures _ hs hn R (fun i x => ‖C (H i) x‖^2) hR,?_⟩
  simpa only [C_one] using ho

end SCSUpdate.SharpModel.Scalar
