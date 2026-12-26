module

public import Lean_Code.ShowcaseProofs.D.CyclicOperator

@[expose] public section

/-! Evaluate a product of two damped shift series with a cyclic cutoff in between. -/

noncomputable section

open scoped ENNReal Topology

namespace ShowcaseProofs.D

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A cycle indicator acts as a contractive diagonal operator. -/
def cycleCutoff {G : Type*} [Finite G] [DecidableEq G] (I : Finset G) :
    FiniteLp G ℝ p →L[ℝ] FiniteLp G ℝ p :=
  let A : FiniteLp G ℝ p →ₗ[ℝ] FiniteLp G ℝ p :=
    { toFun := fun f => ⟨fun i => if i ∈ I then f i else 0, Memℓp.all _⟩
      map_add' := fun f g => lp.ext (by
        funext i
        change (if i ∈ I then f i + g i else 0) =
          (if i ∈ I then f i else 0) + (if i ∈ I then g i else 0)
        by_cases hi : i ∈ I <;> simp [hi])
      map_smul' := fun a f => lp.ext (by
        funext i
        change (if i ∈ I then a * f i else 0) = a * (if i ∈ I then f i else 0)
        by_cases hi : i ∈ I <;> simp [hi]) }
  A.mkContinuous 1 fun f => by
    rw [one_mul]
    apply lp.norm_mono (p := p) (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
    intro i
    by_cases hi : i ∈ I
    · change ‖(if i ∈ I then f i else 0)‖ ≤ ‖f i‖
      rw [ite_eq_left hi]
    · change ‖(if i ∈ I then f i else 0)‖ ≤ ‖f i‖
      rw [ite_eq_right hi, norm_zero]
      exact norm_nonneg _

@[simp] theorem cycleCutoff_apply {G : Type*} [Finite G] [DecidableEq G] (I : Finset G)
    (f : FiniteLp G ℝ p) (i : G) :
    cycleCutoff I f i = if i ∈ I then f i else 0 := rfl

/-- The cutoff appears at the intermediate point x−j when the left operator
contributes j shifts and the total shift is n. -/
theorem cycleConvolution_cutoff_apply {N : ℕ} [NeZero N] (hp : 0 < p.toReal)
    (I : Finset (ZMod N)) (a b : ℕ → ℝ) (ha : Summable fun n => ‖a n‖)
    (hb : Summable fun n => ‖b n‖) (f : FiniteLp (ZMod N) ℝ p) (x : ZMod N) :
    cycleConvolution hp (fun n => (n : ZMod N)) a
        (cycleCutoff I (cycleConvolution hp (fun n => (n : ZMod N)) b f)) x =
      ∑' n : ℕ, (∑ j ∈ Finset.range (n + 1),
        if x - (j : ZMod N) ∈ I then a j * b (n - j) else 0) * f (x - (n : ZMod N)) := by
  let X := FiniteLp (ZMod N) ℝ p
  let S (n : ℕ) : X →L[ℝ] X := (cycleShift hp (n : ZMod N)).toContinuousLinearMap
  let T (n : ℕ) := (a n • S n) * cycleCutoff I
  let U (n : ℕ) := b n • S n
  have hS (n : ℕ) : ‖S n‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
      change ‖cycleShift hp (n : ZMod N) y‖ ≤ _
      rw [LinearIsometry.norm_map, one_mul]
  have hsa : Summable (fun n => ‖a n • S n‖) :=
    ha.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => by
      rw [norm_smul]; exact mul_le_of_le_one_right (norm_nonneg _) (hS n))
  have hsT : Summable (fun n => ‖T n‖) := by
    have h := hsa.mul_right ‖cycleCutoff (p := p) I‖
    apply h.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro n
    exact norm_mul_le _ _
  have hsU : Summable (fun n => ‖U n‖) :=
    hb.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => by
      dsimp [U]
      rw [norm_smul]; exact mul_le_of_le_one_right (norm_nonneg _) (hS n))
  have hprod :
      (cycleConvolution hp (fun n => (n : ZMod N)) a * cycleCutoff I) *
        cycleConvolution hp (fun n => (n : ZMod N)) b =
          ∑' n, ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, T ij.1 * U ij.2 := by
    change ((∑' n, a n • S n) * cycleCutoff I) * (∑' n, U n) = _
    rw [← hsa.of_norm.tsum_mul_right]
    exact tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hsT hsU
  let L : (X →L[ℝ] X) →L[ℝ] ℝ :=
    (lp.evalCLM ℝ (fun _ : ZMod N => ℝ) p x).comp (ContinuousLinearMap.apply ℝ X f)
  have hsC := summable_sum_mul_antidiagonal_of_summable_mul
    (summable_mul_of_summable_norm hsT hsU)
  have hx := L.hasSum hsC.hasSum
  rw [← hprod] at hx
  change HasSum _ (cycleConvolution hp (fun n => (n : ZMod N)) a
    (cycleCutoff I (cycleConvolution hp (fun n => (n : ZMod N)) b f)) x) at hx
  rw [← hx.tsum_eq]
  apply tsum_congr
  intro n
  rw [map_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => L (T i * U j)), Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  have hnj : j + (n - j) = n := Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  have hnz : x - (j : ZMod N) - ((n - j : ℕ) : ZMod N) = x - (n : ZMod N) := by
    rw [sub_sub, ← Nat.cast_add, hnj]
  change a j * (cycleCutoff I (b (n - j) • cycleShift hp ((n - j : ℕ) : ZMod N) f))
      (x - (j : ZMod N)) = _
  rw [cycleCutoff_apply]
  by_cases hxI : x - (j : ZMod N) ∈ I
  · rw [ite_eq_left hxI, ite_eq_left hxI]
    change a j * (b (n - j) * f (x - (j : ZMod N) - ((n - j : ℕ) : ZMod N))) = _
    rw [hnz, mul_assoc]
  · rw [ite_eq_right hxI, ite_eq_right hxI, mul_zero, zero_mul]

end ShowcaseProofs.D
