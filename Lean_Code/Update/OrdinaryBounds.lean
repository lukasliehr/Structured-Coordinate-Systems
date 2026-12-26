module

public import Lean_Code.Update.OrdinaryRecurrence

@[expose] public section

/-! Uniform bounds for completed blocks. Split the boundary residuals into
the decaying initial data and the shell data. In each row the latter are
bounded by twice a single shell norm. The selected shells are disjoint. -/

noncomputable section
open MeasureTheory Filter StructuredBases ShowcaseProofs ShowcaseProofs.D Set
open PositiveBiorthogonal (cut coeFn_cut cut_norm_le cut_eq_zero cut_eq_self cut_cut_of_subset
  LocalizedOperator disjoint_operator_sum norm_rpow_sum_of_disjoint)
open scoped ENNReal Topology
namespace SCSUpdate.Ordinary
variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : ℝ} {S : Set ℝ} {g : RealLp p}
variable {e : ℕ → ℝ}
namespace Run
variable (H : Run g S C e)

def wholeBound (C : ℝ) : ℝ := 5 * rootBound C + 3*C

theorem wholeBound_pos (hC : 0 < C) : 0 < wholeBound C := by
  unfold wholeBound rootBound stageRegionBasisBound
  positivity

namespace Roots
variable {H} (B : H.Roots)

theorem a_le (j : ℕ) (x : RealLp p) : |B.a j x| ≤ 2 * rootBound C * ‖x‖ := by
  have he : B.a j x • root H.R j =
      (∑ i ∈ Finset.range (j+1), B.a i x • root H.R i) -
       ∑ i ∈ Finset.range j, B.a i x • root H.R i := by
    rw [Finset.sum_range_succ, add_sub_cancel_left]
  have h := (norm_sub_le _ _).trans (add_le_add (B.pre (j+1) x) (B.pre j x))
  rw [← he, norm_smul, H.norm_root, mul_one, Real.norm_eq_abs] at h
  linarith

/-- Homogeneous solution of the row recurrence. -/
def initial (j : ℕ) (x : RealLp p) : ℕ → ℝ
  | 0 => B.a j x
  | n+1 => -initial j x n / (H.A (slot j n)).d

theorem initial_le (j : ℕ) (x : RealLp p) (n : ℕ) :
    |B.initial j x n| ≤ (1/2:ℝ)^n * (2 * rootBound C * ‖x‖) := by
  induction n with
  | zero => simpa [initial] using B.a_le j x
  | succ n ih =>
    rw [initial, abs_div, abs_neg, abs_of_pos (H.A _).d_pos, pow_succ]
    have h := div_le_div_of_nonneg_left (abs_nonneg (B.initial j x n))
      (show (0:ℝ) < 2 by norm_num) (H.A (slot j n)).lower
    linarith

def data (j n : ℕ) (x : RealLp p) := B.residual j n x - B.initial j x n

theorem data_le (j n : ℕ) (x : RealLp p) :
    ∃ k, |B.data j n x| ≤ 2 * ‖(H.A (slot j k)).T x‖ := by
  induction n with
  | zero =>
    exact ⟨0, by simp only [data, residual, initial, sub_self, abs_zero]; positivity⟩
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    let A := H.A (slot j n)
    have he : B.data j (n+1) x = (A.read x - B.data j n x) / A.d := by
      rw [data, B.residual_succ, initial, data]
      unfold A
      ring
    have hle : |B.data j (n+1) x| ≤ ‖A.T x‖ + ‖(H.A (slot j k)).T x‖ := by
      rw [he, abs_div, abs_of_pos A.d_pos, div_le_iff₀ A.d_pos]
      apply (abs_sub _ _).trans
      nlinarith [A.read_le x, A.lower, norm_nonneg ((H.A (slot j k)).T x)]
    rcases le_total ‖A.T x‖ ‖(H.A (slot j k)).T x‖ with h | h
    · exact ⟨k, by linarith⟩
    · exact ⟨n, by change _ ≤ 2 * ‖A.T x‖; linarith⟩

theorem data_supported (j n : ℕ) (x : RealLp p) :
    B.data j n x • H.target (slot j n) ∈ supportedSubmodule (H.A (slot j (n-1))).R.set := by
  cases n with
  | zero => simp [data, initial, residual]
  | succ n =>
    rw [H.target_succ, Nat.add_sub_cancel]
    exact Submodule.smul_mem _ _ (H.A _).u_supported

theorem row_disjoint (k : ℕ → ℕ) :
    Pairwise fun i j => Disjoint (H.A (slot i (k i))).R.set (H.A (slot j (k j))).R.set :=
  fun _ _ hij => H.shell_pairwise fun h => hij (slot_inj h).1

theorem data_sum (hf : p ≠ ∞) (hC : 0 ≤ C) (m : ℕ) (n : ℕ → ℕ) (x : RealLp p) :
    ‖∑ j ∈ Finset.range m, B.data j (n j) x • H.target (slot j (n j))‖ ≤ 2 * (C * ‖x‖) := by
  choose k hk using fun j => B.data_le j (n j) x
  let z (j : ℕ) := (H.A (slot j (k j))).T x
  have hsum : ‖∑ j ∈ Finset.range m, z j‖ ≤ C * ‖x‖ :=
    H.T_sum_bound hC (fun j => slot j (k j)) (fun _ _ h => (slot_inj h).1) m x
  have hp := p.toReal_pos_iff_ne_top.mpr hf
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum (by norm_num : (0:ℝ) ≤ 2))
  rw [← Real.rpow_le_rpow_iff (norm_nonneg _) (by positivity) hp,
    norm_rpow_sum_of_disjoint hf _ _ (row_disjoint (H := H) (fun j => n j - 1)) _
      (fun j => B.data_supported j (n j) x),
    Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (norm_nonneg _),
    norm_rpow_sum_of_disjoint hf _ _ (row_disjoint (H := H) k) z
      (fun j => (H.A (slot j (k j))).localized.output x), Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [norm_smul, H.norm_target, mul_one, Real.norm_eq_abs,
    ← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (norm_nonneg _)]
  exact Real.rpow_le_rpow (abs_nonneg _) (hk j) hp.le

theorem initial_sum (J i : ℕ) (x : RealLp p) :
    ‖∑ j ∈ Finset.range (J+1), B.initial j x (schedule.visitsBefore J i j) •
      H.target (slot j (schedule.visitsBefore J i j))‖ ≤ 4 * rootBound C * ‖x‖ := by
  let n := schedule.visitsBefore J i
  have hsum : ∑ j ∈ Finset.range (J+1), (1/2:ℝ)^(n j) ≤ 2 := by
    have h := schedule.sum_olderRoot_decay (by norm_num) (by norm_num) J i
    have h' := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (n := n J)
    rw [Finset.sum_range_succ]
    unfold n at *
    linarith
  have hpos : 0 ≤ 2 * rootBound C * ‖x‖ :=
    (abs_nonneg _).trans (B.a_le 0 x)
  refine (norm_sum_le _ _).trans <| le_trans ?_
    ((mul_le_mul_of_nonneg_right hsum hpos).trans_eq (by ring))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [norm_smul, H.norm_target, mul_one, Real.norm_eq_abs]
  exact B.initial_le j x _

theorem boundary_sum (hf : p ≠ ∞) (hC : 0 ≤ C) (J i : ℕ) (x : RealLp p) :
    ‖∑ j ∈ Finset.range (J+1), B.boundary j (schedule.visitsBefore J i j) x‖ ≤
      4 * rootBound C * ‖x‖ + 2 * (C * ‖x‖) := by
  let n := schedule.visitsBefore J i
  have he (j : ℕ) : B.boundary j (n j) x =
      B.initial j x (n j) • H.target (slot j (n j)) +
      B.data j (n j) x • H.target (slot j (n j)) := by
    rw [boundary, ContinuousLinearMap.smulRight_apply, ← add_smul, data, add_sub_cancel]
  change ‖∑ j ∈ Finset.range (J+1), B.boundary j (n j) x‖ ≤ _
  simp_rw [he, Finset.sum_add_distrib]
  exact (norm_add_le _ _).trans (add_le_add (B.initial_sum J i x) (B.data_sum hf hC _ n x))

theorem whole_norm (hf : p ≠ ∞) (hC : 0 < C) (m : ℕ) :
    ‖B.whole m‖ ≤ wholeBound C := by
  refine ContinuousLinearMap.opNorm_le_bound _ (wholeBound_pos hC).le fun x => ?_
  obtain ⟨⟨J,i⟩, rfl⟩ := (blockIndexEquiv schedule.roundSize_pos).surjective m
  rw [B.whole_round]
  refine (norm_sub_le _ _).trans <| le_trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add (H.T_sum_bound hC.le (fun n => n) Function.injective_id _ x)
      (B.pre (J+1) x))) (B.boundary_sum hf hC.le J i x)) ?_
  unfold wholeBound
  exact le_of_eq (by ring)

end Roots

/-- The basis and the bound on extracting any one of its complete blocks. -/
theorem reference (hf : p ≠ ∞) (hC : 0 < C) :
    ∃ b : B ℝ p, (∀ s i, b (blockIndexEquiv H.hn ⟨s,i⟩) = H.graph s (Pi.single i 1)) ∧
      ∀ n (a : ∀ s, Fin (H.size s) → ℝ) s, s < n →
        ‖H.graph s (a s)‖ ≤ 2 * wholeBound C * ‖∑ t ∈ Finset.range n, H.graph t (a t)‖ := by
  obtain ⟨R⟩ := H.exists_roots hf hC.le
  have hbound := R.whole_norm hf hC
  obtain ⟨b, hb, -⟩ := exists_stageReferenceBasis
    (by positivity : 0 ≤ (1+C)*C) (wholeBound_pos hC).le H.hn H.graph H.graph_inj R.whole
    hbound R.whole_apply (H.local_cuts hC.le) (H.dense R)
  exact ⟨b, hb, fun n a _ hs =>
    stageBlockExtraction_finite_bound H.graph R.whole hbound R.whole_apply n a hs⟩

end Run
end SCSUpdate.Ordinary
