module

public import Lean_Code.ShowcaseProofs.D.FiniteGridPartition
public import Lean_Code.ShowcaseProofs.D.ProductBandLocalization
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

/-! The frequency partition on a product of cycles. -/

noncomputable section
open Set Finset

namespace ShowcaseProofs.D

def finiteGridPartitionProduct {k : ℕ} (x : BandEuclidean k) : ℝ :=
  ∏ i, finiteGridPartition (x i)

theorem finiteGridPartitionProduct_nonneg {k : ℕ} (x : BandEuclidean k) :
    0 ≤ finiteGridPartitionProduct x :=
  prod_nonneg fun _ _ => finiteGridPartition_nonneg _

theorem finiteGridPartitionProduct_zero {k : ℕ} {x : BandEuclidean k} (i : Fin k)
    (hx : 2 / 3 ≤ |x i|) : finiteGridPartitionProduct x = 0 :=
  prod_eq_zero (mem_univ i) (finiteGridPartition_eq_zero hx)

theorem finiteGridPartitionProduct_smooth (k : ℕ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (finiteGridPartitionProduct (k := k)) :=
  contDiff_prod fun i _ => contDiff_finiteGridPartition.comp
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

theorem finiteGridPartitionProduct_hasCompactSupport (k : ℕ) :
    HasCompactSupport (finiteGridPartitionProduct (k := k)) := by
  let Q : Set (Fin k → ℝ) := Set.pi univ (fun _ => Icc (-(2 / 3)) (2 / 3))
  let R : Set (BandEuclidean k) := WithLp.toLp 2 '' Q
  have hR : IsCompact R :=
    (isCompact_univ_pi (fun _ => isCompact_Icc) : IsCompact Q).image (PiLp.continuous_toLp 2 _)
  refine hR.of_isClosed_subset isClosed_closure (closure_minimal ?_ hR.isClosed)
  intro x hx
  refine ⟨x.ofLp, ?_, WithLp.toLp_ofLp 2 x⟩
  intro i _
  exact abs_le.mp (le_of_not_gt fun h => hx (finiteGridPartitionProduct_zero i h.le))

theorem hasSum_finiteGridPartitionProduct_aux (k : ℕ) (x : Fin k → ℝ) :
    HasSum (fun j : Fin k → ℤ => ∏ i, finiteGridPartition (x i + j i)) 1 := by
  classical
  induction k with
  | zero =>
    convert hasSum_fintype (fun j : Fin 0 → ℤ => ∏ i, finiteGridPartition (x i + j i)) using 1
    simp
  | succ k ih =>
    let e := Fin.consEquiv (fun _ : Fin (k + 1) => ℤ)
    let F (j : Fin k → ℤ) := ∏ i, finiteGridPartition (x i.succ + j i)
    let a (r : ℤ) := finiteGridPartition (x 0 + r)
    have hF : HasSum F 1 := ih (fun i => x i.succ)
    have ha : HasSum a 1 := hasSum_finiteGridPartition (x 0)
    have hmain : HasSum (fun z : ℤ × (Fin k → ℤ) => a z.1 * F z.2) 1 := by
      have hn (z : ℤ × (Fin k → ℤ)) : 0 ≤ a z.1 * F z.2 :=
        mul_nonneg (finiteGridPartition_nonneg _) (prod_nonneg fun _ _ => finiteGridPartition_nonneg _)
      have hss : Summable (fun z : ℤ × (Fin k → ℤ) => a z.1 * F z.2) :=
        (summable_prod_of_nonneg hn).mpr
          ⟨fun r => hF.summable.mul_left (a r), by simp_rw [tsum_mul_left, hF.tsum_eq, mul_one]; exact ha.summable⟩
      have heq : (∑' z : ℤ × (Fin k → ℤ), a z.1 * F z.2) = 1 := by
        rw [hss.tsum_prod]
        simp_rw [tsum_mul_left, hF.tsum_eq, mul_one]
        exact ha.tsum_eq
      exact heq ▸ hss.hasSum
    apply e.hasSum_iff.mp
    have he (z : ℤ × (Fin k → ℤ)) :
        (∏ i, finiteGridPartition (x i + (e z i : ℤ))) = a z.1 * F z.2 := by
      rw [Fin.prod_univ_succ]
      simp only [e, a, F, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
    simpa only [Function.comp_def, he] using hmain

theorem hasSum_finiteGridPartitionProduct {k : ℕ} (x : BandEuclidean k) :
    HasSum (fun j : Fin k → ℤ => finiteGridPartitionProduct
      (x + WithLp.toLp 2 (fun i => (j i : ℝ)))) 1 :=
  hasSum_finiteGridPartitionProduct_aux k x.ofLp

end ShowcaseProofs.D
