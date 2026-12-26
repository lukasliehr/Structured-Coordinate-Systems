module

public import Lean_Code.Update.SharpScalarExterior
public import Lean_Code.Update.SharpTest

@[expose] public section

/-! The point at the origin of the product is the tensor product of its
two scalar readings. Compare this with the rank-one model in the common
quadratic-form budget. -/
noncomputable section
namespace SCSUpdate.SharpModel.Config
open Form Matrix Finset
open scoped MatrixOrder Kronecker
variable {k n r Q : ℕ} [NeZero Q] {C : Config k n r Q}
  {u : Scalar.Arr Q} {G : Form (Fin (2*n))} {δ K ε : ℝ}
local notation "I" => Pair k n

def pairAt (a b : I → ℝ) (x : Col k n r → ℝ) (l : Fin r) :=
  ∑ i, ∑ j, x ((i,j),l) * (a i * b j)

lemma pairAt_sq (a b : I → ℝ) (x : Col k n r → ℝ) :
    ∑ j, pairAt a b x j ^ 2 =
      eval ((vecMulVec a a ⊗ₖ vecMulVec b b) ⊗ₖ (1 : Form (Fin r))) x := by
  let f (z : I × I) := a z.1 * b z.2
  have he : vecMulVec a a ⊗ₖ vecMulVec b b = vecMulVec f f := by
    ext ⟨i,j⟩ ⟨s,t⟩
    simp only [kronecker_apply,vecMulVec_apply,f]; ring
  rw [tensor_one,he]
  refine sum_congr rfl fun _ _ => ?_
  rw [eval_rank_one,Fintype.sum_prod_type]; rfl

lemma point_error (u : Scalar.Arr Q) (x : Col k n r → ℝ) (l : Fin r) :
    obs Q u x l 0 - C.center x l =
      pairAt (zeroVec u - C.lambda) (zeroVec u) x l +
      pairAt C.lambda (zeroVec u - C.lambda) x l := by
  simp only [obs,center,pairAt,zeroVec,col,Prod.fst_zero,Prod.snd_zero,
    Pi.sub_apply,← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

namespace AxisData
variable (he : C.AxisData u G K δ) (hsize : C.Size ε)
    (hδ : (2*K^2+24)*Real.sqrt δ ≤ ε)
include he hδ

lemma small_delta : 8*δ ≤ ε := by
  have hu : δ ≤ Real.sqrt δ := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt he.pos.le,pow_two]
    exact mul_le_of_le_one_left he.pos.le he.small
  nlinarith [he.pos,mul_nonneg (sq_nonneg K) (Real.sqrt_nonneg δ)]

include hsize

theorem toExterior (hG : (1:Form (Fin k)) ⊗ₖ G ≤ (2:ℝ) • C.light) :
    C.Exterior ((1:Form (Fin k)) ⊗ₖ G) (outside u) (atZero u) (2*K^2+24) ε := by
  have h := scalar_mono hδ (add_nonneg C.axisBudget_nonneg C.Z_nonneg)
  exact ⟨hsize,by nlinarith [sq_nonneg K],tensor_nonneg nonneg_one he.gram,outside_nonneg u,
    atZero_nonneg u,hG.trans (scalar_mono (by nlinarith [sq_nonneg K]) C.light_nonneg),
    he.results.upper.trans (scalar_mono (by linarith) C.axisBudget_nonneg),
    he.origin_upper.trans (add_le_add le_rfl (scalar_mono (he.small_delta hδ) C.axisBudget_nonneg)),
    he.results.above.trans h,he.results.below.trans h⟩


lemma error_sq (x : Col k n r → ℝ) :
    (∑ l, (obs Q u x l 0 - C.center x l)^2) ≤ 96*ε * C.V x ^ 2 := by
  let z := zeroVec (k := k) (n := n) u
  let d := z - C.lambda
  have hh : C.zeroError u ≤ ε • C.axisBudget :=
    he.results.origin.trans (scalar_mono (by linarith [he.pos,he.small_delta hδ]) C.axisBudget_nonneg)
  have hl : C.M ≤ C.axisBudget := le_add_of_nonneg_left C.light_nonneg
  have hz : atZero u ≤ (3:ℝ) • C.axisBudget := by
    refine he.origin_upper.trans ((add_le_add (scale_mono (by norm_num : (0:ℝ) ≤ 2) hl)
      (scalar_mono ((he.small_delta hδ).trans hsize.small) C.axisBudget_nonneg)).trans_eq ?_)
    rw [← add_smul]; norm_num
  have h₁ := tensor_bound hh hz (atZero_nonneg u) C.axisBudget_nonneg hsize.pos
    (by norm_num : (0:ℝ) ≤ 3) hsize.pair_le
  have h₂ := tensor_bound (show C.Λ ≤ (1:ℝ) • C.axisBudget by rw [one_smul]; exact he.center.trans hl)
    hh (C.zeroError_nonneg u) C.axisBudget_nonneg zero_le_one hsize.pos hsize.pair_le
  have aux {a b : I → ℝ} {c : ℝ} (hc : 0 ≤ c)
      (hu : vecMulVec a a ⊗ₖ vecMulVec b b ≤ c • C.budget) :
      ∑ l, pairAt a b x l ^ 2 ≤ c * C.V x ^ 2 := by
    have hu' := tensor_mono_left hu (show (0:Form (Fin r)) ≤ 1 from nonneg_one)
    rw [smul_kronecker] at hu'
    rw [pairAt_sq,C.V_sq,← eval_smul]
    exact eval_mono (hu'.trans (scale_mono hc (C.budget_le_total C.J_nonneg))) _
  have hp := hsize.pos
  have ha := aux (a := d) (b := z) (by positivity : 0 ≤ ε*3*12) h₁
  have hb := aux (a := C.lambda) (b := d) (by positivity : 0 ≤ 1*ε*12) h₂
  have hc : (∑ l, (obs Q u x l 0 - C.center x l)^2) ≤
      2 * ((∑ l, pairAt d z x l ^ 2) + ∑ l, pairAt C.lambda d x l ^ 2) := by
    rw [← sum_add_distrib,mul_sum]
    refine sum_le_sum fun l _ => ?_
    rw [point_error]
    change (pairAt d z x l + pairAt C.lambda d x l)^2 ≤ _
    nlinarith [sq_nonneg (pairAt d z x l - pairAt C.lambda d x l)]
  linarith only [hc,ha,hb]

end AxisData
end SCSUpdate.SharpModel.Config
