module

public import Lean_Code.Update.LatticeArms
public import Lean_Code.Update.LatticeLetters

@[expose] public section

/-!
# Recovery of arrays from the punctured axes and coarse averages

Extract the k arms, undo the alternating average, then correct the small
remaining defect in the finite-dimensional source. The first map factors
through restriction to the punctured axes.
-/

noncomputable section
namespace SCSUpdate.Lattice
open Finset Sites

namespace Setup
variable {F : Scale} {s ε p : ℝ} (P : Setup F s ε)

def Cavg : Op P.Col P.Col := right P.K coarseR
def smooth : Op P.Col P.Grid := right P.K ((Kernel.avg 1 P.H).comp put)
def intact : Op P.Col P.Grid :=
  right P.K ((LinearMap.id + Kernel.avg (-1) P.H).comp put)

lemma smooth_norm (hp : Valid F s p) (x : P.Col → ℝ) :
    countNorm p (P.smooth x) ≤ countNorm p x := by
  have hp0 := F.W.pos hp.covers
  refine (right_bound hp0 zero_le_one _ ?_ x).trans_eq (one_mul _)
  intro v
  rw [LinearMap.comp_apply, one_mul]
  exact (Kernel.avg_norm (F.W.one_lt hp.covers).le (by simp) P.bounds.H_pos (put v)).trans_eq
    (put_norm hp0 v)

lemma smooth_close (hp : Valid F s p) (x : P.Col → ℝ) :
    countNorm p (P.smooth (P.Cavg x - x)) ≤ ε * countNorm p x := by
  let A : Op P.X P.Z := (Kernel.avg 1 P.H).comp (put.comp (coarseR - LinearMap.id))
  have h (v : P.X → ℝ) : countNorm p (A v) ≤ ε * countNorm p v := by
    rw [show A v = Kernel.avg 1 P.H (put (coarseR v) - put v) by
      simp [A]]
    exact (coarse_avg_error (F.W.one_lt hp.covers).le P.bounds.H_pos _).trans
      (mul_le_mul_of_nonneg_right P.bounds.coarse (countNorm_nonneg _ _))
  exact right_bound (F.W.pos hp.covers) P.ε_pos.le _ h x

lemma intact_eq (x : P.Col → ℝ) : P.intact x = P.rows x + P.smooth x := by
  funext z
  change (_ + Kernel.avg (-1) P.H (put (fun i => x (z.1,i)))) z.2 =
      Kernel.conv P.H (put (fun i => x (z.1,i))) z.2 + Kernel.avg 1 P.H (put (fun i => x (z.1,i))) z.2
  rw [Kernel.conv_apply]
  simp only [Pi.add_apply, Pi.sub_apply, LinearMap.id_apply]
  ring

lemma axis_defect (hp : Valid F s p) (x : P.Col → ℝ) :
    countNorm p (P.extract (P.Q x) + P.smooth (P.Cavg x) - P.intact x) ≤
      9 * ε * countNorm p x := by
  have he : P.extract (P.Q x) + P.smooth (P.Cavg x) - P.intact x =
      (P.extract (P.Q x) - P.rows x) + P.smooth (P.Cavg x - x) := by
    rw [P.intact_eq, map_sub]
    abel
  rw [he]
  exact ((countNorm_add_le (F.W.one_lt hp.covers).le _ _).trans
    (add_le_add (P.extract_Q hp x) (P.smooth_close hp x))).trans_eq (by ring)

lemma intact_inverse (hp : Valid F s p) :
    ∃ B : Op P.Grid P.Col, (∀ x, B (P.intact x) = x) ∧
      ∀ y, countNorm p (B y) ≤ 3 * countNorm p y := by
  have hp0 := F.W.pos hp.covers
  obtain ⟨B,hB,hb⟩ := Kernel.avg_inverse (N := size P.n P.a)
    (F.W.one_lt hp.covers).le (by simp : |(-1:ℝ)| = 1) P.bounds.H_pos
  refine ⟨right P.K (get.comp B), ?_, right_bound hp0 (by norm_num) _ ?_⟩
  · intro x
    funext z
    let y := fun i => x (z.1,i)
    change get (B (put y + Kernel.avg (-1) P.H (put y))) z.2 = y z.2
    rw [hB, get_put]
  · intro y
    exact (get_norm hp0 (B y)).trans (hb y)

theorem axis_inverse (hp : Valid F s p) :
    ∃ (L : Op P.Arms P.Col) (M : Op P.Col P.Col),
      (∀ x, L (P.Q x) + M (P.Cavg x) = x) ∧
      (∀ x, countNorm p (L x) ≤ 6 * countNorm p x) ∧
      (∀ x, countNorm p (M x) ≤ 6 * countNorm p x) ∧
      L (Pi.single 0 1) = 0 := by
  have hp0 := F.W.pos hp.covers
  obtain ⟨B,hi,hb⟩ := P.intact_inverse hp
  let T := B.comp (P.extract.comp P.Q + P.smooth.comp P.Cavg)
  have hc (x : P.Col → ℝ) : countNorm p (T x - x) ≤ 27 * ε * countNorm p x := by
    let z := P.extract (P.Q x) + P.smooth (P.Cavg x) - P.intact x
    have hz : B z = T x - x := by
      unfold z
      rw [map_sub, hi]
      rfl
    rw [← hz]
    exact (hb z).trans ((mul_le_mul_of_nonneg_left (P.axis_defect hp x)
      (by norm_num : (0:ℝ) ≤ 3)).trans_eq (by ring))
  have hl (x : P.Col → ℝ) : countNorm p x ≤ 2 * countNorm p (T x) := by
    have he := (congrArg (countNorm p) (sub_sub_cancel (T x) x)).ge.trans
      (countNorm_sub_le (F.W.one_lt hp.covers).le _ _)
    linarith only [he, hc x, mul_le_mul_of_nonneg_right P.small (countNorm_nonneg p x),
      countNorm_nonneg p x]
  obtain ⟨U,hu,hU⟩ := inverse_of_lower hp0 T hl
  let V := U.comp B
  have hV (z : P.Grid → ℝ) : countNorm p (V z) ≤ 6 * countNorm p z :=
    (hU _).trans ((mul_le_mul_of_nonneg_left (hb z) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))
  refine ⟨V.comp P.extract, V.comp P.smooth, ?_, ?_, ?_, ?_⟩
  · intro x
    change V (P.extract (P.Q x)) + V (P.smooth (P.Cavg x)) = x
    rw [← map_add]
    exact hu x
  · exact fun x => (hV _).trans
      (mul_le_mul_of_nonneg_left (P.extract_norm hp0 x) (by norm_num))
  · exact fun x => (hV _).trans
      (mul_le_mul_of_nonneg_left (P.smooth_norm hp x) (by norm_num))
  · have he : LinearMap.funLeft ℝ ℝ P.arm (Pi.single 0 1) = 0 :=
      funext fun i => Pi.single_eq_of_ne (P.arm_ne_zero i) _
    simp only [LinearMap.comp_apply, extract, he, map_zero]

end Setup
end SCSUpdate.Lattice
