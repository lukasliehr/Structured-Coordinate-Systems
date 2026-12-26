module

public import Lean_Code.Update.SharpModelMean
public import Lean_Code.Update.SharpModelAlternating
public import Lean_Code.Update.SharpScalar

@[expose] public section

/-!
# Alternating correction at each kernel scale

Apply the cyclic estimate to the two compact halves separately. Modulation
changes sign on the translated half, which does not change its norm.
-/
noncomputable section
set_option autoImplicit false
open Finset
open scoped InnerProductSpace
namespace SCSUpdate.SharpModel.Cycle
open SCSUpdate.Lattice SCSUpdate.Lattice.Kernel Scalar SCSUpdate.SharpModel.Dyadic

variable {Q n L H s a : ℕ} [NeZero Q]

theorem mod_insert {N : ℕ} {p : Fin N → ZMod Q} (hp : Function.Injective p)
    (x : Vec N) :
    modulated (insertAt p x) = vec (insertAt p (twist (fun i => χ (p i)) x)) := by
  apply PiLp.ext
  intro i
  change χ (idx Q i) * insertAt p x (idx Q i) = insertAt p _ (idx Q i)
  by_cases h : idx Q i ∈ Set.range p
  · obtain ⟨j, hj⟩ := h
    rw [← hj, insert_point hp, insert_point hp, twist_apply]
  · rw [insert_other h, insert_other h, mul_zero]

omit [NeZero Q] in
theorem part_twist (hE : Even Q) (x : Vec (2*n)) (s : Bool) :
    twist (fun i => χ (compactPos Q n i)) (part s x) =
      (if s then (1:ℝ) else -1) • part s (twist (fun i => χ (punctured Q n i)) x) := by
  have he : χ (1 : ZMod Q) = -1 := by simpa using χ_cast hE (1 : ℤ)
  apply PiLp.ext
  intro i
  by_cases hi : i.val < n
  · cases s <;> simp [part_apply, twist_apply, hi, punctured]
  · cases s <;> simp [part_apply, twist_apply, hi, punctured, χ_add hE, he]

theorem C_smul (L : ℕ) {N : ℕ} (a : ℝ) (x : Vec N) :
    C L (a • x) = a • C L x := by
  apply PiLp.ext
  intro i
  simp only [C_apply, PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

theorem mod_part (hE : Even Q) (hQ : 2*n < Q)
    (hL : 0 < L) (hd : L ∣ n) (hdQ : L ∣ Q) (x : Vec (2*n)) (s : Bool) :
    ‖C L (modulated (insertAt (compactPos Q n) (part s x)))‖ ≤
      ‖C L (twist (fun i => χ (punctured Q n i)) x)‖ := by
  rw [mod_insert (compact_inj hQ), ← vec_proj,
    proj_insert hL (dvd_mul_of_dvd_right hd 2) hdQ (compact_inj hQ)
      (compact_respects hQ hL hd hdQ), vec_norm, insert_norm (compact_inj hQ),
    part_twist hE, C_smul, ← part_proj hL hd, norm_smul]
  have hs : ‖if s then (1:ℝ) else -1‖ = 1 := by cases s <;> simp
  rw [hs, one_mul]
  exact part_norm _ _

theorem conv_add_right (v x y : Arr Q) :
    convolve v (x + y) = convolve v x + convolve v y := by
  funext t
  simp only [convolve, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem conv_move (v x : Arr Q) :
    convolve v (move 1 1 x) = move 1 1 (convolve v x) := by
  funext t
  rw [move_apply_one, Int.cast_one, convolve, convolve]
  refine Fintype.sum_equiv (Equiv.subRight (1 : ZMod Q)) _ _ fun j => ?_
  simp only [move_apply_one, Equiv.subRight_apply, Int.cast_one]
  rw [show t-1-(j-1)=t-j by abel]


theorem compare_alternating (hE : Even Q) (hQ : 2*n < Q) (hH : 0 < H) (hHQ : 4*H < Q)
    (hL : 0 < L) (hd : L ∣ n) (hdQ : L ∣ Q) (a : ℕ) (x : Vec (2*n)) :
    countNorm 2 (convolve (κ Q H a) (insertAt (punctured Q n) x) -
      (ordinary Q H ^ a) (insertAt (punctured Q n) x)) ≤
      2 * D a * (‖C L (twist (fun i => χ (punctured Q n i)) x)‖ +
      (((L:ℝ)+1)/H) * ‖x‖) := by
  let v (s : Bool) := insertAt (compactPos Q n) (part s x)
  let e (s : Bool) := convolve (κ Q H a) (v s) - (ordinary Q H ^ a) (v s)
  have he (s : Bool) : countNorm 2 (e s) ≤
      D a * (‖C L (twist (fun i => χ (punctured Q n i)) x)‖ + (((L:ℝ)+1)/H) * ‖x‖) := by
    refine (comparison (a := a) hE hH hHQ hL hdQ (v s)).trans ?_
    unfold v
    rw [insert_norm (compact_inj hQ)]
    have hD : 0 ≤ D a := by unfold D; positivity
    exact mul_le_mul_of_nonneg_left (add_le_add (mod_part hE hQ hL hd hdQ x s)
      (mul_le_mul_of_nonneg_left (part_norm s x) (by positivity))) hD
  have hh : convolve (κ Q H a) (insertAt (punctured Q n) x) -
      (ordinary Q H ^ a) (insertAt (punctured Q n) x) = e true + move 1 1 (e false) := by
    unfold e v
    rw [insert_split, conv_add_right, conv_move, map_add, ordinary_comm, map_sub]
    abel
  rw [hh]
  refine (countNorm_add_le (by norm_num) _ _).trans ?_
  rw [move_norm (by norm_num) (by simp)]
  linarith [he true, he false]


def κmean (Q a s : ℕ) [NeZero Q] (H : ℕ → ℕ) : Arr Q :=
  (s:ℝ)⁻¹ • ∑ i ∈ range s, κ Q (H i) a

theorem conv_mean (H : ℕ → ℕ) (a s : ℕ) (x : Arr Q) :
    convolve (κmean Q a s H) x = (s:ℝ)⁻¹ • ∑ i ∈ range s, convolve (κ Q (H i) a) x := by
  funext t
  simp only [κmean, convolve, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Finset.mul_sum,
    mul_left_comm (x _)]
  rw [sum_comm]

theorem norm_mean {f : ℕ → Arr Q} {B : ℝ} (hs : 0 < s) (h : ∀ i < s, countNorm 2 (f i) ≤ B) :
    countNorm 2 ((s:ℝ)⁻¹ • ∑ i ∈ range s, f i) ≤ B := by
  rw [countNorm_smul (by norm_num), Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left ((countNorm_sum_le (by norm_num) _ _).trans
    (sum_le_card_nsmul _ _ B (fun i hi => h i (mem_range.mp hi)))) (by positivity)).trans_eq ?_
  rw [card_range, nsmul_eq_mul, inv_mul_cancel_left₀ (by positivity)]
