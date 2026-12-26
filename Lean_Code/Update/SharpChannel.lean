module

public import Lean_Code.Update.SharpBlock

@[expose] public section

/-! Geometrically weighted Haar readings. At the final level use a block
average. Earlier levels use opposite signs on the two halves. -/
noncomputable section
open Finset
namespace SCSUpdate.SharpModel.Read
open SCSUpdate.Lattice SCSUpdate.SharpModel.Dyadic
variable {N m j : ℕ} {q : ℝ}

def slice (N m j : ℕ) :=
  if j < m then wave N (2^j) (by positivity) else block N (2^j) (by positivity)

lemma A_slice (i l : Fin N) : A (slice N m j) i l =
    if j < m then matrix (2^j) i l - matrix (2^(j+1)) i l else matrix (2^j) i l := by
  unfold slice
  split
  · rw [A_wave,pow_succ]
  · rw [A_block]

lemma E_slice (i l : Fin N) : E (slice N m j) i l =
    matrix (if j < m then 2^(j+1) else 2^j) i l := by
  unfold slice
  split
  · rw [E_wave,pow_succ]
  · rw [E_block]

def haar (N m : ℕ) {q : ℝ} (_hq : 0 ≤ q) : Readings (Fin N) :=
  stack fun j : Fin (m+1) => scale (slice N m j) (Real.sqrt_nonneg (q^j.val))

lemma A_haar (hq : 0 ≤ q) (i l : Fin N) : A (haar N m hq) i l =
    ∑ j ∈ range (m+1), q^j * A (slice N m j) i l := by
  simp only [haar,A_stack,A_scale, Real.sq_sqrt (pow_nonneg hq _)]
  exact Fin.sum_univ_eq_sum_range (fun j => q^j * A (slice N m j) i l) _

lemma E_haar (hq : 0 ≤ q) (i l : Fin N) : E (haar N m hq) i l =
    ∑ j ∈ range (m+1), q^j * matrix (if j < m then 2^(j+1) else 2^j) i l := by
  simp only [haar,E_stack,E_scale, Real.sq_sqrt (pow_nonneg hq _),E_slice]
  exact Fin.sum_univ_eq_sum_range (fun j => q^j * matrix (if j < m then 2^(j+1) else 2^j) i l) _

lemma form_slice (hd : 2^m ∣ N) (hj : j ≤ m) (x : Fin N → ℝ) :
    form (A (slice N m j)) x = ‖layers m j (WithLp.toLp 2 x)‖ ^ 2 := by
  unfold slice
  split
  · next h =>
      have hd' := (pow_dvd_pow 2 (show j+1 ≤ m from h)).trans hd
      rw [layers_norm hd _ h, pow_succ] at *
      exact form_wave _ hd' _
  · next h =>
      rw [layers,ite_eq_right h]
      exact form_block _ ((pow_dvd_pow 2 hj).trans hd) _

lemma form_sum {I J : Type} [Fintype I] (s : Finset J) (c : J → ℝ)
    (F : J → I → I → ℝ) (x : I → ℝ) :
    form (fun i l => ∑ j ∈ s, c j * F j i l) x = ∑ j ∈ s, c j * form (F j) x := by
  simp only [form, mul_sum]
  rw [sum_comm (s := s)]
  exact sum_congr rfl fun _ _ => by
    rw [sum_comm (s := s)]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma form_haar (hd : 2^m ∣ N) (hq : 0 ≤ q) (x : Fin N → ℝ) :
    form (A (haar N m hq)) x = W m q (WithLp.toLp 2 x) := by
  have he : A (haar N m hq) = fun i l => ∑ j ∈ range (m+1), q^j * A (slice N m j) i l :=
    funext fun _ => funext (A_haar hq _)
  rw [he,form_sum _ _ (fun j => A (slice N m j)), W]
  exact sum_congr rfl fun j hj => by rw [form_slice hd (Nat.le_of_lt_succ (mem_range.mp hj))]

end SCSUpdate.SharpModel.Read
