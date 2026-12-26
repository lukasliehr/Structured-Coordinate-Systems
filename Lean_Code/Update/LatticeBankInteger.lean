module

public import Lean_Code.Update.LatticeBankLayout
public import Lean_Code.Update.LatticeSites

@[expose] public section

/-! No-wrap integer embeddings of the single bank. The lift uses the
signed representatives on the padded period, followed by a rational
linear functional and one common denominator. -/
noncomputable section
set_option autoImplicit false

open Finset
open scoped ENNReal Topology
namespace SCSUpdate.Lattice
open Density Channels
open Classical

variable {r m : ℕ}


theorem finite_integer_embedding {I V : Type} [Fintype I] [AddCommGroup V] [Module ℚ V]
    {f : I → V} (hf : Function.Injective f) :
    ∃ e : I → ℝ, Function.Injective e ∧ (∀ i, ∃ t : ℤ, e i = t) ∧
      (∀ i, f i = 0 → e i = 0) ∧
      (∀ i j k, f i = f j + f k → e i = e j + e k) := by
  let J := {a : I × I // a.1 ≠ a.2}
  let v (a : J) := f a.val.1 - f a.val.2
  obtain ⟨ℓ,hℓ⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℚ) v
    (fun a => sub_ne_zero.mpr (hf.ne a.property))
  let D := ∏ i, (ℓ (f i)).den
  have hd : 0 < D := prod_pos fun i _ => Rat.den_pos _
  let y (i : I) := (D : ℚ) * ℓ (f i)
  refine ⟨fun i => (y i : ℝ), ?_, ?_, ?_, ?_⟩
  · intro i j he
    have hu : y i = y j := Rat.cast_injective he
    have hv : ℓ (f i) = ℓ (f j) := mul_left_cancel₀ (by positivity : (D : ℚ) ≠ 0) hu
    by_contra hij
    apply hℓ ⟨(i,j), hij⟩
    exact (map_sub ℓ _ _).trans (sub_eq_zero.mpr hv)
  · intro i
    obtain ⟨t,ht⟩ := dvd_prod_of_mem (fun j => (ℓ (f j)).den) (mem_univ i)
    refine ⟨(t : ℤ) * (ℓ (f i)).num, ?_⟩
    have he : y i = (t : ℚ) * ((ℓ (f i)).num : ℚ) := by
      unfold y D
      rw [ht, Nat.cast_mul, mul_comm _ (t : ℚ), mul_assoc, Rat.den_mul_eq_num]
    dsimp only
    rw [he]
    push_cast
    rfl
  · intro i hi
    simp [y,hi]
  · intro i j k h
    simp [y, h, mul_add]

namespace Sites

variable {n a : ℕ} [NeZero n] [NeZero a] {I K : Type} [Fintype I] [Fintype K]

theorem val_add_small {x y : Line n a}
    (hx : x.valMinAbs.natAbs ≤ radius n a)
    (hy : y.valMinAbs.natAbs ≤ 2 * radius n a) :
    (x+y).valMinAbs = x.valMinAbs + y.valMinAbs := by
  have := radius_pos n a
  rw [ZMod.valMinAbs_spec, Int.cast_add, ZMod.coe_valMinAbs, ZMod.coe_valMinAbs, Set.mem_Ioc]
  have hx' : |x.valMinAbs| ≤ (radius n a : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hx
  have hy' : |y.valMinAbs| ≤ (2 * radius n a : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hy
  rw [abs_le] at hx' hy'
  rw [show (size n a : ℤ) = 8 * (radius n a : ℤ) by simp [size]]
  exact ⟨rfl, by omega⟩

theorem integer_placement (I K : Type) [Fintype I] [Fintype K] (n a : ℕ) [NeZero n] [NeZero a] :
    ∃ e : (I → K → Line n a) → ℝ, Function.Injective e ∧ (∀ x, ∃ t : ℤ, e x = t) ∧
      e 0 = 0 ∧ ∀ x y, (∀ i k, (x i k).valMinAbs.natAbs ≤ radius n a) →
        (∀ i k, (y i k).valMinAbs.natAbs ≤ 2 * radius n a) → e (x+y) = e x + e y := by
  let f (z : I → K → Line n a) (i : I) (k : K) := ((z i k).valMinAbs : ℚ)
  have hi : Function.Injective f := by
    intro x y he
    funext i k
    exact ZMod.injective_valMinAbs (Int.cast_inj (α := ℚ) |>.mp (congrFun (congrFun he i) k))
  obtain ⟨e,he,ht,h0,ha⟩ := finite_integer_embedding hi
  refine ⟨e, he, ht, h0 0 ?_, fun x y hx hy => ha (x+y) x y ?_⟩
  · funext i k
    simp [f]
  · funext i k
    simp only [f, Pi.add_apply, val_add_small (hx i k) (hy i k), Int.cast_add]

/-- Every single-axis marker fits the radius and every nonzero point
of the product kernel lies in twice the radius. -/
def axisMarker (u : I → K × Site n a) (i : I) : K → Line n a :=
  Pi.single (u i).1 (position (u i).2)

omit [Fintype I] [Fintype K] in
theorem axisMarker_small (u : I → K × Site n a) (i : I) (k : K) :
    (axisMarker u i k).valMinAbs.natAbs ≤ radius n a := by
  by_cases h : k = (u i).1
  · rw [axisMarker, h, Pi.single_eq_same, position_val]
    exact digit_bound _
  · simp [axisMarker, Pi.single_eq_of_ne h]

omit [Fintype I] [Fintype K] in
theorem axisMarker_inj : Function.Injective (axisMarker (I := I) (K := K) (n := n) (a := a)) := by
  intro u v he
  funext i
  have h := congrFun (congrFun he i) (u i).1
  simp only [axisMarker, Pi.single_eq_same] at h
  have hh : (u i).1 = (v i).1 := by
    by_contra hn
    rw [Pi.single_eq_of_ne hn] at h
    exact position_ne_zero _ h
  rw [hh, Pi.single_eq_same] at h
  exact Prod.ext hh (position_inj h)

omit [Fintype I] [Fintype K] in
theorem axisMarker_ne [Nonempty I] (u : I → K × Site n a) : axisMarker u ≠ 0 := by
  intro he
  let i := Classical.arbitrary I
  have hz := congrFun (congrFun he i) (u i).1
  simp only [axisMarker, Pi.single_eq_same, Pi.zero_apply] at hz
  exact position_ne_zero _ hz

theorem bank_placement (I K : Type) [Fintype I] [Fintype K] {H : ℕ}
    (hh : H ≤ 2 * radius n a) (hH : 0 < H) :
    ∃ e : (I → K → Line n a) → ℝ, Function.Injective e ∧ e 0 = 0 ∧
      ∀ (u : I → K × Site n a) z, (∏ i, ∏ k, Kernel.coeff H (z i k)) ≠ 0 →
        e (axisMarker u + z) = e (axisMarker u) + e z := by
  obtain ⟨e,he,_,h0,hadd⟩ := integer_placement I K n a
  refine ⟨e,he,h0,fun u z hz => hadd _ _ (axisMarker_small u) ?_⟩
  intro i k
  have hsize : 2*H < size n a := by unfold size; have := radius_pos n a; omega
  have hv : Kernel.coeff H (z i k) ≠ 0 := fun h =>
    hz (prod_eq_zero (mem_univ i) (prod_eq_zero (mem_univ k) h))
  exact (Kernel.coeff_support hsize hH _ hv).trans hh

end Sites
end SCSUpdate.Lattice
