module

public import Lean_Code.Update.LatticeAuxInput
public import Lean_Code.Update.LatticeLocal
public import Lean_Code.Update.LatticeMeasure

@[expose] public section

/-! A measurement can be bounded by one comparison operator while decoding
a different one. This distinction is useful for the coarse readings. -/

noncomputable section
namespace SCSUpdate.Lattice
open Finset Sites Density
namespace Extra
open Readings

structure Tracks {I J : Type} [Fintype I] [Fintype J] (R : Readings I) (p C : ℝ)
    (A B : Op I J) : Prop where
  upper : ∀ x, countNorm p (R.read p x) ≤ C * countNorm p (extend A x)
  inverse : ∃ D : COp R.Out J, (∀ y, countNorm p (D y) ≤ C * countNorm p y) ∧
    D.comp (R.read p) = extend B

namespace Tracks
variable {I I' J J' : Type} [Fintype I] [Fintype I'] [Fintype J] [Fintype J']
  {R : Readings I} {S : Readings I'} {A B : Op I J} {A' B' : Op I' J'}
  {p C D : ℝ}

theorem of_observe (hp : 1 ≤ p) (hC : 0 ≤ C) (h : R.Observe p C A) :
    Tracks R p (2*C) A A :=
  ⟨h.upper_complex hp hC,(h.mono (by linarith : C ≤ 2*C)).inverse_complex⟩

theorem mono (h : Tracks R p C A B) (hcd : C ≤ D) : Tracks R p D A B := by
  obtain ⟨V,hV,he⟩ := h.inverse
  exact ⟨fun x => (h.upper _).trans (mul_le_mul_of_nonneg_right hcd (countNorm_nonneg _ _)),
    V,fun y => (hV _).trans (mul_le_mul_of_nonneg_right hcd (countNorm_nonneg _ _)),he⟩

theorem real_upper (h : Tracks R p C A B) (x : I → ℝ) :
    countNorm p (R.read p (lift x)) ≤ C * countNorm p (A x) := by
  simpa only [extend_lift,norm_lift] using h.upper (lift x)

theorem pair (hp : 0 < p) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (h : Tracks R p C A B) (h' : Tracks S p D A' B') :
    Tracks (R.pair S) p (C*D) (Lattice.pair A A') (Lattice.pair B B') := by
  obtain ⟨U,hu,hUr⟩ := h.inverse
  obtain ⟨V,hv,hVs⟩ := h'.inverse
  refine ⟨fun x => ?_, (ComplexOps.pair U V).comp
    (LinearMap.funLeft ℂ ℂ (R.pairEquiv S)), fun y => ?_, ?_⟩
  · have hh := ComplexOps.pair_replace hp hC hD _ _ _ _ h.upper h'.upper x
    rw [extend_pair, ← pair_read, countNorm_reindex] at hh
    exact hh
  · have hh := ComplexOps.pair_bound hp hC hD U V hu hv (fun z => y (R.pairEquiv S z))
    rw [countNorm_reindex] at hh
    exact hh
  · apply LinearMap.ext
    intro x
    change ComplexOps.pair U V (fun z => (R.pair S).read p x (R.pairEquiv S z)) = _
    rw [pair_read, ← LinearMap.comp_apply, ComplexOps.pair_comp, hUr, hVs, extend_pair]

theorem tensor {d : ℕ} [DecidableEq I] {U : Fin d → Readings I}
    {X Y : Fin d → Op I J} (hp : 0 < p) (hC : 0 ≤ C)
    (h : ∀ i, Tracks (U i) p C (X i) (Y i)) :
    Tracks (Readings.tensor U) p (C^d) (Lattice.tensor X) (Lattice.tensor Y) := by
  classical
  choose V hv he using fun i => (h i).inverse
  refine ⟨fun x => ?_, (ComplexOps.tensor V).comp
    (LinearMap.funLeft ℂ ℂ (tensorEquiv U)), fun y => ?_, ?_⟩
  · have hh := ComplexOps.tensor_replace hp (fun i => (U i).read p)
      (fun i => extend (X i)) (fun _ => C) (fun _ => hC) (fun i => (h i).upper) x
    rw [extend_tensor, ← tensor_read, countNorm_reindex, prod_const,card_univ,
      Fintype.card_fin] at hh
    exact hh
  · have hh := ComplexOps.tensor_bound hp V (fun _ => C) (fun _ => hC) hv
      (fun z => y (tensorEquiv U z))
    rw [countNorm_reindex, prod_const,card_univ,Fintype.card_fin] at hh
    exact hh
  · apply LinearMap.ext
    intro x
    change ComplexOps.tensor V (fun z => (Readings.tensor U).read p x (tensorEquiv U z)) = _
    rw [tensor_read, ← LinearMap.comp_apply, ComplexOps.tensor_comp]
    simp_rw [he,extend_tensor]

theorem extend_le (hp : 1 ≤ p) (hC : 0 ≤ C)
    (h : ∀ x, countNorm p (A x) ≤ C * countNorm p x) (v : I → ℂ) :
    countNorm p (extend A v) ≤ 2 * C * countNorm p v := by
  have hp0 := zero_lt_one.trans_le hp
  have h1 : countNorm p (re v) ≤ countNorm p v :=
    countNorm_mono hp0 fun i => Complex.abs_re_le_norm (v i)
  have h2 : countNorm p (im v) ≤ countNorm p v :=
    countNorm_mono hp0 fun i => Complex.abs_im_le_norm (v i)
  conv_lhs => rw [Readings.split v,map_add,map_smul,extend_lift,extend_lift]
  refine (countNorm_add_le hp _ _).trans ?_
  rw [countNorm_smul hp0,Complex.norm_I,one_mul,norm_lift,norm_lift,two_mul,add_mul]
  exact add_le_add ((h _).trans (mul_le_mul_of_nonneg_left h1 hC))
    ((h _).trans (mul_le_mul_of_nonneg_left h2 hC))

omit [Fintype I] [Fintype J] [Fintype J'] in
theorem extend_comp (A : Op I J) (V : Op J J') :
    (extend V).comp (extend A) = extend (V.comp A) := by
  apply LinearMap.ext
  intro x
  rw [Readings.split x, map_add,map_smul,map_add,map_smul,LinearMap.comp_apply,
    LinearMap.comp_apply,extend_lift,extend_lift,extend_lift,extend_lift,extend_lift,extend_lift]
  rfl

theorem post (h : Tracks R p C A B) (hp : 1 ≤ p) (hC : 0 ≤ C)
    (V : Op J J') (hv : ∀ x, countNorm p (V x) = countNorm p x) :
    Tracks R p (2*C) (V.comp A) (V.comp B) := by
  have hp0 := zero_lt_one.trans_le hp
  obtain ⟨M, hM, he⟩ := h.inverse
  refine ⟨fun x => ?_,(extend V).comp M,fun y => ?_,?_⟩
  · conv_lhs => rw [Readings.split x,map_add,map_smul]
    refine (countNorm_add_le hp _ _).trans ?_
    rw [countNorm_smul hp0, Complex.norm_I,one_mul,two_mul,add_mul]
    have hr := norm_re (V.comp A) hp0 x
    have hi := norm_im (V.comp A) hp0 x
    rw [LinearMap.comp_apply,hv] at hr hi
    exact add_le_add ((h.real_upper _).trans (mul_le_mul_of_nonneg_left hr hC))
      ((h.real_upper _).trans (mul_le_mul_of_nonneg_left hi hC))
  · have hl := extend_le (A := V) hp zero_le_one
      (fun x => (hv x).trans_le (one_mul _).symm.le) (M y)
    rw [mul_one] at hl
    rw [mul_assoc]
    exact hl.trans (mul_le_mul_of_nonneg_left (hM y) (by norm_num))
  · rw [LinearMap.comp_assoc,he,extend_comp]


theorem of_real (hp : 1 ≤ p) (hC : 0 ≤ C)
    (hu : ∀ x : I → ℝ, countNorm p (R.read p (lift x)) ≤ C * countNorm p (A x))
    (V : COp R.Out J) (hv : ∀ y, countNorm p (V y) ≤ 2 * C * countNorm p y)
    (he : ∀ x : I → ℝ, V (R.read p (lift x)) = lift (B x)) :
    Tracks R p (2*C) A B := by
  have hp0 := zero_lt_one.trans_le hp
  refine ⟨fun x => ?_,V,hv,?_⟩
  · conv_lhs => rw [Readings.split x,map_add,map_smul]
    refine (countNorm_add_le hp _ _).trans ?_
    rw [countNorm_smul hp0,Complex.norm_I,one_mul,two_mul,add_mul]
    exact add_le_add ((hu _).trans (mul_le_mul_of_nonneg_left (norm_re A hp0 x) hC))
      ((hu _).trans (mul_le_mul_of_nonneg_left (norm_im A hp0 x) hC))
  · apply LinearMap.ext
    intro x
    rw [Readings.split x, LinearMap.comp_apply, map_add,map_smul,map_add,map_smul,he,he,
      map_add,map_smul,extend_lift,extend_lift]

end Tracks

/-- A unit spike records one independent coordinate per group element. -/
def unitSensor (G : Type) [AddCommGroup G] [DecidableEq G] : Local.Sensor G G where
  m := 1
  pos := one_pos
  f := Pi.single 0 1
  env := Pi.single 0 1
  dom g := by simp [Pi.single_apply]; split <;> simp
  key := id

section Unit
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem unit_obs (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (p : ℝ) :
    (unitSensor G).bank.Observe p 1 LinearMap.id := by
  apply Local.Sensor.observe _ le_rfl
  intro x
  funext g
  simp [Local.Sensor.main,unitSensor,Pi.single_apply,sub_eq_zero,mul_ite]

theorem unit_env (p : ℝ) (x : G → ℝ) :
    countNorm p ((unitSensor G).bank.env (fun _ => 1) p x) = countNorm p x := by
  rw [Local.Sensor.env_norm]
  congr 1
  funext g
  simp [Local.Sensor.side,unitSensor,Pi.single_apply,sub_eq_zero,mul_ite]

theorem unit_peak (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] :
    (unitSensor G).bank.peak 1 := by
  apply Local.Sensor.peak_le
  simp [unitSensor,Pi.single_apply]

theorem unit_cost (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] {s : ℝ} (hs : 1 ≤ s) :
    (unitSensor G).bank.cost s ≤ 1 := by
  refine ((unitSensor G).cost_le hs).trans ?_
  simp [unitSensor, Pi.single_apply]

end Unit
end Extra
end SCSUpdate.Lattice
