module

public import Lean_Code.Update.LatticeDecodeInput
public import Lean_Code.Update.LatticeBankInteger

@[expose] public section

/-!
# Physical output and evaluation at the origin
-/

noncomputable section
namespace SCSUpdate.Lattice
open Finset Sites
namespace Setup
variable {F : Scale} {s ε p H B : ℝ} (P : Setup F s ε) {r : ℕ}

lemma φ_small (hp : s ≤ p) :
    countNorm p (P.φ - Pi.single 0 1 : P.Arms → ℝ) ≤ 2 * ε := by
  have he : (P.φ - Pi.single 0 1 : P.Arms → ℝ) = fun z => if z = 0 then 0 else P.φ z := by
    funext z
    by_cases hz : z = 0 <;> simp [hz, P.φ_zero]
  rw [he]
  refine (P.product_small (I := P.K) hp (ZMod.card P.k).le).trans ?_
  linarith only [P.kτ]

lemma φ_bound (hp : Valid F s p) : countNorm p P.φ ≤ 2 := by
  have he := (congrArg (countNorm p)
    (sub_add_cancel P.φ (Pi.single 0 1))).ge.trans (countNorm_add_le (F.W.one_lt hp.covers).le _ _)
  rw [countNorm_unit (F.W.pos hp.covers)] at he
  linarith only [he, P.φ_small hp.lower, P.small]

lemma Q_local (hp : Valid F s p) (T : Finset P.Dims) (i : P.Dims) (x : P.Grid → ℝ) :
    countNorm p (P.Q (P.synth T i x)) ≤ 6 * countNorm p (P.mag p T i x) := by
  have hp0 := F.W.pos hp.covers
  by_cases hi : i ∈ T
  · let c := P.unpad x
    have hu : |∑ j, c j| ≤ countNorm p (P.mag p T i x) := by
      rw [mag, ite_eq_left hi]
      exact (P.M_read hp c).trans (P.unpad_norm hp0 (left (P.M p) P.Z x))
    have hc : countNorm p c ≤ 2 * countNorm p (P.mag p T i x) := P.unpad_mag hp hi x
    have h₁ := (mul_le_mul (P.small.trans (by norm_num : (1:ℝ)/100 ≤ 1))
      hc (countNorm_nonneg _ _) zero_le_one)
    rw [synth, ite_eq_left hi, LinearMap.comp_apply]
    have he := (congrArg (countNorm p)
      (add_sub_cancel_right (P.Q (P.fill c)) ((∑ j, c j) • P.φ))).ge.trans
        (countNorm_sub_le (F.W.one_lt hp.covers).le _ _)
    rw [countNorm_smul hp0, Real.norm_eq_abs] at he
    have h₂ := mul_le_mul hu (P.φ_bound hp) (countNorm_nonneg _ _) (countNorm_nonneg _ _)
    change countNorm p (P.Q (P.fill c)) ≤ _
    linarith only [he, h₁, h₂, P.Q_fill hp c]
  · rw [synth, mag, ite_eq_right hi, ite_eq_right hi, LinearMap.id_apply]
    exact (P.Q_norm hp _).trans (mul_le_mul (by norm_num) (P.restrict_norm hp0 x)
      (countNorm_nonneg _ _) (by norm_num))

lemma physical_bound (hp : Valid F s p) : P.PhysicalBound p := by
  intro r σ H x
  have h := P.entire hp σ H (fun _ => P.Q) (fun _ => 6) (fun _ => by norm_num)
    (fun T i v _ => P.Q_local hp T i v) x
  rw [prod_const, card_univ, Fintype.card_fin] at h
  exact h

def rawScalar : Op P.Col Unit where
  toFun x _ := ∑ j, P.μ x j
  map_add' x y := by funext i; simp [sum_add_distrib]
  map_smul' t x := by funext i; simp [mul_sum]

def readOrigin : Op P.Col Unit where
  toFun x _ := -(P.Q x 0)
  map_add' x y := by funext i; simp [add_comm]
  map_smul' t x := by funext i; simp

def effect : Op P.Array (P.Dims → Unit) := tensor (fun _ => P.rawScalar)
def atOrigin : Op P.Array (P.Dims → Unit) := tensor (fun _ => P.readOrigin)

def readFinal (r : ℕ) : Op (P.Input r) (Fin r) :=
  (LinearMap.funLeft ℝ ℝ (fun i => ((fun _ => ()),i))).comp (left P.effect (Fin r))

lemma countNorm_unit_type (hp : 0 < p) (x : Unit → ℝ) : countNorm p x = |x ()| := by
  simp [countNorm, Real.rpow_rpow_inv (abs_nonneg _) hp.ne']

lemma scalar_bound (hp : Valid F s p) (x : P.Col → ℝ) :
    countNorm p (P.rawScalar x) ≤ countNorm p (P.letter p .marked x) := by
  rw [countNorm_unit_type (F.W.pos hp.covers), letter, LinearMap.comp_apply, P.pad_norm (F.W.pos hp.covers)]
  exact P.M_read hp (P.μ x)

lemma effect_bound (hp : Valid F s p) (x : P.Array → ℝ) :
    countNorm p (P.effect x) ≤ countNorm p (P.face p univ x) := by
  have he := tensor_replace (d := F.d) (F.W.pos hp.covers) (fun _ => P.rawScalar)
    (fun _ => P.letter p .marked) (fun _ => 1) (fun _ => zero_le_one)
    (fun _ v => by rw [one_mul]; exact P.scalar_bound hp v) x
  rw [prod_const_one, one_mul] at he
  simpa only [effect, face, observe, faceWord, mem_univ, ite_true] using he

lemma readFinal_bound (hp : Valid F s p) (x : P.Input r → ℝ) :
    countNorm p (P.readFinal r x) ≤ countNorm p (left (P.face p univ) (Fin r) x) := by
  have hp0 := F.W.pos hp.covers
  have he := left_replace (H := Fin r) hp0 zero_le_one P.effect (P.face p univ) (fun v => by rw [one_mul]; exact P.effect_bound hp v) x
  rw [one_mul] at he
  exact (countNorm_fiber hp0 (left P.effect (Fin r) x) (fun _ => ())).trans he

lemma scalar_local (hp : Valid F s p) (T : Finset P.Dims) (i : P.Dims) (x : P.Grid → ℝ)
    (hx : P.correct T i x = x) :
    countNorm p (P.rawScalar (P.synth T i x)) ≤ countNorm p (P.mag p T i x) := by
  refine (P.scalar_bound hp _).trans ?_
  simpa only [faceWord, mem_univ, ite_true] using P.face_split_bound hp T univ i x hx

lemma error_local (hp : Valid F s p) (T : Finset P.Dims) (i : P.Dims) (x : P.Grid → ℝ)
    (hx : P.correct T i x = x) :
    countNorm p ((P.readOrigin - P.rawScalar) (P.synth T i x)) ≤
      7 * ε * countNorm p (P.mag p T i x) := by
  have hp0 := F.W.pos hp.covers
  have hε := P.ε_pos
  rw [countNorm_unit_type hp0]
  change |-(P.Q (P.synth T i x) 0) - (∑ j, P.μ (P.synth T i x) j)| ≤ _
  by_cases hi : i ∈ T
  · have he := (point_le_countNorm hp0 _ 0).trans (P.Q_fill hp (P.unpad x))
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, P.φ_zero, mul_one, Real.norm_eq_abs] at he
    rw [P.μ_synth hi, synth, ite_eq_left hi, LinearMap.comp_apply, ← neg_add', abs_neg]
    exact he.trans ((mul_le_mul_of_nonneg_left (P.unpad_mag hp hi x)
      (by positivity : 0 ≤ 2*ε)).trans
      ((le_of_eq (by ring : 2*ε*(2*countNorm p (P.mag p T i x)) =
        4*ε*countNorm p (P.mag p T i x))).trans
        (mul_le_mul_of_nonneg_right (by linarith) (countNorm_nonneg _ _))))
  · have he := P.μ_correct_out hi x
    rw [hx] at he
    rw [he, show ∑ j : P.K, (0 : P.K → ℝ) j = 0 by simp, sub_zero, abs_neg, synth, ite_eq_right hi, mag, ite_eq_right hi,
      LinearMap.id_apply]
    exact (P.Q_zero hp _).trans (mul_le_mul_of_nonneg_left (P.restrict_norm hp0 x) (by positivity))

def errorPart (T : Finset P.Dims) (i : P.Dims) :=
  if i ∈ T then P.readOrigin - P.rawScalar else P.rawScalar

lemma part_small (hp : Valid F s p) {T : Finset P.Dims} (hT : T.Nonempty)
    (σ : Fin r → ℝ) (H : ℝ) (x : P.Input r → ℝ) :
    countNorm p (left (tensor (P.errorPart T)) (Fin r) x) ≤
      numFaces F * (7*ε) * P.W σ p H x := by
  have he := P.ε_pos
  obtain ⟨i,hi⟩ := hT
  let C (j : P.Dims) : ℝ := if j = i then 7*ε else 1
  have hC (j : P.Dims) : 0 ≤ C j := by unfold C; split <;> positivity
  have hb (S : Finset P.Dims) (j : P.Dims) (v : P.Grid → ℝ) (hv : P.correct S j v = v) :
      countNorm p (P.errorPart T j (P.synth S j v)) ≤ C j * countNorm p (P.mag p S j v) := by
    by_cases hj : j ∈ T
    · rw [errorPart, ite_eq_left hj]
      exact (P.error_local hp S j v hv).trans (mul_le_mul_of_nonneg_right
        (by unfold C; split <;> linarith [P.small]) (countNorm_nonneg _ _))
    · have hji : j ≠ i := fun h => hj (h.symm ▸ hi)
      simp only [errorPart, hj, ite_false, C, hji, one_mul]
      exact P.scalar_local hp S j v hv
  have ha := P.entire hp σ H (P.errorPart T) C hC hb x
  have hu : ∏ j, C j = 7*ε := by simp [C]
  rwa [hu] at ha

lemma analytical_error (hp : Valid F s p) (σ : Fin r → ℝ) (H : ℝ) (x : P.Input r → ℝ) :
    countNorm p (left P.atOrigin (Fin r) x - left P.effect (Fin r) x) ≤
      (numFaces F)^2 * (7*ε) * P.W σ p H x := by
  have he : left P.atOrigin (Fin r) x =
      ∑ T, left (tensor (P.errorPart T)) (Fin r) x := by
    have hi := tensor_add (fun _ : P.Dims => P.readOrigin - P.rawScalar)
      (fun _ => P.rawScalar)
    simp only [sub_add_cancel] at hi
    funext j
    rw [atOrigin, hi, left_apply, LinearMap.sum_apply, Finset.sum_apply, Finset.sum_apply]
    rfl
  let f (T : Finset P.Dims) := left (tensor (P.errorPart T)) (Fin r) x
  have hf : f ∅ = left P.effect (Fin r) x := by
    have he : P.errorPart ∅ = fun _ => P.rawScalar := funext fun _ => by simp [errorPart]
    unfold f
    rw [he, effect]
  rw [he, ← hf, ← sum_erase_eq_sub (mem_univ ∅)]
  refine (countNorm_sum_le (F.W.one_lt hp.covers).le _ _).trans ?_
  have h₀ : 0 ≤ numFaces F * (7*ε) * P.W σ p H x := by
    have := P.ε_pos
    have := P.W_nonneg σ p H x
    unfold numFaces
    positivity
  refine (sum_le_card_nsmul _ _ _ (fun T hT => P.part_small hp
    (nonempty_iff_ne_empty.mpr (mem_erase.mp hT).1) σ H x)).trans ?_
  rw [nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) h₀).trans_eq (by
    unfold numFaces; ring)

def u (σ : Fin r → ℝ) (p : ℝ) := (Penalty.dual σ p).comp (P.readFinal r)

lemma u_bound [NeZero r] (hp : Valid F s p) {σ : Fin r → ℝ} (hs : ∀ i, |σ i| = 1)
    (H : ℝ) (x : P.Input r → ℝ) :
    |P.u σ p x| ≤ P.W σ p H x :=
  (Penalty.dual_bound σ p hs (F.W.one_lt hp.covers) _).trans
    ((P.readFinal_bound hp x).trans (P.face_le σ p H x _))

lemma readFinal_comm (A : Op (Fin r) (Fin r)) (x : P.Input r → ℝ) :
    A (P.readFinal r x) = P.readFinal r (right P.Array A x) := by
  have he := pair_comp (LinearMap.id : Op (P.Dims → Unit) (P.Dims → Unit)) A
    P.effect (LinearMap.id : Op (Fin r) (Fin r))
  rw [LinearMap.id_comp, LinearMap.comp_id] at he
  funext i
  exact congrFun (LinearMap.congr_fun he x) ((fun _ => ()),i)

lemma perp_estimate [NeZero r] (hp : Valid F s p) (σ : Fin r → ℝ) (hH : 0 < H)
    (x : P.Input r → ℝ) :
    countNorm p (Penalty.perp σ (P.readFinal r x)) ≤ H⁻¹ * P.W σ p H x := by
  have he := P.readFinal_bound hp (right P.Array (Penalty.penalty σ H) x)
  rw [← readFinal_comm, Penalty.penalty, LinearMap.smul_apply, countNorm_smul (F.W.pos hp.covers),
    Real.norm_of_nonneg hH.le] at he
  rw [le_inv_mul_iff₀ hH]
  exact he.trans (P.penalty_le σ p H x)

lemma origin_eq (x : P.Array → ℝ) (z : P.Dims → Unit) :
    P.atOrigin x z = (-1 : ℝ)^F.d * P.physical x 0 := by
  rw [atOrigin, tensor_apply, physical, tensor_apply, mul_sum]
  apply sum_congr rfl
  intro i _
  have he (j : P.Dims) : P.readOrigin (Pi.single (i j) 1) (z j) =
      (-1:ℝ) * P.Q (Pi.single (i j) 1) ((0 : P.Physical) j) := by
    rw [neg_one_mul]
    rfl
  simp only [he, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, mul_assoc]

lemma center_bound [NeZero r] (hp : Valid F s p) (σ : Fin r → ℝ) (hH : 0 < H)
    (x : P.Input r → ℝ) :
    (∑ l, |(-1:ℝ)^F.d * left P.physical (Fin r) x (0,l) -
      P.u σ p x * (r:ℝ)^(-(1/p)) * σ l|) ≤
      (r:ℝ) * ((numFaces F)^2 * (7*ε) + H⁻¹) * P.W σ p H x := by
  let v := P.readFinal r x
  have he (l : Fin r) :
      (-1:ℝ)^F.d * left P.physical (Fin r) x (0,l) - P.u σ p x * (r:ℝ)^(-(1/p)) * σ l =
        (left P.atOrigin (Fin r) x - left P.effect (Fin r) x) ((fun _ => ()),l) +
          Penalty.perp σ v l := by
    rw [Pi.sub_apply, left_apply P.atOrigin, origin_eq, Penalty.perp, LinearMap.sub_apply,
      LinearMap.id_apply, Pi.sub_apply, Penalty.along_dual σ p, Pi.smul_apply, smul_eq_mul,
      Penalty.direction, ← mul_assoc]
    have he : left P.effect (Fin r) x ((fun _ => ()),l) = v l := rfl
    rw [he, sub_add_sub_cancel]
    rfl
  simp_rw [he]
  have hp0 := F.W.pos hp.covers
  refine (sum_le_card_nsmul _ _ (((numFaces F)^2 * (7*ε) + H⁻¹) * P.W σ p H x)
    (fun l _ => ?_)).trans_eq ?_
  · rw [add_mul]
    exact (abs_add_le _ _).trans (add_le_add
      ((point_le_countNorm hp0 _ _).trans (P.analytical_error hp σ H x))
      ((point_le_countNorm hp0 _ _).trans (P.perp_estimate hp σ hH x)))
  · rw [card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

end Setup
end SCSUpdate.Lattice
