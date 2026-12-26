module

public import Lean_Code.Update.LatticeAuxWords

@[expose] public section

/-! A single spike retains the list-entry coordinate. For the special
penalty row use the cyclic identity-minus-average kernel and move the list
signs into the phases. The envelope is independent of the list. -/

noncomputable section
namespace SCSUpdate.Lattice
open Finset Sites Density
namespace Extra
variable {m r d : ℕ} [NeZero r] {p H : ℝ}

abbrev pull {I J : Type} (R : Readings I) (f : J → I) : Readings J where
  K := R.K
  ch k := {
    G := (R.ch k).G
    f := (R.ch k).f
    env := (R.ch k).env
    dom := (R.ch k).dom
    mass := (R.ch k).mass
    pos := (R.ch k).pos
    a := (R.ch k).a ∘ f
    phase := (R.ch k).phase ∘ f
    unit j := (R.ch k).unit (f j) }

abbrev select {I : Type} (R : Readings (Fin m × I)) (j : Fin m) :=
  pull R (Prod.mk j)

omit [NeZero r] in
theorem signs_unit (A : SignedList r) (i : Fin r) : |A.sign i| = 1 := by
  rcases A.signs i with h|h <;> simp [h]

def impulse (r : ℕ) [NeZero r] (t : Fin r) : ℝ := if t = 0 then 1 else 0

def majorant (r : ℕ) [NeZero r] (H : ℝ) (t : Fin r) : ℝ :=
  H * (impulse r t + (r:ℝ)⁻¹)

theorem majorant_nonneg (hH : 1 ≤ H) (t : Fin r) : 0 ≤ majorant r H t := by
  unfold majorant impulse
  have hh := zero_le_one.trans hH
  split <;> positivity

theorem majorant_sum (r : ℕ) [NeZero r] (H : ℝ) : ∑ t, majorant r H t = 2*H := by
  simp only [majorant,impulse,← mul_sum,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne r) : (r:ℝ) ≠ 0)]
  ring

def penSensor (r : ℕ) [NeZero r] (hH : 1 ≤ H) : Local.Sensor (Fin r) (Fin r) where
  m := 1
  pos := one_pos
  f t := H * (impulse r t - (r:ℝ)⁻¹)
  env := majorant r H
  dom t := by
    have hh := zero_le_one.trans hH
    have hi : 0 ≤ impulse r t := by unfold impulse; split <;> norm_num
    rw [abs_mul, abs_of_nonneg hh]
    exact mul_le_mul_of_nonneg_left (by
      simpa only [abs_of_nonneg hi,abs_of_nonneg (by positivity : 0 ≤ (r:ℝ)⁻¹)] using
        abs_sub (impulse r t) (r:ℝ)⁻¹) hh
  key := id

abbrev penalty (A : Fin m → SignedList r) (hH : 1 ≤ H) : Readings (Fin m × Fin r) where
  K := Unit
  ch _ := {
    G := Fin r
    f t := (penSensor r hH).f t
    env := majorant r H
    dom t := by rw [Complex.norm_real,Real.norm_eq_abs]; exact (penSensor r hH).dom _
    mass := 1
    pos := one_pos
    a := Prod.snd
    phase z := (A z.1).sign z.2
    unit z := by rw [Complex.norm_real,Real.norm_eq_abs,signs_unit] }

theorem penalty_cost (A : Fin m → SignedList r) (hH : 1 ≤ H) {s : ℝ} (hs : 1 ≤ s) :
    (penalty A hH).cost s ≤ 2*H := by
  change (penSensor r hH).bank.cost s ≤ _
  refine ((penSensor r hH).cost_le hs).trans ?_
  change (1:ℝ) ^ s⁻¹ * (∑ t, majorant r H t) ≤ _
  rw [Real.one_rpow,one_mul,majorant_sum]

theorem penalty_peak (A : Fin m → SignedList r) (hH : 1 ≤ H) :
    (penalty A hH).peak (2*H) :=
  (penSensor r hH).peak_le (majorant_sum r H).le

theorem penalty_env (A : Fin m → SignedList r) (hH : 1 ≤ H) (hp : 1 ≤ p)
    (j : Fin m) (x : Fin r → ℝ) :
    countNorm p ((select (penalty A hH) j).env (fun _ => 1) p x) ≤ 2*H * countNorm p x := by
  change countNorm p ((penSensor r hH).bank.env (fun _ => 1) p x) ≤ _
  rw [Local.Sensor.env_norm]
  have h : (penSensor r hH).side (fun _ => 1) p x = Local.roll (majorant r H) x := by
    funext g; simp [Local.Sensor.side,penSensor,Local.roll]
  rw [h]
  refine (Local.roll_bound hp _ _).trans_eq ?_
  simp only [abs_of_nonneg (majorant_nonneg hH _),majorant_sum]

theorem penalty_read (A : Fin m → SignedList r) (hH : 1 ≤ H) (j : Fin m) (p : ℝ)
    (x : Fin r → ℝ) (g : Fin r) :
    (select (penalty A hH) j).read p (Readings.lift x) ⟨(),g⟩ =
      ((A j).sign g:ℂ) * (Penalty.penalty (A j).sign H x g : ℂ) := by
  have hs : (A j).sign g * (A j).sign g = 1 :=
    by rw [← sq,← sq_abs,signs_unit,one_pow]
  let S := (r:ℝ)⁻¹ * ∑ i, (A j).sign i * x i
  have he : ∑ i, (A j).sign i * x i * (H * (impulse r (g-i) - (r:ℝ)⁻¹)) =
      (A j).sign g * (Penalty.penalty (A j).sign H x g) := by
    change _ = _ * (H * (x g - (A j).sign g * S))
    simp only [impulse,sub_eq_zero,mul_sub,mul_ite,mul_zero,mul_one,sum_sub_distrib,
      sum_ite_eq,mem_univ,ite_true,← sum_mul]
    unfold S
    linear_combination H * ((r:ℝ)⁻¹ * ∑ i, (A j).sign i * x i) * hs
  rw [← Complex.ofReal_mul,← he,Complex.ofReal_sum]
  change ∑ i, (x i:ℂ) * ((1:ℝ)^p⁻¹ • (((A j).sign i:ℂ) *
    ((H * (impulse r (g-i) - (r:ℝ)⁻¹):ℝ):ℂ))) = _
  rw [Real.one_rpow]
  exact sum_congr rfl fun i _ => by rw [one_smul]; push_cast; ring

theorem penalty_obs (A : Fin m → SignedList r) (hH : 1 ≤ H) (hp : 0 < p) (j : Fin m) :
    (select (penalty A hH) j).Observe p 1 (Penalty.penalty (A j).sign H) := by
  let R := select (penalty A hH) j
  let e : Fin r ≃ R.Out := (penSensor r hH).idx
  let D : COp R.Out (Fin r) :=
    (MeasureSite.times (fun g => ((A j).sign g : ℂ))).comp (LinearMap.funLeft ℂ ℂ e)
  have he (x : Fin r → ℝ) (g : Fin r) : R.read p (Readings.lift x) (e g) =
      ((A j).sign g:ℂ) * (Penalty.penalty (A j).sign H x g : ℂ) := penalty_read A hH j p x g
  refine ⟨fun x => ?_,D, fun y => ?_,fun x => ?_⟩
  · change countNorm p (R.read p (Readings.lift x)) ≤ _
    rw [← countNorm_reindex p e,one_mul]
    refine countNorm_mono hp fun g => ?_
    rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,signs_unit,one_mul,Complex.norm_real]
  · rw [← countNorm_reindex p e y,one_mul]
    refine countNorm_mono hp fun g => ?_
    change ‖((A j).sign g:ℂ) * y (e g)‖ ≤ _
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,signs_unit,one_mul]
  · funext g
    change ((A j).sign g:ℂ) * R.read p (Readings.lift x) (e g) = _
    rw [he,← mul_assoc,← Complex.ofReal_mul]
    have hs : (A j).sign g * (A j).sign g = 1 := by rw [← sq,← sq_abs,signs_unit,one_pow]
    rw [hs,Complex.ofReal_one,one_mul]


def plain (m r : ℕ) [NeZero r] : Readings (Fin m × Fin r) :=
  pull (unitSensor (Fin r)).bank Prod.snd

def entry (A : Fin m → SignedList r) (hH : 1 ≤ H) : Aux d → Readings (Fin m × Fin r)
  | .inr (.inr (.inl _)) => penalty A hH
  | _ => plain m r

variable (A : Fin m → SignedList r) (hH : 1 ≤ H) (u : Aux d)

theorem entry_cost {s : ℝ} (hs : 1 ≤ s) : (entry A hH u).cost s ≤ 2*H := by
  have hh : (plain m r).cost s ≤ 2*H := (unit_cost (Fin r) hs).trans (by linarith)
  rcases u with _|_|_|_ <;> first | exact hh | exact penalty_cost A hH hs

theorem entry_peak : (entry A hH u).peak (2*H) := by
  have hh : (plain m r).peak (2*H) :=
    fun k g => (unit_peak (Fin r) k g).trans (by linarith)
  rcases u with _|_|_|_ <;> first | exact hh | exact penalty_peak A hH

theorem entry_obs (hp : 1 ≤ p) (j : Fin m) :
    Tracks (select (entry A hH u) j) p 2 (factor (A j).sign H u) (factor (A j).sign H u) := by
  rw [← mul_one (2:ℝ)]
  apply Tracks.of_observe hp zero_le_one
  rcases u with _|_|_|_ <;>
    first | exact unit_obs (Fin r) _ | exact penalty_obs A hH (zero_lt_one.trans_le hp) j

theorem entry_env (hp : 1 ≤ p) (j : Fin m) (x : Fin r → ℝ) :
    countNorm p ((select (entry A hH u) j).env (fun _ => 1) p x) ≤ 2*mult H u * countNorm p x := by
  have hh : countNorm p ((unitSensor (Fin r)).bank.env (fun _ => 1) p x) ≤ 2*1 * countNorm p x :=
    (unit_env _ _).trans_le (le_mul_of_one_le_left (countNorm_nonneg _ _) (by norm_num))
  rcases u with _|_|_|_ <;> first | exact hh | exact penalty_env A hH hp j x

end Extra
end SCSUpdate.Lattice
