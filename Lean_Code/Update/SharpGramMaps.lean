module

public import Lean_Code.Update.SharpGram

@[expose] public section

/-! Transformations of readings and their real Gram matrices. -/
noncomputable section
open Finset
open scoped ComplexConjugate
namespace SCSUpdate.SharpModel.Read
open SCSUpdate.Lattice Channels
variable {I J : Type} (R : Readings I) {t b : ℝ}

abbrev rescale (ht : 0 ≤ t) (hb : 0 < b) : Readings I where
  K := R.K
  ch k := {
    R.ch k with
    mass := b^2 * (R.ch k).mass
    pos := mul_pos (by positivity) (R.ch k).pos
    f g := t • (R.ch k).f g
    env g := t * (R.ch k).env g
    dom g := by
      rw [norm_smul,Real.norm_of_nonneg ht]
      exact mul_le_mul_of_nonneg_left ((R.ch k).dom _) ht }

variable (ht : 0 ≤ t) (hb : 0 < b)

include hb in
lemma root_mul (k : R.K) :
    (b^2 * (R.ch k).mass)^((2:ℝ)⁻¹) = b * (R.ch k).mass^((2:ℝ)⁻¹) := by
  rw [Real.mul_rpow (sq_nonneg _) (R.ch k).pos.le,← Real.rpow_two,Real.rpow_rpow_inv hb.le
    (by norm_num)]

lemma coeff_rescale (i : I) (z : R.Out) :
    (rescale R ht hb).coeff 2 i z = (↑(b*t) : ℂ) * R.coeff 2 i z := by
  simp only [Readings.coeff,rescale,root_mul R hb,Complex.real_smul,Complex.ofReal_mul]
  ring

lemma env_rescale (i : I) (z : R.Out) :
    (rescale R ht hb).envelope (fun _ => 1) 2 i z = b*t * R.envelope (fun _ => 1) 2 i z := by
  simp only [Readings.envelope,rescale,root_mul R hb]
  ring

lemma A_rescale (i j : I) : A (rescale R ht hb) i j = (b*t)^2 * A R i j := by
  rw [A,A,mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [coeff_rescale,coeff_rescale,map_mul,Complex.conj_ofReal]
  simp [Complex.mul_re,Complex.mul_im]
  ring

lemma E_rescale (i j : I) : E (rescale R ht hb) i j = (b*t)^2 * E R i j := by
  rw [E,E,mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [env_rescale,env_rescale]
  ring

abbrev scale (ht : 0 ≤ t) := rescale R ht zero_lt_one

@[simp] lemma A_scale (i j : I) : A (scale R ht) i j = t^2 * A R i j := by
  simpa only [one_mul] using A_rescale R ht zero_lt_one i j

@[simp] lemma E_scale (i j : I) : E (scale R ht) i j = t^2 * E R i j := by
  simpa only [one_mul] using E_rescale R ht zero_lt_one i j

lemma lower_peak [Nonempty I] {ε : ℝ} (he : 0 < ε) :
    ∃ T : Readings I, A T = A R ∧ E T = E R ∧ T.cost 2 = R.cost 2 ∧ T.peak ε := by
  obtain ⟨K,hK⟩ := (Set.finite_range (fun z : R.Out => (R.ch z.1).env z.2)).bddAbove
  let c := max 1 (K/ε)
  have hc : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let T := rescale R (inv_pos.mpr hc).le hc
  have ha : A T = A R := by
    funext i j
    unfold T
    rw [A_rescale,mul_inv_cancel₀ hc.ne',one_pow,one_mul]
  have heq : E T = E R := by
    funext i j
    unfold T
    rw [E_rescale,mul_inv_cancel₀ hc.ne',one_pow,one_mul]
  refine ⟨T,ha,heq,?_,?_⟩
  · let i := Classical.arbitrary I
    apply (sq_eq_sq₀ (T.cost_nonneg 2) (R.cost_nonneg 2)).mp
    rw [← E_diag _ i,← E_diag R i,heq]
  intro k g
  change c⁻¹ * (R.ch k).env g ≤ ε
  rw [inv_mul_le_iff₀ hc]
  exact (hK (Set.mem_range.mpr ⟨⟨k,g⟩,rfl⟩)).trans
    ((div_le_iff₀ he).mp (le_max_right _ _))


def silent : Readings I where
  K := R.K
  ch k := { R.ch k with f _ := 0, dom g := by simpa using R.env_nonneg k g }

@[simp] lemma A_silent (i j : I) : A (silent R) i j = 0 := by
  simp [A,Readings.coeff,silent]

@[simp] lemma E_silent (i j : I) : E (silent R) i j = E R i j := rfl

variable (g : J → I) (σ : J → ℝ) (hσ : ∀ i, |σ i| = 1)

abbrev pull (g : J → I) (σ : J → ℝ) (hσ : ∀ i, |σ i| = 1) : Readings J where
  K := R.K
  ch k := {
    G := (R.ch k).G
    f := (R.ch k).f
    env := (R.ch k).env
    dom := (R.ch k).dom
    mass := (R.ch k).mass
    pos := (R.ch k).pos
    a := (R.ch k).a ∘ g
    phase i := (σ i:ℂ) * (R.ch k).phase (g i)
    unit i := by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,hσ,(R.ch k).unit,one_mul] }

lemma pull_coeff (i : J) (z : R.Out) :
    (pull R g σ hσ).coeff 2 i z = (σ i:ℂ) * R.coeff 2 (g i) z := by
  simp only [pull,Readings.coeff, Function.comp_apply,Complex.real_smul]
  ring

@[simp] lemma A_pull (i j : J) :
    A (pull R g σ hσ) i j = σ i * σ j * A R (g i) (g j) := by
  rw [A,A,mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [pull_coeff,pull_coeff,map_mul,Complex.conj_ofReal]
  simp [Complex.mul_re,Complex.mul_im]
  ring

@[simp] lemma E_pull (i j : J) : E (pull R g σ hσ) i j = E R (g i) (g j) := rfl

end SCSUpdate.SharpModel.Read
