module

public import Lean_Code.Update.SharpChoice
public import Lean_Code.Update.SharpModelCompare
public import Lean_Code.Update.SharpScalarSetup
public import Lean_Code.Update.SharpReflect

@[expose] public section

/-!
# Numerical choices for the finite Hilbert model

First choose the small range of geometric weights. The averaging count and
the guard amplitude can then depend on the fixed kernel order. The dimensions
are chosen last so that they absorb the remaining losses.
-/
noncomputable section
set_option autoImplicit false
open Matrix Finset
open scoped MatrixOrder Kronecker
namespace SCSUpdate.SharpModel
namespace Scales

def k (p : Scales) : ℕ := 2^p.d
def n (p : Scales) : ℕ := 2^(p.m-1)
def Q (p : Scales) : ℕ := 16 * (2*p.n)
def H (p : Scales) (i : ℕ) : ℕ := 2^(p.j i)
def A (p : Scales) (g : ℕ) : ℕ := 2^(p.l + g)
def guards (p : Scales) (g : ℕ) := Finset.Ico p.l (p.l + g)

variable (p : Scales)
theorem npos : 0 < p.n := by unfold n; positivity
theorem kpos : 0 < p.k := by unfold k; positivity
theorem hpos (i : ℕ) : 0 < p.H i := by unfold H; positivity
theorem apos (g : ℕ) : 0 < p.A g := by unfold A; positivity
instance : NeZero p.Q := ⟨by have := p.npos; unfold Q; positivity⟩
theorem epoch : 2*p.n = 2^p.m := by
  rw [n, ← pow_succ', Nat.sub_add_cancel (by have := p.hN; omega)]
theorem big : 2*p.n < p.Q := by have := p.npos; unfold Q; omega
theorem count (g : ℕ) : (p.guards g).card = g := by simp [guards]

structure Chosen (q t μ e : ℝ) (a s g : ℕ) : Prop where
  qlo : 8/9 ≤ q
  qhi : q < 1
  tlo : 1 < t
  thi : t ≤ 9/8
  qgap : 1-q ≤ μ
  tgap : t-1 ≤ μ
  order : 0 < a
  scales : 0 < s
  depth : 0 < g
  small : e ≤ 1
  short : p.l+g < p.m
  narrow : 16*a*p.w < 2*p.n
  index : ∀ i < s, 1 ≤ p.j i ∧ p.j i < p.m-1 ∧ p.l+g < p.j i ∧ 8*a*p.H i < 2*p.n
  proportion : (a:ℝ)*p.w / (2*p.n) ≤ μ
  ratio : (p.k:ℝ)/(2*p.n) ≤ e
  base : (1:ℝ)/(2^p.l : ℕ) < e
  weight : q^p.m * ((2*(p.n:ℝ))/p.k)^2 * ((2*(p.n:ℝ))/p.w)^2 ≤ e
  read : ((p.k:ℝ)/(2*p.n)) / (t^p.d * q^p.m) ≤ e
  decay : 1 / (q^p.m * p.w) ≤ e
  scales_ok : ∀ i < s, (p.k:ℝ) / p.H i ≤ e ∧
        ((p.A g:ℝ)) / (p.H i * q^p.m) ≤ e ∧
        p.k * ((p.H i:ℝ) / p.w)^(2*a) / q^p.m ≤ e ∧
        (∀ j < s, i < j → (p.H i:ℝ) / p.H j ≤ e)

theorem choose {μ : ℝ} (hμ : 0 < μ) :
    ∃ q t : ℝ, ∃ a : ℕ, 8/9 ≤ q ∧ q < 1 ∧ 1 < t ∧ t ≤ 9/8 ∧ 0 < a ∧
      ∀ s g : ℕ, 0 < s → 0 < g → ∀ e : ℝ, 0 < e → e ≤ 1 →
        ∃ p : Scales, p.Chosen q t μ e a s g := by
  obtain ⟨q,t,a,hq,hq',ht,ht',hqg,htg,ha,h⟩ := scaleSupply μ hμ
  refine ⟨q,t,a,hq,hq',ht,ht',ha,?_⟩
  intro s g hs hg e he he'
  obtain ⟨p,hp⟩ := h s g hs hg e he
  dsimp only at hp
  obtain ⟨hl,hw,hj,hu,hr,hb,hw',hd,hd',hi⟩ := hp
  refine ⟨p,hq,hq',ht,ht',hqg.le,htg.le,ha,hs,hg,he',hl,?_,?_,?_,?_,hb,?_,?_,hd'.le,?_⟩
  · rw [p.epoch]; exact hw
  · rw [p.epoch]; exact hj
  · have hh : (2*(p.n:ℝ)) = ((2^p.m:ℕ) : ℝ) := by exact_mod_cast p.epoch
    rw [hh]; exact hu.le
  · have hh : (2*(p.n:ℝ)) = ((2^p.m:ℕ) : ℝ) := by exact_mod_cast p.epoch
    rw [hh]; exact hr.le
  · have hh : (2*(p.n:ℝ)) = ((2^p.m:ℕ) : ℝ) := by exact_mod_cast p.epoch
    rw [hh]; exact hw'.le
  · have hh : (2*(p.n:ℝ)) = ((2^p.m:ℕ) : ℝ) := by exact_mod_cast p.epoch
    rw [hh]; exact hd.le
  · intro i hii
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hi i hii
    refine ⟨h₁.le, ?_, h₃.le, fun j hj hij => (h₄ j hj hij).le⟩
    rw [A, pow_add, Nat.cast_mul, mul_comm (((2^p.l:ℕ) : ℝ)), Nat.cast_pow, Nat.cast_ofNat]
    exact h₂.le


namespace Chosen
variable {p} {q t μ e : ℝ} {a s g : ℕ} (h : p.Chosen q t μ e a s g)
include h

theorem qpos : 0 < q := by linarith [h.qlo]

theorem profile : Scalar.ProfileBounds p.Q p.n a p.w (Scalar.profile p.Q p.n a p.w) := by
  apply Scalar.profile_bounds h.order p.hw
  have hh := h.narrow
  rw [Nat.mul_assoc] at hh
  omega

theorem sum_pos : 0 < ∑ i, Scalar.sample p.n (Scalar.profile p.Q p.n a p.w) i := by
  let i : Fin (2*p.n) := ⟨p.n, by have := p.npos; omega⟩
  have hp := p.npos
  have hn := h.narrow
  have hi : Scalar.profile p.Q p.n a p.w (Cycle.punctured p.Q p.n i) = 1 := by
    apply h.profile.inner
    rw [Cycle.punctured_valMin p.big]
    simp only [i, lt_self_iff_false, ite_false]
    rw [Nat.mul_assoc] at hn
    omega
  apply Finset.sum_pos'
  · intro j _
    rw [Scalar.sample_apply]
    exact mul_nonneg (by positivity) (h.profile.good _).1
  · exact ⟨i, mem_univ i, by rw [Scalar.sample_apply, hi, mul_one]; positivity⟩

theorem Hdiv (i : ℕ) (hi : i < s) : p.H i ∣ p.n :=
  pow_dvd_pow _ (h.index i hi).2.1.le

theorem Adiv : p.A g ∣ p.n := pow_dvd_pow _ (by have := h.short; omega : p.l+g ≤ p.m-1)
theorem AH (i : ℕ) (hi : i < s) : p.A g ∣ p.H i := pow_dvd_pow _ (h.index i hi).2.2.1.le

theorem short_scale (i : ℕ) (hi : i < s) : p.H i ≤ p.w := by
  have hw := p.hw
  have hp := h.qpos
  have hh := (h.scales_ok i hi).2.2.1.trans h.small
  rw [div_le_one (by positivity : 0 < q ^ p.m)] at hh
  have hk : (1:ℝ) ≤ p.k := by exact_mod_cast p.kpos
  have hr : ((p.H i:ℝ) / p.w)^(2*a) ≤ 1 :=
    (le_mul_of_one_le_left (by positivity) hk).trans (hh.trans (pow_le_one₀ hp.le h.qhi.le))
  by_contra! hbad
  have ht : 1 < (p.H i:ℝ) / p.w := (one_lt_div (by positivity : 0 < (p.w:ℝ))).mpr
    (by exact_mod_cast hbad)
  exact hr.not_gt (one_lt_pow₀ ht (by have := h.order; omega))

theorem length (hμ : 48*μ ≤ 1) (i : ℕ) (hi : i < s) :
    16*(2*a*p.w+p.H i) ≤ 2*p.n := by
  have hb : (48:ℝ) * (a*p.w) ≤ 2 * p.n := by
    have hh := h.proportion
    rw [div_le_iff₀ (by have := p.npos; positivity)] at hh
    linarith [mul_le_mul_of_nonneg_right hμ (by positivity : 0 ≤ 2*(p.n:ℝ))]
  have hc : 48 * (a * p.w) ≤ 2 * p.n := by exact_mod_cast hb
  have hd := le_mul_of_one_le_left (Nat.zero_le p.w) h.order
  rw [Nat.mul_assoc]
  have := h.short_scale i hi
  omega


theorem proportion_bound (i : ℕ) (hi : i < s) :
    40*(2*(a:ℝ)*p.w + p.H i)/(2*p.n) ≤ 120*μ := by
  have hn := p.npos
  have hw : (p.H i:ℝ) ≤ a * (p.w:ℝ) :=
    by exact_mod_cast ((h.short_scale i hi).trans (le_mul_of_one_le_left (Nat.zero_le p.w) h.order))
  have hh := h.proportion
  rw [div_le_iff₀ (by positivity)] at hh ⊢
  linarith

theorem gaps (he : e ≤ 1/2) (i j : ℕ) (hij : i < j) (hj : j < s) :
    2*p.H i ≤ p.H j ∧ (p.H i:ℝ)/p.H j ≤ e := by
  have hh := (h.scales_ok i (hij.trans hj)).2.2.2 j hj hij
  refine ⟨?_,hh⟩
  have hu := hh.trans he
  rw [div_le_iff₀ (by have := p.hpos j; positivity)] at hu
  exact_mod_cast (show 2*(p.H i:ℝ) ≤ p.H j by linarith)

theorem Hnested (he : e ≤ 1/2) (i j : ℕ) (hij : i ≤ j) (hj : j < s) : p.H i ∣ p.H j := by
  rcases hij.eq_or_lt with rfl | hij
  · exact dvd_refl _
  have hu := (h.gaps he i j hij hj).1
  apply pow_dvd_pow
  exact (pow_le_pow_iff_right₀ (by decide : (1:ℕ) < 2)).mp (by
    change p.H i ≤ p.H j
    omega)

variable {r : ℕ} (sign : Fin r → ℝ) (hsign : ∀ i, sign i = 1 ∨ sign i = -1)
    (hr : 0 < r) {B T J : ℝ} (hB : 1 ≤ B) (hT : 1 ≤ T) (hJ : 1 ≤ J)

def config : Config p.k p.n r p.Q where
  hn := p.npos
  hk := p.kpos
  hr := hr
  period := rfl
  m := p.m
  d := p.d
  m2 := p.hN
  sites := p.epoch
  labels := rfl
  q := q
  p := t
  qlo := h.qlo
  qhi := h.qhi
  plo := h.tlo
  phi := h.thi
  sign := sign
  signs := hsign
  b := Scalar.sample p.n (Scalar.profile p.Q p.n a p.w)
  norm_b := h.profile.sample_norm p.npos
  bsum := h.sum_pos
  scales := p.guards g
  nonempty := Finset.card_pos.mp (by rw [p.count]; exact h.depth)
  subset := by
    intro i hi
    have := (mem_Ico.mp hi).2
    exact mem_range.mpr (this.trans h.short)
  B := B
  H := J
  T := T
  Bpos := hB
  Hpos := hJ
  Tpos := hT

local notation "F" => h.config sign hsign hr hB hT hJ

theorem close {y : ℝ} (hy : 0 ≤ y) (hu : 4*μ ≤ y^2) :
    ‖(F).b - Scalar.level p.n‖ ≤ y := by
  apply le_of_sq_le_sq _ hy
  refine (h.profile.sample_close p.big).trans ?_
  rw [mul_assoc, mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left h.proportion (by norm_num : (0:ℝ) ≤ 4)).trans hu

theorem setup : (F).AxisSetup p.H s a p.w (p.A g) e where
  ha := h.order
  hs := h.scales
  hw := p.hw
  hsmall := h.narrow
  shape := rfl
  guard := by
    have hg := h.depth
    refine ⟨p.l+g-1, by rw [A, Nat.sub_add_cancel (by omega)], ?_⟩
    intro i hi
    have := (mem_Ico.mp hi).2
    omega
  divides := h.Adiv
  scale i hi := ⟨p.hpos i, (h.index i hi).2.2.2⟩
  sparsity i hi := (h.scales_ok i hi).1
  ratio i hi := (h.scales_ok i hi).2.1
  flat i hi := (h.scales_ok i hi).2.2.1
  decay := h.decay
  center := (F).lambda_le


theorem guardMin : ∀ i ∈ (F).scales, (2^p.l : ℕ) ≤ 2^(i+1) := by
  intro i hi
  exact pow_le_pow_right₀ (by norm_num) ((mem_Ico.mp hi).1.trans (Nat.le_succ i))

theorem smallConfig {γ : ℝ} (hg : 0 < γ) (hg' : γ ≤ 1/10000) (hμ : μ ≤ γ)
    (hu : 4*μ ≤ γ^2) (ht : T^2 / g ≤ γ) (hv : (1+J^2+B^2)*e ≤ γ) :
    (F).Small γ := by
  refine ⟨hg,hg',h.qgap.trans hμ,h.tgap.trans hμ,h.close _ _ _ _ _ _ hg.le hu,?_,?_⟩
  · change T^2 / ((p.guards g).card:ℝ) ≤ γ
    rwa [p.count]
  · change (1+J^2+B^2)*(((p.k:ℝ)/(2*p.n))/t^p.d)/q^p.m ≤ γ
    rw [mul_div_assoc]
    refine le_trans ?_ hv
    rw [show (p.k:ℝ) / (2*p.n) / t^p.d / q^p.m = (p.k:ℝ)/(2*p.n)/(t^p.d*q^p.m) by ring]
    exact mul_le_mul_of_nonneg_left h.read (by positivity)


theorem test {ω : ℝ} (hω : 0 < ω) (ht : 100*T^2*e ≤ ω/4) :
    ∃ x, (F).u x = 1 ∧ (F).V x ≤ 1 + ω := by
  have hn := p.npos
  have hk := p.kpos
  have hw := p.hw
  have hq := h.qpos
  have he : 0 ≤ e := (by positivity : 0 ≤ (1 : ℝ) / (2 ^ p.l : ℕ)).trans h.base.le
  apply (F).exists_test hω
  · have hh := h.profile.weight_bound p.epoch h.order hw h.narrow h.qlo
    refine (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans ?_
    have hj : 100*e ≤ ω/4 := (mul_le_mul_of_nonneg_right
      (by nlinarith : 100 ≤ 100*T^2) he).trans ht
    exact (show (2*(p.n:ℝ)/p.k)^2 *
      (100 * q^p.m * (2*(p.n:ℝ)/p.w)^2) =
      100*(q^p.m * (2*(p.n:ℝ)/p.k)^2 * (2*(p.n:ℝ)/p.w)^2) by ring).trans_le
        ((mul_le_mul_of_nonneg_left h.weight (by norm_num)).trans hj)
  · have heven : Even p.Q := by unfold Q; exact ⟨16*p.n,by ring⟩
    have hh := h.profile.guards_bound heven p.epoch p.hN (F).subset T
    refine (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans ?_
    have hd : 1 / (p.w:ℝ) ≤ q ^ p.m := by
      have hw' := h.decay.trans h.small
      rw [div_le_one (by positivity)] at hw'
      exact (div_le_iff₀ (by positivity)).mpr hw'
    have hlen : 1 ≤ 2*(p.n:ℝ) := by exact_mod_cast (show 1 ≤ 2*p.n by omega)
    have hle : (1:ℝ) / (p.w:ℝ)^2 ≤ q^p.m * (2*(p.n:ℝ)/p.w)^2 := by
      rw [div_pow, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by
        have hwide : (p.w:ℝ) ≤ 2*p.n := by
          exact_mod_cast ((le_mul_of_one_le_left (Nat.zero_le p.w)
            (by have := h.order; omega : 1 ≤ 16*a)).trans h.narrow.le)
        have hw₁ : 1 ≤ q^p.m * p.w := (div_le_iff₀ (by positivity)).mp hd
        exact hw₁.trans (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))) (sq_nonneg _)
    calc
      _ = 100*T^2 * ((2*(p.n:ℝ)/p.k)^2 * (1/(p.w:ℝ)^2)) := by ring
      _ ≤ 100*T^2 * ((2*(p.n:ℝ)/p.k)^2 * (q^p.m * (2*(p.n:ℝ)/p.w)^2)) := by gcongr
      _ ≤ 100*T^2 * e := by
        rw [mul_left_comm ((2*(p.n:ℝ)/p.k)^2), ← mul_assoc (q^p.m)]
        exact mul_le_mul_of_nonneg_left h.weight (by positivity)
      _ ≤ _ := ht

end Chosen
end Scales
end SCSUpdate.SharpModel
