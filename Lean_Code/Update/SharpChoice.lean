module

public import Lean_Code.Update.SharpNumbers

@[expose] public section

/-! Simultaneous choice of dyadic dimensions, guards and convolution scales.
The exponents have a common slack of at least n, with 2⁻ⁿ below the
requested tolerance. The two geometric weights are fixed in advance. -/
noncomputable section
open Filter
open scoped Topology
namespace SCSUpdate.SharpModel
namespace Scales

lemma base {μ : ℝ} (hμ : 0 < μ) :
    ∃ (h : ℕ) (c : ℝ), 2 ≤ h ∧ c^h = 2 ∧ 1 < c ∧
      8/9 ≤ c⁻¹ ∧ c⁻¹ < 1 ∧ 1 < c^2 ∧ c^2 ≤ 9/8 ∧ 1-c⁻¹ < μ ∧ c^2-1 < μ := by
  let c (n : ℕ) := (2:ℝ)^((n:ℝ)⁻¹)
  have hc : Tendsto c atTop (𝓝 1) := by
    have hh := ((Real.continuous_const_rpow (by norm_num : (2:ℝ) ≠ 0)).tendsto 0).comp
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    simpa [Function.comp_def,c] using hh
  have hd := hc.inv₀ (by norm_num : (1:ℝ) ≠ 0)
  have hg := hc.pow 2
  obtain ⟨h,hh,hd₁,hd₂,hg₁,hg₂⟩ := ((eventually_ge_atTop (2:ℕ)).and
    ((hd.eventually (lt_mem_nhds (by norm_num : (8:ℝ)/9 < 1⁻¹))).and
    ((hd.eventually (lt_mem_nhds (show 1-μ < 1⁻¹ by simpa using hμ))).and
    ((hg.eventually (gt_mem_nhds (by norm_num : (1:ℝ)^2 < 9/8))).and
      (hg.eventually (gt_mem_nhds (show (1:ℝ)^2 < 1+μ by simpa using hμ))))))).exists
  have hpos : 0 < h := by omega
  have h1 : 1 < c h := Real.one_lt_rpow (by norm_num) (by positivity)
  exact ⟨h,c h,hh,Real.rpow_inv_natCast_pow (by norm_num) hpos.ne',h1,hd₁.le,inv_lt_one_of_one_lt₀ h1,
    one_lt_pow₀ h1 (by decide),hg₁.le,by linarith,by linarith⟩

lemma ratio {n i j : ℕ} {ε : ℝ} (he : 1/(2:ℝ)^n < ε) (h : i+n ≤ j) :
    (2:ℝ)^i / (2:ℝ)^j < ε := by
  refine lt_of_le_of_lt ?_ he
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) h

lemma narrow {m n L : ℕ} (hm : L ≤ m) (hL : 16*n < 2^L) :
    16*n*2^(m-L) < 2^m := by
  have hh := Nat.mul_lt_mul_of_pos_right hL (by positivity : 0 < 2^(m-L))
  rwa [← pow_add,Nat.add_sub_of_le hm] at hh

lemma proportion {m n L : ℕ} {μ : ℝ} (hm : L ≤ m) (hμ : 0 < μ)
    (hL : (n:ℝ)/μ < 2^L) : (n:ℝ)*2^(m-L) / 2^m < μ := by
  rw [div_lt_iff₀ (by positivity)]
  have hh := mul_lt_mul_of_pos_right ((div_lt_iff₀ hμ).mp hL)
    (by positivity : (0:ℝ) < 2^(m-L))
  rwa [mul_comm _ μ,mul_assoc,← pow_add,Nat.add_sub_of_le hm] at hh


lemma weight {m d : ℕ} {c : ℝ} (hc : 1 < c) (h : m ≤ 2*d) :
    1 ≤ (c^2)^d * c⁻¹ ^ m := by
  rw [← pow_mul,inv_pow,← div_eq_mul_inv]
  exact (one_le_div (by positivity)).mpr (pow_le_pow_right₀ hc.le h)

lemma defect {m d L D n : ℕ} {ε : ℝ} (he : 1/(2:ℝ)^n < ε) (hd : d ≤ m) (hL : L ≤ m)
    (h : (m-d)*2 + L*2 + n ≤ D) :
    ((2:ℝ)^D)⁻¹ * (2^m / 2^d)^2 * (2^m / 2^(m-L))^2 < ε := by
  rw [div_eq_mul_inv,div_eq_mul_inv,← pow_sub₀ _ (by norm_num : (2:ℝ) ≠ 0) hd,
    ← pow_sub₀ _ (by norm_num : (2:ℝ) ≠ 0) (Nat.sub_le m L),
    Nat.sub_sub_self hL,← pow_mul,← pow_mul,mul_assoc,← pow_add,← div_eq_inv_mul]
  exact ratio he h

lemma damping {m d j L D n a : ℕ} {ε : ℝ} (he : 1/(2:ℝ)^n < ε)
    (h : d+j*(2*a)+D+n ≤ (m-L)*(2*a)) :
    (2:ℝ)^d * (2^j/2^(m-L))^(2*a) / (2^D)⁻¹ < ε := by
  rw [div_pow,← pow_mul,← pow_mul,← mul_div_assoc,div_inv_eq_mul,div_mul_eq_mul_div,
    ← pow_add,← pow_add]
  exact ratio he h

lemma scale_gaps {s n h L i : ℕ} (hh : 2 ≤ h) (hs : 0 < s) (hL : 2*L ≤ n) (_hn : 2 ≤ n)
    (hi : i < s) :
    let u := (s+1)*n
    let D := 16*u
    let m := h*D
    let d := m-2*u
    let j := d+(i+1)*n
    d+j*(2*(100*h))+D+n ≤ (m-L)*(2*(100*h)) := by
  intro u D m d j
  have hu : 2*n ≤ u := Nat.mul_le_mul_right _ (by omega)
  have hv : (i+1)*n ≤ s*n := Nat.mul_le_mul_right _ hi
  have he : u = s*n+n := by unfold u; ring
  have hm : 2*D ≤ m := Nat.mul_le_mul_right _ hh
  have ht : j+u ≤ m-L := by unfold j d; unfold D at hm; omega
  have hg := Nat.mul_le_mul_right (2*(100*h)) ht
  rw [add_mul] at hg
  have hbig : 10*m ≤ u * (2*(100*h)) := by unfold m D; nlinarith
  unfold d
  omega


end Scales
open Scales
set_option maxHeartbeats 800000 in
theorem scaleSupply : ScaleSupply := by
  intro μ hμ
  obtain ⟨h,c,hh,hc,hc1,h₁,h₂,h₃,h₄,h₅,h₆⟩ := base hμ
  let a := 100*h
  have ha : 0 < a := by unfold a; omega
  refine ⟨c⁻¹,c^2,a,h₁,h₂,h₃,h₄,h₅,h₆,ha,?_⟩
  intro s g hs _ ε hε
  obtain ⟨L,hL⟩ := pow_unbounded_of_one_lt (max (16*(a:ℝ)) (a/μ)) (by norm_num : (1:ℝ)<2)
  have hl : 16*a < 2^L := by exact_mod_cast (max_lt_iff.mp hL).1
  obtain ⟨n₀,h₀⟩ := pow_unbounded_of_one_lt (1/ε) (by norm_num : (1:ℝ)<2)
  let n := n₀ + 2*L + g + 2
  have hn : 2 ≤ n := by unfold n; omega
  have hL' : 2*L ≤ n := by unfold n; omega
  have hg : g ≤ n := by unfold n; omega
  have he : 1/(2:ℝ)^n < ε := (one_div_lt (by positivity) hε).mpr
    (h₀.trans_le (pow_le_pow_right₀ (by norm_num) (by unfold n; omega)))
  let u := (s+1)*n
  let D := 16*u
  let m := h*D
  let d := m-2*u
  let j := fun i : ℕ => d + (i+1)*n
  have hu : 2*n ≤ u := Nat.mul_le_mul_right _ (by omega)
  have hm : 2*D ≤ m := Nat.mul_le_mul_right _ hh
  have hD : D = 16*u := rfl
  have hd : d+2*u = m := by unfold d; omega
  have hj (i : ℕ) (hi : i < s) : d+n ≤ j i ∧ j i + u ≤ m := by
    have hut : u = s*n+n := by unfold u; ring
    have hv : (i+1)*n ≤ s*n := Nat.mul_le_mul_right _ hi
    have hk : 1*n ≤ (i+1)*n := Nat.mul_le_mul_right _ (by omega)
    unfold j
    omega
  have hq : c⁻¹ ^ m = ((2:ℝ)^D)⁻¹ := by rw [inv_pow, show m = h*D from rfl, pow_mul,hc]
  let p : Scales := ⟨m,d,2^(m-L),j,n,by omega,by omega,by exact Nat.one_le_of_lt (by positivity),by omega⟩
  refine ⟨p,?_⟩
  dsimp only [p]
  refine ⟨by omega, narrow (by omega) hl,fun i hi => ?_,?_,?_,?_,?_,?_,?_,fun i hi => ?_⟩
  · have := hj i hi
    refine ⟨by omega,by omega,by omega,?_⟩
    calc
      _ < 2^L * 2^(j i) := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  · push_cast
    exact proportion (by omega) hμ (max_lt_iff.mp hL).2
  · push_cast
    exact ratio he (by omega)
  · push_cast
    exact he
  · push_cast
    rw [hq]
    exact defect he (by omega) (by omega) (by omega)
  · push_cast
    exact (div_le_self (by positivity) (weight hc1 (by omega))).trans_lt (ratio he (by omega))
  · push_cast
    rw [hq,mul_comm,← div_eq_mul_inv,one_div_div]
    exact ratio he (by omega)
  · have := hj i hi
    push_cast
    rw [hq]
    refine ⟨ratio he (by omega),?_,damping he (scale_gaps hh hs hL' hn hi),?_⟩
    · rw [← div_eq_mul_inv,div_div_eq_mul_div,← pow_add,← pow_add]
      exact ratio he (by omega)
    · intro l _ hil
      have hh' : (i+1+1)*n ≤ (l+1)*n := Nat.mul_le_mul_right _ (by omega)
      rw [add_mul _ 1,one_mul] at hh'
      exact ratio he (by unfold j; omega)

end SCSUpdate.SharpModel
