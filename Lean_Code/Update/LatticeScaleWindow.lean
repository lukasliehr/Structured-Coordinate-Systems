module

public import Lean_Code.Update.LatticeScaleBasic

@[expose] public section

/-! Fix two integer powers before choosing the fractional orders.
The kernel width is k^B and the site parameter is k^A. A small common
interval preserves strict inequalities for the worst exponents at its
endpoints, so all subsequent estimates are uniform. -/
noncomputable section
set_option autoImplicit false

open Filter ShowcaseProofs.D
open scoped ENNReal Topology
namespace SCSUpdate.Lattice

namespace Scale

/-- Each varying estimate reduces to a fixed negative power of k. -/
structure Regime (F : Scale) (s : ℝ) (A B : ℕ) : Prop where
  hs : 1 < s
  B0 : 0 < B
  order : B < A
  kernel : 2 + B * (s⁻¹ - 1) < 0
  flat : 1 + (B:ℝ) - A + A * F.W.a⁻¹ < 0
  ratio : 1 - A * F.W.b⁻¹ < 0
  compare : A * (F.W.a⁻¹ - F.α) - (1 - F.W.a⁻¹ - F.ν) < 0
  penalty : (1 - F.W.b⁻¹ - F.ν) * F.d - A * F.W.b⁻¹ < 0
  test : A * F.W.a⁻¹ - F.ν * F.d < 0

/-- A common window for all the inequalities with strict slack at p₀. -/
theorem window {p₀ α ν : ℝ} {d A B : ℕ} (hp : 1 < p₀)
    (ha : α < p₀⁻¹) (hv : ν < 1 - p₀⁻¹)
    (hf : 1 + (B:ℝ) - A + A * p₀⁻¹ < 0)
    (hr : 1 - A * p₀⁻¹ < 0)
    (hc : A * (p₀⁻¹ - α) - (1 - p₀⁻¹ - ν) < 0)
    (hm : (1 - p₀⁻¹ - ν) * d - A * p₀⁻¹ < 0)
    (ht : A * p₀⁻¹ - ν * d < 0) :
    ∃ (δ : ℝ) (W : Window), 0 < δ ∧ (∀ p ∈ Set.Ioo (p₀-δ) (p₀+δ), W.covers p) ∧
      α < W.b⁻¹ ∧ ν < 1 - W.a⁻¹ ∧
      1 + (B:ℝ) - A + A * W.a⁻¹ < 0 ∧
      1 - A * W.b⁻¹ < 0 ∧
      A * (W.a⁻¹ - α) - (1 - W.a⁻¹ - ν) < 0 ∧
      (1 - W.b⁻¹ - ν) * d - A * W.b⁻¹ < 0 ∧
      A * W.a⁻¹ - ν * d < 0 := by
  let a := fun x : ℝ => p₀ - 2*x
  let b := fun x : ℝ => p₀ + 2*x
  have hp0 := zero_lt_one.trans hp
  have ha0 : Tendsto a (𝓝[>] 0) (𝓝 p₀) := by
    simpa [a] using ((show Continuous a by unfold a; fun_prop).continuousWithinAt
      (x := 0) (s := Set.Ioi 0)).tendsto
  have hb0 : Tendsto b (𝓝[>] 0) (𝓝 p₀) := by
    simpa [b] using ((show Continuous b by unfold b; fun_prop).continuousWithinAt
      (x := 0) (s := Set.Ioi 0)).tendsto
  have hu : Tendsto (fun x => (a x)⁻¹) (𝓝[>] 0) (𝓝 p₀⁻¹) := ha0.inv₀ hp0.ne'
  have hw : Tendsto (fun x => (b x)⁻¹) (𝓝[>] 0) (𝓝 p₀⁻¹) := hb0.inv₀ hp0.ne'
  have h : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x ∧ 1 < a x ∧
      α < (b x)⁻¹ ∧ ν < 1 - (a x)⁻¹ ∧
      1 + (B:ℝ) - A + A * (a x)⁻¹ < 0 ∧
      1 - A * (b x)⁻¹ < 0 ∧
      A * ((a x)⁻¹ - α) - (1 - (a x)⁻¹ - ν) < 0 ∧
      (1 - (b x)⁻¹ - ν) * d - A * (b x)⁻¹ < 0 ∧
      A * (a x)⁻¹ - ν * d < 0 := by
    simp only [eventually_and]
    exact ⟨self_mem_nhdsWithin, ha0.eventually (lt_mem_nhds hp),
      hw.eventually (lt_mem_nhds ha), (hu.const_sub 1).eventually (lt_mem_nhds hv),
      ((hu.const_mul (A:ℝ)).const_add (1 + B - (A:ℝ))).eventually (gt_mem_nhds hf),
      ((hw.const_mul (A:ℝ)).const_sub 1).eventually (gt_mem_nhds hr),
      (((hu.sub_const α).const_mul (A:ℝ)).sub ((hu.const_sub 1).sub_const ν)).eventually
        (gt_mem_nhds hc),
      ((((hw.const_sub 1).sub_const ν).mul_const (d:ℝ)).sub (hw.const_mul (A:ℝ))).eventually
        (gt_mem_nhds hm),
      ((hu.const_mul (A:ℝ)).sub_const (ν * d)).eventually (gt_mem_nhds ht)⟩
  obtain ⟨δ,hδ,hl,hα,hν,hf',hr',hc',hm',ht'⟩ := h.exists
  let W : Window := ⟨a δ, b δ, δ, hl, by unfold a b; linarith, hδ⟩
  refine ⟨δ, W, hδ, ?_, hα,hν,hf',hr',hc',hm',ht'⟩
  rintro p ⟨hl,hu'⟩
  change δ ≤ p - (p₀ - 2*δ) ∧ δ ≤ (p₀ + 2*δ) - p
  constructor <;> linarith

theorem regime {s p₀ : ℝ} (hs : 1 < s) (hp : 1 < p₀) :
    ∃ (δ : ℝ) (F : Scale) (A B : ℕ), 0 < δ ∧
      (∀ p ∈ Set.Ioo (p₀-δ) (p₀+δ), F.W.covers p) ∧ F.Regime s A B := by
  have hs' : 0 < 1 - s⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hs)
  let u := p₀⁻¹
  have hu : 0 < u := inv_pos.mpr (zero_lt_one.trans hp)
  have hu' : 0 < 1 - u := sub_pos.mpr (inv_lt_one_of_one_lt₀ hp)
  obtain ⟨B,hB⟩ := exists_nat_gt (2 / (1 - s⁻¹))
  have hB0 : 0 < B := by exact_mod_cast (lt_trans (by positivity) hB : 0 < (B:ℝ))
  have hb := (div_lt_iff₀ hs').mp hB
  obtain ⟨A,hA⟩ := exists_nat_gt (max ((1 + B) / (1 - u)) (1 / u))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hA
  have hf := (div_lt_iff₀ hu').mp h₁
  have hr := (div_lt_iff₀ hu).mp h₂
  have hA0 : 0 < (A:ℝ) := lt_trans (by positivity) h₂
  have hBA : B < A := by exact_mod_cast (show (B:ℝ) < A by nlinarith)
  obtain ⟨d,hd⟩ := exists_nat_gt (2 * A / (1 - u))
  have hd0 : 0 < (d:ℝ) := lt_trans (by positivity) hd
  have hd' := (div_lt_iff₀ hu').mp hd
  obtain ⟨η,hη,hη'⟩ := exists_between (by positivity :
    (0:ℝ) < min ((1-u)/2) (min ((A:ℝ)*u/d) ((A:ℝ)*u)))
  obtain ⟨hv,he⟩ := lt_min_iff.mp hη'
  obtain ⟨hdη,hAη⟩ := lt_min_iff.mp he
  have hm := (lt_div_iff₀ hd0).mp hdη
  let ν := 1 - u - η
  let α := u - η / (2 * A)
  have hν : 0 < ν := by unfold ν; linarith
  have hα : 0 < α := by
    apply sub_pos.mpr
    rw [div_lt_iff₀ (by positivity : 0 < 2*(A:ℝ))]
    linarith
  have heq : A * (u - α) = η/2 := by unfold α; field_simp; ring
  have ha : α < p₀⁻¹ := sub_lt_self _ (by positivity)
  have hν' : ν < 1 - p₀⁻¹ := sub_lt_self _ hη
  obtain ⟨δ,W,hδ,hW,ha',hv',hflat,hratio,hcmp,hpen,htest⟩ :=
    window (A := A) (B := B) (d := d) hp ha hν'
      (by change 1 + (B:ℝ) - A + A*u < 0; linarith)
      (by change 1 - A*u < 0; linarith)
      (by change A*(u-α) - (1-u-ν) < 0; unfold ν; linarith)
      (by change (1-u-ν)*d - A*u < 0; unfold ν; linarith)
      (by change A*u - ν*d < 0; unfold ν; nlinarith)
  let F : Scale := ⟨W,d,by exact_mod_cast hd0,α,hα,ha',ν,hν,hv'⟩
  exact ⟨δ,F,A,B,hδ,hW,hs,hB0,hBA,by linarith,hflat,hratio,hcmp,hpen,htest⟩

end Scale
end SCSUpdate.Lattice
