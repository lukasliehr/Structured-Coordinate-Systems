module

public import Lean_Code.ShowcaseProofs.Basic
public import Lean_Code.Basis.RealScalars
public import Lean_Code.PositiveTranslates.Packet.Packet
public import Lean_Code.SchauderTranslates.Lp.StepRepresentation

@[expose] public section

/-! # Signed packets, support placement, and residuals -/

noncomputable section

open Filter MeasureTheory
open scoped BigOperators ENNReal Topology

namespace ShowcaseProofs

open SchauderTranslates.LpConstruction

/-- Choose the packet size and scale with the prescribed minimum size and edit tolerance. -/
theorem exists_packet_scale {r v η : ℝ} (hr : 2 < r) (hv₁ : 1 / 2 ≤ v) (hv₂ : v ≤ 2)
    (hη : 0 < η) {Nold : ℕ} (hNold : 1 ≤ Nold) :
    ∃ (N : ℕ) (d : ℝ), 2 * Nold ≤ N ∧ 1 ≤ N ∧ 1 / 2 ≤ d ∧ d ≤ 4 ∧
      v ^ r + ((N - 1 : ℕ) : ℝ) * packetAmplitude r d N ^ r = d ^ r ∧
      packetAmplitude r d N * (N : ℝ) ^ (1 / r) ≤ η := by
  have hr0 : 0 < r := by linarith
  have hv0 : 0 < v := by linarith
  have hdef : ∀ᶠ N in atTop, packetDeficit r N < (1 / 2 : ℝ) :=
    (packet_deficit_tendsto hr).eventually (eventually_lt_nhds (by norm_num))
  have hcost : ∀ᶠ N in atTop, packetCost r v N < η :=
    (packet_cost_tendsto hr hv0).eventually (eventually_lt_nhds hη)
  obtain ⟨N, hNold', hNdef, hNcost⟩ := ((eventually_ge_atTop (2 * Nold)).and (hdef.and hcost)).exists
  have hN : 1 ≤ N := by omega
  have hNcast : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hdef0 : 0 ≤ packetDeficit r N := by
    exact mul_nonneg (sub_nonneg.mpr hNcast) (Real.rpow_nonneg hNpos.le _)
  have hden : 0 < 1 - packetDeficit r N := by linarith
  let d := packetScale r v N
  have hd : d = v / (1 - packetDeficit r N) ^ (1 / r) := by
    unfold d packetScale
    rw [Real.div_rpow (Real.rpow_nonneg hv0.le _) hden.le,
      ← Real.rpow_mul hv0.le]
    simp [hr0.ne']
  have hroot_hi : (1 - packetDeficit r N) ^ (1 / r) ≤ 1 :=
    Real.rpow_le_one hden.le (by linarith) (by positivity)
  have hroot_lo : (1 / 2 : ℝ) ≤ (1 - packetDeficit r N) ^ (1 / r) := by
    calc
      (1 / 2 : ℝ) = (1 / 2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (1 / 2 : ℝ) ^ (1 / r) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
          ((div_le_one hr0).mpr (by linarith))
      _ ≤ _ := Real.rpow_le_rpow (by norm_num) (by linarith) (by positivity)
  have hvle : v ≤ d := by
    rw [hd, le_div_iff₀ (Real.rpow_pos_of_pos hden _)]
    exact mul_le_of_le_one_right hv0.le hroot_hi
  have hd4 : d ≤ 4 := by
    rw [hd, div_le_iff₀ (Real.rpow_pos_of_pos hden _)]
    linarith
  refine ⟨N, d, hNold', hN, hv₁.trans hvle, hd4, ?_, ?_⟩
  · exact packet_noise_power hr0 (hv0.le.trans hvle) hN
      (packet_scale_balance hr0 hv0.le hden rfl)
  · have hcosteq : packetAmplitude r d N * (N : ℝ) ^ (1 / r) = packetCost r v N := by
      change (d * (N : ℝ) ^ (-(r - 1) / r)) * (N : ℝ) ^ (1 / r) =
        d * (N : ℝ) ^ (2 / r - 1)
      rw [mul_assoc, ← Real.rpow_add hNpos]
      congr 2
      field_simp
      ring
    rw [hcosteq]
    exact hNcost.le

/-- Place fresh positive shifts with separated intervals for all signed packet modes. -/
theorem exists_packet_centers {R : ℝ} (hR : 0 ≤ R) (N : ℕ) (old : Finset ℝ) :
    ∃ Λ : Fin N → ℝ, Function.Injective Λ ∧ (∀ i, 0 < Λ i ∧ Λ i ∉ old) ∧
      SeparatedModeIntervals R Λ := by
  obtain ⟨Λ, hpos, hfresh, hinj, hsep⟩ := support_placement hR N old
  exact ⟨Λ, hinj, fun i => ⟨hpos i, hfresh i⟩, fun k hk l hl hkl => (hsep k hk l hl hkl).2⟩

/-- An edit of the generator by a small signed packet. The step condition uses
the real span of bounded half-open interval indicators in complex Lᵖ. -/
theorem exists_signed_packet {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpfin : p ≠ ∞)
    {R : ℝ} (hR : 0 ≤ R) (v h : LebesgueLp ℂ p)
    (hvstep : IsCompactStep p v) (hhstep : IsCompactStep p h)
    (hv₁ : 1 / 2 ≤ ‖v‖) (hv₂ : ‖v‖ ≤ 2) (hhnorm : ‖h‖ = 1)
    (hv : SupportedOn v (Set.Icc (-R) R)) (hh : SupportedOn h (Set.Icc (-R) R))
    {Nold : ℕ} (hNold : 1 ≤ Nold) (old : Finset ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ (N : ℕ) (Λ : Fin N → ℝ) (d : ℝ) (V : LebesgueLp ℂ p) (e : Fin N → LebesgueLp ℂ p),
      2 * Nold ≤ N ∧ 1 / 2 ≤ d ∧ d ≤ 4 ∧
      Function.Injective Λ ∧ (∀ i, 0 < Λ i ∧ Λ i ∉ old) ∧
      IsCompactStep p V ∧ ‖V - v‖ ≤ η ∧
      SupportedOn (V - v) (Set.Icc (-R) R)ᶜ ∧
      ‖V‖ ^ p.toReal = ‖v‖ ^ p.toReal + ‖V - v‖ ^ p.toReal ∧
      (∀ i, IsCompactStep p (e i) ∧ ‖e i‖ = 1 ∧
        SupportedOn (e i) (modesRegion R Λ (privateModes i))) ∧
      (∀ i, Disjoint (modesRegion R Λ (privateModes i)) (Set.Icc (-R) R)) ∧
      (∀ i j, i ≠ j → Disjoint (modesRegion R Λ (privateModes i)) (modesRegion R Λ (privateModes j))) ∧
      (∀ i, ShowcaseProofs.translate (Λ i) V =
        d • (e i + (N : ℝ) ^ (-(p.toReal - 1) / p.toReal) • h)) := by
  open StructuredBases.PositiveTranslates in
  have hpR : 2 < p.toReal := two_lt_toReal hp hpfin
  have hp0 : p ≠ 0 := ne_of_gt ((by norm_num : (0 : ℝ≥0∞) < 2).trans hp)
  obtain ⟨N, d, hNold', hN, hd₁, hd₂, hbal, hcost⟩ := exists_packet_scale hpR hv₁ hv₂ hη hNold
  obtain ⟨Λ, hΛinj, hΛ, hsep⟩ := exists_packet_centers hR N old
  let a := packetAmplitude p.toReal d N
  have hd : 0 < d := by linarith
  have ha : 0 < a := packet_amplitude_pos hd hN
  let V := v + packetEdit p Λ a h
  let e : Fin N → LebesgueLp ℂ p := fun i => d⁻¹ • packetNoise p Λ a v h i
  have hsub : V - v = packetEdit p Λ a h := add_sub_cancel_left _ _
  have heout := packetEdit_supported_outside p Λ a hsep hh
  have hw (i : Fin N) : ‖packetNoise p Λ a v h i‖ = d :=
    StructuredBases.PositiveTranslates.norm_packetNoise_eq hp0 hpfin hsep hv hh hhnorm
      ha.le hd.le hbal i
  refine ⟨N, Λ, d, V, e, hNold', hd₁, hd₂, hΛinj, hΛ,
    hvstep.add (packetEdit_isCompactStep p Λ a hhstep), ?_, hsub ▸ heout, ?_, ?_,
    private_region_disjoint_base hsep, fun i j hij => private_regions_disjoint hsep hij, ?_⟩
  · rw [hsub, StructuredBases.PositiveTranslates.norm_packetEdit_eq hp0 hpfin hsep hh hhnorm ha.le]
    exact hcost
  · rw [hsub]
    exact norm_add_rpow_of_ae_disjoint _ _ hp0 hpfin (hv.ae_disjoint heout disjoint_compl_right)
  · intro i
    refine ⟨(packetNoise_isCompactStep p Λ a hvstep hhstep i).smul d⁻¹, ?_,
      (packetNoise_supported p Λ a hv hh i).real_smul d⁻¹⟩
    dsimp [e]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd), hw, inv_mul_cancel₀ hd.ne']
  · intro i
    change SchauderTranslates.LpConstruction.translate p (Λ i) (v + packetEdit p Λ a h) = _
    rw [packet_identity]
    simp [e, smul_add, smul_smul, hd.ne', a, packetAmplitude, add_comm]

/-- Taking the real part of a compact step returns a real Lᵖ class whose
complexification is the original step. -/
theorem complexifyLp_realPartLp_of_compactStep {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f : LebesgueLp ℂ p} (hf : IsCompactStep p f) :
    StructuredBases.complexifyLp p volume (StructuredBases.realPartLp p volume f) = f := by
  obtain ⟨c, hc⟩ := hf.real_representative
  apply Lp.ext
  filter_upwards [StructuredBases.complexifyLp_ae (StructuredBases.realPartLp p volume f),
    StructuredBases.realPartLp_ae f, hc] with x hcomplex hreal hstep
  rw [hcomplex, hreal, hstep, Complex.ofReal_re]

/-- Complexification commutes with translation, so a compact-step generator
viewed over the reals gives the same packet translates after complexification. -/
theorem complexifyLp_translate {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (a : ℝ) (f : LebesgueLp ℝ p) :
    StructuredBases.complexifyLp p volume (ShowcaseProofs.translate a f) =
      ShowcaseProofs.translate a (StructuredBases.complexifyLp p volume f) := by
  apply Lp.ext
  exact ((StructuredBases.complexifyLp_ae (ShowcaseProofs.translate a f)).trans
    ((ShowcaseProofs.translate_ae a f).fun_comp Complex.ofReal)).trans
    (translate_ae_congr a _ (StructuredBases.complexifyLp_ae f)).symm

/-- The signed residual at a root after the first `n` visits. -/
def residual {p : ℝ≥0∞} (β : ℝ) (f : LebesgueLp ℂ p) (u : ℕ → LebesgueLp ℂ p) :
    ℕ → LebesgueLp ℂ p
  | 0 => f
  | n + 1 => β • (residual β f u n - u n)

theorem residual_eq_sub_sum {p : ℝ≥0∞} (β : ℝ) (f : LebesgueLp ℂ p)
    (u : ℕ → LebesgueLp ℂ p) (n : ℕ) :
    residual β f u n = β ^ n • f - ∑ i ∈ Finset.range n, β ^ (n - i) • u i := by
  induction n with
  | zero => simp [residual]
  | succ n ih =>
    rw [residual, ih, sub_sub, smul_sub, smul_add, smul_smul, ← pow_succ',
      Finset.sum_range_succ, show n + 1 - n = 1 by omega, pow_one, Finset.smul_sum]
    refine congrArg (β ^ (n + 1) • f - ·) (congrArg (· + β • u n) ?_)
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [smul_smul, ← pow_succ']
    rw [show n - i + 1 = n + 1 - i by have := Finset.mem_range.mp hi; omega]

theorem residual_isCompactStep {p : ℝ≥0∞} (β : ℝ)
    {f : LebesgueLp ℂ p} {u : ℕ → LebesgueLp ℂ p} (hf : IsCompactStep p f)
    (hu : ∀ n, IsCompactStep p (u n)) (n : ℕ) :
    IsCompactStep p (residual β f u n) := by
  rw [residual_eq_sub_sum]
  exact (stepSpace p).sub_mem (hf.smul _)
    (IsCompactStep.finset_sum _ _ fun i _ => (hu i).smul _)

/-- A unit root and pairwise disjoint unit visit averages give unit signed residuals. -/
theorem norm_residual {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp0 : p ≠ 0) (hpfin : p ≠ ∞)
    {f : LebesgueLp ℂ p} {u : ℕ → LebesgueLp ℂ p} (hfnorm : ‖f‖ = 1)
    (hunorm : ∀ n, ‖u n‖ = 1) {A : Set ℝ} {B : ℕ → Set ℝ}
    (hf : SupportedOn f A) (hu : ∀ n, SupportedOn (u n) (B n))
    (hAB : ∀ n, Disjoint A (B n)) (hBB : Pairwise (fun i j => Disjoint (B i) (B j)))
    (n : ℕ) : ‖residual ((2 : ℝ) ^ (-1 / p.toReal)) f u n‖ = 1 := by
  let β := (2 : ℝ) ^ (-1 / p.toReal)
  have hpR := ENNReal.toReal_pos hp0 hpfin
  have hβ : 0 ≤ β := by dsimp [β]; positivity
  have hβpow : β ^ p.toReal = 1 / 2 := by
    rw [show β = (2 : ℝ) ^ (-1 / p.toReal) from rfl, ← Real.rpow_mul (by norm_num),
      div_mul_cancel₀ _ hpR.ne', Real.rpow_neg_one, one_div]
  have hsupport (m : ℕ) :
      SupportedOn (residual β f u m) (A ∪ ⋃ i ∈ Finset.range m, B i) := by
    rw [residual_eq_sub_sum, sub_eq_add_neg, ← neg_one_smul ℝ]
    refine ((hf.mono Set.subset_union_left).real_smul _).add
      ((SupportedOn.finset_sum _ _ (fun i hi => ?_)).real_smul _)
    exact ((hu i).mono (fun x hx => Or.inr (Set.mem_iUnion.mpr
      ⟨i, Set.mem_iUnion.mpr ⟨hi, hx⟩⟩))).real_smul _
  change ‖residual β f u n‖ = 1
  induction n with
  | zero => exact hfnorm
  | succ n ih =>
    have hdis : Disjoint (A ∪ ⋃ i ∈ Finset.range n, B i) (B n) := by
      rw [Set.disjoint_left]
      intro x hx hxn
      rcases hx with hx | hx
      · exact Set.disjoint_left.mp (hAB n) hx hxn
      · obtain ⟨i, hx⟩ := Set.mem_iUnion.mp hx
        obtain ⟨hi, hx⟩ := Set.mem_iUnion.mp hx
        exact Set.disjoint_left.mp (hBB (Finset.mem_range.mp hi).ne) hx hxn
    apply (Real.rpow_left_inj (norm_nonneg _) (by norm_num) hpR.ne').mp
    rw [residual, norm_real_smul_rpow, abs_of_nonneg hβ, sub_eq_add_neg,
      norm_add_rpow_of_ae_disjoint _ _ hp0 hpfin ((hsupport n).ae_disjoint
        (show SupportedOn (-u n) (B n) from by simpa using (hu n).real_smul (-1)) hdis),
      norm_neg, ih, hunorm, hβpow, Real.one_rpow]
    norm_num

end ShowcaseProofs
