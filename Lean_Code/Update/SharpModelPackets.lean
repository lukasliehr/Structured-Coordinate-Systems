module

public import Lean_Code.Update.SharpModelLine

@[expose] public section

/-!
# Attaching exterior channels to a principal packet

The auxiliary step is inserted after the shifts and the principal packet
have been selected. The error of its realization is measured against the
coefficient sum. The exact Hilbert channel norm has weight one half on the
complex part and weight one on the real part.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Filter
open scoped ENNReal InnerProductSpace Topology

namespace SCSUpdate.SharpModel
open Density Channels

theorem norm_pair_lipschitz {a b d u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hd : 0 ≤ d)
    (he : u ^ 2 = d + a ^ 2) (hf : v ^ 2 = d + b ^ 2) : |u - v| ≤ |a - b| := by
  have hau : a ≤ u := le_of_sq_le_sq (by linarith) hu
  have hbv : b ≤ v := le_of_sq_le_sq (by linarith) hv
  rcases le_total a b with h | h
  · have huv : u ≤ v := le_of_sq_le_sq (by nlinarith) hv
    rw [abs_of_nonpos (sub_nonpos.mpr huv), abs_of_nonpos (sub_nonpos.mpr h)]
    have hh : v ≤ u + (b - a) := by
      apply le_of_sq_le_sq _ (by linarith)
      nlinarith [mul_nonneg (sub_nonneg.mpr hau) (sub_nonneg.mpr h)]
    linarith
  · have huv : v ≤ u := le_of_sq_le_sq (by nlinarith) hu
    rw [abs_of_nonneg (sub_nonneg.mpr huv), abs_of_nonneg (sub_nonneg.mpr h)]
    have hh : u ≤ v + (a - b) := by
      apply le_of_sq_le_sq _ (by linarith)
      nlinarith [mul_nonneg (sub_nonneg.mpr hbv) (sub_nonneg.mpr h)]
    linarith

variable {n : ℕ} {κ : Type} [Fintype κ]

def channelEnergy (C : κ → Channel (Fin n)) (x : Coeff n) :=
  let y := output C (fun _ => 1) 2 x
  ∑ k, ∑ g, (‖(y k g).1‖^2 / 2 + |(y k g).2|^2)

theorem channelEnergy_nonneg (C : κ → Channel (Fin n)) (x : Coeff n) :
    0 ≤ channelEnergy C x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity

theorem energy_of_realization {C : κ → Channel (Fin n)} {a : Fin n → ℝ}
    {τ T : ℝ} {w : Raw} (h : Realization C (fun _ => 1) a {2} τ 0 w T)
    {z : X} (hz : z =ᵐ[volume] w) (x : Coeff n) :
    |‖mix a z x‖ - Real.sqrt (channelEnergy C x)| ≤ τ * ∑ i, |x i| := by
  obtain ⟨U, _, _, _, _, _, _, hmix, hnorm⟩ :=
    h.maps 2 (by simp : (2 : ℝ≥0∞).toReal ∈ ({2} : Set ℝ))
  have he : ‖U (output C (fun _ => 1) 2 x)‖ ^ 2 = channelEnergy C x :=
    hnorm (by simp) _
  rw [← he, Real.sqrt_sq (norm_nonneg _)]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  simpa only [one_mul, ENNReal.toReal_ofNat, mix_apply, shift_apply] using hmix z hz x

namespace Packet

def append (P : Packet) (w : X) : Packet := {P with Y := P.Y + mix P.a w}

theorem append_y (P : Packet) (w : X) (x : Coeff P.n) :
    (P.append w).Y x = P.Y x + mix P.a w x := rfl

/-- Finite data before realization of the exterior channels. -/
structure Prepared (P : Packet) (C : κ → Channel (Fin P.n)) (B ω L : ℝ) (R : ℕ) : Prop where
  pos : 0 < B
  tol : 0 < ω
  small : ω ≤ 1 / 8
  V_nonneg : ∀ x, 0 ≤ P.V x
  compare : ∀ x, |Real.sqrt (‖P.Y x‖ ^ 2 + channelEnergy C x) - P.V x| ≤ ω / 2 * P.V x
  cuts : ∀ k x, P.V (Block.trunc k x) ≤ (1 + ω) * P.V x
  coords : ∀ x, ∑ i, |x i| ≤ B * P.V x
  upper : ∀ x, |P.u x| ≤ P.V x
  test : ∃ x, P.u x = 1 ∧ P.V x ≤ 1 + ω
  top : (R : ℝ) < L
  away : ∀ i, (R : ℝ) < |P.a i|
  sep : ∀ i j, i ≠ j → (R : ℝ) < |P.a i - P.a j|
  shell : ∀ x, ∀ᵐ t, P.Y x t ≠ 0 → R < |t| ∧ |t| ≤ L

namespace Prepared
variable {P : Packet} {C : κ → Channel (Fin P.n)} {B ω L : ℝ} {R : ℕ}
    (h : P.Prepared C B ω L R)
include h

theorem attach {w : Raw} {T M ξ : ℝ} (even : Bool)
    (hr : Realization C (fun _ => 1) P.a {2} (ω/(2*B)) 0 w T)
    {z : X} (hz : z =ᵐ[volume] w)
    (ha : ∀ i, |P.a i| ≤ M) (hξ : L + T + M < ξ) :
    (P.append (extra even ξ z)).Geo R ∧ (P.append (extra even ξ z)).Estimates B ω := by
  let w' := extra even ξ z
  have ht := hr.top
  have hw : Supported z T := by
    filter_upwards [hz] with t he hn
    rw [he] at hn
    obtain ⟨hl, hu⟩ := hr.support t hn
    rwa [abs_of_nonneg hl]
  have hL := h.top
  have hM : 0 ≤ M := (abs_nonneg _).trans (ha ⟨0, P.hn⟩)
  have hT : T + M < ξ := by linarith [(Nat.cast_nonneg (α := ℝ) R)]
  have hext (x : Coeff P.n) : ∀ᵐ t, mix P.a w' x t ≠ 0 → L < |t| ∧ |t| ≤ ξ + (T + M) :=
    (mix_extra_support hw ha x even hT).mono fun _ ht hn =>
      ⟨by linarith [(ht hn).1], (ht hn).2⟩
  have hR : L ≤ ξ + (T + M) := by linarith
  constructor
  · refine ⟨h.away, h.sep, ξ + (T + M), hL.trans_le hR, ?_⟩
    intro i
    change Fin P.n at i
    let x : Coeff P.n := Pi.single i 1
    change ∀ᵐ t, (P.Y x + mix P.a w' x) t ≠ 0 → _
    filter_upwards [h.shell x, hext x, Lp.coeFn_add (P.Y x) (mix P.a w' x)]
      with t h₁ h₂ h₃ hn
    by_cases h0 : P.Y x t = 0
    · have h' : mix P.a w' x t ≠ 0 := fun he => hn (by rw [h₃, Pi.add_apply, he, h0, add_zero])
      exact ⟨hL.trans (h₂ h').1, (h₂ h').2⟩
    · exact ⟨(h₁ h0).1, (h₁ h0).2.trans hR⟩
  · refine ⟨h.pos, h.tol.le, h.small, h.V_nonneg, ?_, h.cuts, h.coords, h.upper, h.test⟩
    intro x
    change Coeff P.n at x
    have he := norm_sq_disjoint (f := P.Y x) (g := mix P.a w' x) (R := L)
      ((h.shell x).mono fun t ht hn => (ht hn).2) ((hext x).mono fun t ht hn => (ht hn).1)
    rw [show ‖mix P.a w' x‖ = ‖mix P.a z x‖ from mix_extra_norm hw ha x even hT] at he
    have hpair := norm_pair_lipschitz (norm_nonneg _) (Real.sqrt_nonneg (channelEnergy C x))
      (norm_nonneg _) (Real.sqrt_nonneg (‖P.Y x‖^2 + channelEnergy C x)) (sq_nonneg _) he
      (by rw [Real.sq_sqrt (add_nonneg (sq_nonneg _) (channelEnergy_nonneg _ _)),
        Real.sq_sqrt (channelEnergy_nonneg _ _)])
    have hω := h.tol
    have hB := h.pos
    have hdiff := (hpair.trans (energy_of_realization hr hz x)).trans
      (mul_le_mul_of_nonneg_left (h.coords x) (by positivity))
    have hb : ω / (2 * B) * (B * P.V x) = ω / 2 * P.V x := by field_simp
    rw [hb] at hdiff
    change |‖P.Y x + mix P.a w' x‖ - P.V x| ≤ ω * P.V x
    exact (abs_sub_le _ _ _).trans ((add_le_add hdiff (h.compare x)).trans_eq (by ring))

end Prepared

variable {P : Packet}

theorem RawError.append {g v w f : X} {α q τ η : ℝ} (he : P.RawError v f α q τ)
    (hg : ‖g - (v + w)‖ ≤ η) :
    (P.append w).RawError g f α q (τ + η) := by
  intro x
  change Coeff P.n at x
  change ‖mix P.a g x - ((P.Y x + mix P.a w x) + (α * P.u x) • f)‖ ≤
    q * P.V x + (τ + η) * ∑ i, |x i|
  have ht : mix P.a (g - (v + w)) x = mix P.a g x - (mix P.a v x + mix P.a w x) := by
    simp only [mix_apply, map_add, map_sub, smul_add, smul_sub, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
  have hb : ‖mix P.a (g - (v + w)) x‖ ≤ η * ∑ i, |x i| := by
    rw [mix_apply, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_smul, LinearIsometry.norm_map, Real.norm_eq_abs, mul_comm η]
    exact mul_le_mul_of_nonneg_left hg (abs_nonneg _)
  have heq : mix P.a g x - ((P.Y x + mix P.a w x) + (α * P.u x) • f) =
      (mix P.a v x - (P.Y x + (α * P.u x) • f)) + mix P.a (g - (v + w)) x := by
    rw [ht]
    abel
  rw [heq]
  refine (norm_add_le _ _).trans ?_
  exact (add_le_add (he x) hb).trans_eq (by ring)

theorem RawError.nonzero {g f : X} {α q τ B ω : ℝ} {R : ℕ} (he : P.RawError g f α q τ)
    (h : P.Estimates B ω) (hgeo : P.Geo R) (hf : Supported f R)
    (hτ : 0 ≤ τ) (hsmall : q + τ * B < 1 - ω) : g ≠ 0 := by
  intro hg
  obtain ⟨x, hx, _⟩ := h.test
  have hp : 0 < P.V x := by
    have hu := h.upper x
    rw [hx, abs_one] at hu
    exact zero_lt_one.trans_le hu
  obtain ⟨_, _, _, _, hout⟩ := hgeo
  have hs : ∀ᵐ t, P.Y x t ≠ 0 → (R : ℝ) < |t| := by
    rw [← P.columns x]
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i => x i • P.Y (Pi.single i 1)),
      ae_all_iff.mpr (fun i => Lp.coeFn_smul (x i) (P.Y (Pi.single i 1))),
      ae_all_iff.mpr hout] with t h₁ h₂ h₃ hn
    by_contra ht
    apply hn
    refine h₁.trans (Finset.sum_eq_zero fun i _ => ?_)
    have hz : P.Y (Pi.single i 1) t = 0 := by
      by_contra hh
      exact ht (h₃ i hh).1
    rw [h₂, Pi.smul_apply, hz, smul_zero]
  have hsf : Supported ((α * P.u x) • f) R := by
    filter_upwards [hf, Lp.coeFn_smul (α * P.u x) f] with t h₁ h₂ hn
    exact h₁ fun h0 => hn (by rw [h₂, Pi.smul_apply, h0, smul_zero])
  have hle : ‖P.Y x‖ ≤ ‖P.Y x + (α * P.u x) • f‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [add_comm, norm_sq_disjoint hsf hs]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have herr := he x
  simp only [hg, ← shift_apply, map_zero, smul_zero, Finset.sum_const_zero, zero_sub, norm_neg] at herr
  have hu := ((h.lower x).trans hle).trans (herr.trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (h.coords x) hτ)))
  linarith [mul_lt_mul_of_pos_right hsmall hp]

end Packet
end SCSUpdate.SharpModel
