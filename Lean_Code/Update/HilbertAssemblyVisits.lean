module

public import Lean_Code.Update.HilbertAssemblyParameters
public import Lean_Code.Update.HilbertAssemblyCorrection

@[expose] public section

/-! Recursive assembly. A state retains the reference subspace and one
radius enclosing its supports and every translation parameter chosen so far. -/
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter StructuredBases ShowcaseProofs
open scoped ENNReal Topology RealInnerProductSpace
namespace SCSUpdate.Hilbert

structure Visit (g w : X) (j n : ℕ) (ρ : ℝ) (s t : State) (p : Packet) : Prop where
  range_eq : t.E = s.E ⊔ p.space
  orth : ∀ x ∈ s.E, ∀ y ∈ p.space, ⟪x,y⟫ = 0
  nested : s.radius ≤ t.radius
  far : ∀ i, s.radius + n < |p.a i|
  bound : ∀ i, |p.a i| ≤ t.radius
  gaps : ∀ i k, i ≠ k → (n : ℝ) < |p.a i - p.a k|
  cuts : p.Cuts (cost j n)
  error : p.Error (‖g‖⁻¹ • g) (tolerance ρ (cap j) n)
  gain : t.distSq w * (1 + (scale j (roundOf n)/2)^2) ≤ s.distSq w

theorem visit {g : X} (H : HilbertSupply g) {j : ℕ} (hj : 11 ≤ j) {ρ : ℝ} (hρ : 0 < ρ)
    (s : State) {w : X} (hw : ∃ r, w ∈ window r) (n : ℕ) :
    ∃ (t : State) (p : Packet), Visit g w j n ρ s t p := by
  obtain ⟨R,f,hR,hR',hf,ho,hres⟩ := s.target hw n
  have he := tolerance_pos hρ (zero_lt_one.trans_le (cap_one j)) n
  obtain ⟨F, hgeom, ⟨K,hK,hcut⟩, herr, d, hd, hF⟩ :=
    H j (roundOf n) R hj (round_pos n) hR f hf _ he
  have h : Graph F f R := ⟨hf,hgeom⟩
  let p := h.packet
  obtain ⟨r, hr, hwin⟩ := h.bounded
  obtain ⟨M, hM⟩ := (Set.finite_range (fun i => |p.a i|)).bddAbove
  have hm : s.radius ≤ R := by linarith
  have hn : (n : ℝ) < R := by linarith [s.pos]
  have hsr : s.radius ≤ max r M := hm.trans (hr.le.trans (le_max_left _ _))
  have hdim : FiniteDimensional ℝ p.space :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range p.v)
  let t : State := {
    E := s.E ⊔ p.space
    finite := Submodule.finiteDimensional_sup _ _
    radius := max r M
    pos := s.pos.trans hsr
    support := sup_le (s.support.trans (window_mono hsr)) (hwin.trans (window_mono (le_max_left _ _))) }
  have hj' : 0 < j := by omega
  have hc : 0 < scale j (roundOf n) := by
    have := round_pos n
    unfold scale
    positivity
  have hδ : 0 ≤ slack j (roundOf n) := by unfold slack; positivity
  exact ⟨t, p, rfl, h.stays_orth hm ho, hsr,
    fun i => hR'.trans (hgeom.1 i).2,
    fun i => (hM (Set.mem_range_self i)).trans (le_max_right _ _),
    fun i k hik => hn.trans (hgeom.2.1 i k hik),
    h.cuts hd.2.le hF hK.le hδ hcut, h.error he.le herr, h.gain rfl hres hc hd.1.le hF⟩

structure Run (g : X) (w : ℕ → X) (j : ℕ) (ρ : ℝ) (S : ℕ → State) (P : ℕ → Packet) : Prop where
  initial : S 0 = State.start
  next : ∀ n, Visit g (w (Nat.unpair n).1) j n ρ (S n) (S (n+1)) (P n)

theorem run {g : X} (H : HilbertSupply g) {j : ℕ} (hj : 11 ≤ j) {ρ : ℝ} (hρ : 0 < ρ)
    {w : ℕ → X} (hw : ∀ k, ∃ r, w k ∈ window r) :
    ∃ S P, Run g w j ρ S P := by
  choose t p ht using fun (n : ℕ) (s : State) => visit H hj hρ s (hw (Nat.unpair n).1) n
  let S : ℕ → State := Nat.rec State.start t
  exact ⟨S, fun n => p n (S n), rfl, fun n => ht n (S n)⟩

namespace Run

variable {g : X} {w : ℕ → X} {j : ℕ} {ρ : ℝ} {S : ℕ → State} {P : ℕ → Packet}
    (h : Run g w j ρ S P)

include h

theorem mono : Monotone (fun k => (S k).E) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [(h.next n).range_eq]
  exact le_sup_left

theorem radius_mono : Monotone (fun k => (S k).radius) :=
  monotone_nat_of_le_succ fun n => (h.next n).nested

theorem orthogonal : Ortho P := by
  intro i k hik x hx y hy
  have hi : (P i).space ≤ (S (i+1)).E := by rw [(h.next i).range_eq]; exact le_sup_right
  exact (h.next k).orth _ (h.mono hik (hi hx)) _ hy

theorem pair_gap {i k : ℕ} (hik : i < k) (a : Fin (P i).n) (b : Fin (P k).n) :
    (k : ℝ) < |(P i).a a - (P k).a b| := by
  have h₁ : |(P i).a a| ≤ (S k).radius := ((h.next i).bound a).trans (h.radius_mono hik)
  have h₂ := (h.next k).far b
  have h₃ := abs_sub_abs_le_abs_sub ((P k).a b) ((P i).a a)
  rw [abs_sub_comm] at h₃
  linarith

theorem gaps : Gaps (shift P) := by
  intro R
  obtain ⟨m, hm⟩ := exists_nat_gt R
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((birth_tendsto P).eventually (eventually_ge_atTop m))
  refine ⟨N, fun r hr t ht hne => ?_⟩
  obtain ⟨⟨i,a⟩, rfl⟩ := (order P).surjective r
  obtain ⟨⟨k,b⟩, rfl⟩ := (order P).surjective t
  have hidx (l : ℕ) (v : Fin (P l).n) : birthBlock (sizes_pos P) (order P ⟨l,v⟩) = l :=
    congrArg Sigma.fst ((order P).symm_apply_apply ⟨l,v⟩)
  have hi := hN _ hr
  have hk := hN _ ht
  rw [hidx] at hi hk
  have hi' : R < i := hm.trans_le (by exact_mod_cast hi)
  have hk' : R < k := hm.trans_le (by exact_mod_cast hk)
  rw [shift_order, shift_order]
  rcases lt_trichotomy i k with hlt | rfl | hgt
  · exact hk'.trans (h.pair_gap hlt a b)
  · exact hi'.trans ((h.next i).gaps a b (by intro he; subst b; exact hne rfl))
  · rw [abs_sub_comm]
    exact hi'.trans (h.pair_gap hgt b a)

theorem subset_span (n : ℕ) : (S n).E ≤ Submodule.span ℝ (Set.range (atom P)) := by
  induction n with
  | zero =>
    rw [h.initial]
    exact bot_le
  | succ n ih =>
    rw [(h.next n).range_eq]
    refine sup_le ih (Submodule.span_le.mpr ?_)
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨order P ⟨n,i⟩, atom_order P n i⟩

end Run
end SCSUpdate.Hilbert
