module

public import Lean_Code.Update.ChannelsShift

@[expose] public section

/-! Simultaneous channel realization (Lemma 10.1). Four phase readings
over a free cube handle arbitrary unit complex phases exactly. Only the
boundary contributes to the translation error. -/
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter
open scoped ENNReal Topology
namespace SCSUpdate.Channels

open Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- Joint realization of all finite measurements by one nonnegative step
function, with an exact energy identity at exponent two. -/
theorem realize (C : κ → Channel ι) : Tags C := by
  intro σ lam hσ hlam J hJ hJ' τ B hτ
  obtain ⟨M, hM, hb⟩ := finite_bound (fun v : Label C => (C v.1).env v.2)
  have hbound (k : κ) (g : (C k).G) : (C k).env g ≤ M :=
    (le_abs_self _).trans (hb ⟨k,g⟩)
  obtain ⟨d,hd⟩ := side C (zero_lt_one.trans_le hM) hτ hJ
  obtain ⟨e,hinj,he⟩ := center C hlam d
  obtain ⟨T,A,hA⟩ := place (weight C) e (weight_pos C) hinj lam B
  let q := track C σ d
  have hq : ∀ k i, ‖q k i‖ = 1 := track_norm C σ hσ
  refine ⟨A.raw (amp C q), T, hA.top, A.raw_step _, raw_nonneg A hq,
    ?_, ?_, ?_, fun _ hr => raw_cost A hq hr, fun _ h h' => raw_sup A hq h h', ?_⟩
  · intro x hx
    obtain ⟨a,ha⟩ := A.raw_ne hx
    exact hA.support a ha
  · intro i x hx
    obtain ⟨a,ha⟩ := A.raw_ne hx
    exact hA.shifted a i x ha
  · intro p hp
    let : Fact (1 ≤ p) := ⟨hp⟩
    exact (Lp.memLp (A.write p (amp C q))).ae_eq (A.write_ae p _)
  · intro p inst hp
    have hp1 : 1 < p.toReal := hJ' hp
    have hp0 := zero_lt_one.trans hp1
    exact ⟨U A q p, D A q p, DU A hq, norm_U A hq hp0, norm_D A hq hp1.le,
      U_support A hA.support, D_agree A hA.support,
      total_error hA he hσ hp0 hτ hbound (hd _ hp), fun h => norm_U_sq A hq h⟩

end SCSUpdate.Channels
