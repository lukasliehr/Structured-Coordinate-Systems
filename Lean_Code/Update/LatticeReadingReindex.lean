module

public import Lean_Code.Update.LatticeReading

@[expose] public section

/-! Permutations of reading inputs do not change the costs, peak or
comparison constant. -/
noncomputable section
set_option autoImplicit false

open Finset
namespace SCSUpdate.Lattice
namespace Readings

variable {I J H : Type} (R : Readings I) (e : J ≃ I)

def reindex : Readings J where
  K := R.K
  ch k := {
    G := (R.ch k).G
    f := (R.ch k).f
    env := (R.ch k).env
    dom := (R.ch k).dom
    mass := (R.ch k).mass
    pos := (R.ch k).pos
    a := (R.ch k).a ∘ e
    phase := (R.ch k).phase ∘ e
    unit j := (R.ch k).unit (e j) }

def reindexEquiv : R.Out ≃ (R.reindex e).Out := Equiv.refl _

theorem reindex_cost (p : ℝ) : (R.reindex e).cost p = R.cost p := rfl
theorem reindex_peak (C : ℝ) : (R.reindex e).peak C ↔ R.peak C := Iff.rfl

theorem reindex_coeff (p : ℝ) (i : J) (z : R.Out) :
    (R.reindex e).coeff p i (R.reindexEquiv e z) = R.coeff p (e i) z := rfl

theorem reindex_envelope (σ : I → ℝ) (p : ℝ) (i : J) (z : R.Out) :
    (R.reindex e).envelope (σ ∘ e) p i (R.reindexEquiv e z) = R.envelope σ p (e i) z := rfl

variable [Fintype I] [Fintype J]

theorem reindex_read (p : ℝ) (x : J → ℂ) :
    (fun z => (R.reindex e).read p x (R.reindexEquiv e z)) = R.read p (x ∘ e.symm) := by
  funext z
  change ∑ j, x j * R.coeff p (e j) z = ∑ i, x (e.symm i) * R.coeff p i z
  exact Fintype.sum_equiv e _ _ fun j => by rw [Equiv.symm_apply_apply]

theorem reindex_env (σ : I → ℝ) (p : ℝ) (x : J → ℝ) :
    (fun z => (R.reindex e).env (σ ∘ e) p x (R.reindexEquiv e z)) =
      R.env σ p (x ∘ e.symm) := by
  funext z
  change ∑ j, x j * R.envelope σ p (e j) z = ∑ i, x (e.symm i) * R.envelope σ p i z
  exact Fintype.sum_equiv e _ _ fun j => by rw [Equiv.symm_apply_apply]

variable {R} [Fintype H] {p C : ℝ} {A : Op I H}

theorem Observe.reindex (h : R.Observe p C A) :
    (R.reindex e).Observe p C (A.comp (LinearMap.funLeft ℝ ℝ e.symm)) := by
  obtain ⟨D,hD,hi⟩ := h.inverse
  constructor
  · intro x
    rw [← countNorm_reindex p (R.reindexEquiv e), reindex_read]
    exact h.upper (x ∘ e.symm)
  · refine ⟨D.comp (LinearMap.funLeft ℂ ℂ (R.reindexEquiv e)), ?_, ?_⟩
    · intro y
      have hh := hD (fun z => y (R.reindexEquiv e z))
      rw [countNorm_reindex] at hh
      exact hh
    · intro x
      change D (fun z => (R.reindex e).read p (lift x) (R.reindexEquiv e z)) = _
      rw [reindex_read]
      exact hi (x ∘ e.symm)

end Readings
end SCSUpdate.Lattice
