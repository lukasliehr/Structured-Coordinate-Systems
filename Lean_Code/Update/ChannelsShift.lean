module

public import Lean_Code.Update.ChannelsBoundary

@[expose] public section

/-! The two boundary masks are paired by the joint permutation. Away
from these masks, signed translation agrees with the proposed embedding
exactly on each tile. -/
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter
open scoped ENNReal Topology
namespace SCSUpdate.Channels

open Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ] {d : ℕ} {C : κ → Channel ι}
    {σ lam : ι → ℝ} {e : Index C (Cube ι d) → ℝ} {B T : ℝ} {A : Layout (β := Cube ι d) C}
    (hA : Placement (weight C) e lam B T A)
    (he : ∀ i a, a.2.1 i ≠ Fin.last d → e (advance C i d a) = e a + lam i)

include hA he

theorem interior (σ : ι → ℝ) (r : ℝ) (i : ι) (x : ℝ) :
    let a := amp C (track C σ d)
    let b := put C (track C σ d) r (column C σ r i)
    σ i * A.raw (a - face i (Equiv.refl _) a) (x - lam i) =
      A.raw (b - face i (advance C i d) b) x := by
  intro a b
  rw [Tiles.raw, Tiles.raw, Finset.mul_sum]
  conv_rhs => rw [← Equiv.sum_comp (advance C i d)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hface : face i (Equiv.refl _) a j = if j.2.1 i = Fin.last d then a j else 0 := rfl
  rw [Pi.sub_apply, hface]
  simp only [Pi.sub_apply, face, Equiv.symm_apply_apply]
  by_cases hj : j.2.1 i = Fin.last d
  · simp [hj]
  simp only [ite_eq_right hj, sub_zero]
  have hm := hA.moves j (advance C i d j) (lam i) (weight_advance i j).symm (he i j hj) x
  by_cases hx : x - lam i ∈ A.cell j
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hm.mp hx)]
    exact (amp_advance C σ r i j hj).symm
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt hm.mpr hx), mul_zero]

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit hA he in
private theorem switch_sub {V : Type} [AddCommGroup V] {a b c d : V} (h : a - b = c - d) :
    a - c = b - d := by
  calc a - c = a - b - c + b := by abel
       _ = b - d := by rw [h]; abel

theorem column_error (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (hp : 0 < p.toReal) {M τ : ℝ} (hτ : 0 < τ) (hM : ∀ k g, (C k).env g ≤ M)
    (hs : total C / (↑(d+1) : ℝ) * (2*M)^p.toReal ≤ (τ/2)^p.toReal)
    (v : L ℝ p) (hv : v =ᵐ[volume] A.raw (amp C (track C σ d))) (i : ι) :
    ‖σ i • translateClass (lam i) v - U A (track C σ d) p (column C σ p.toReal i)‖ ≤ τ := by
  let a := amp C (track C σ d)
  let b := put C (track C σ d) p.toReal (column C σ p.toReal i)
  let a' := face i (Equiv.refl _) a
  let b' := face i (advance C i d) b
  have ha (j) : |a j| ≤ 2*M := by
    have hu := amp_bound (C := C) (track_norm C σ hσ) j
    rw [abs_of_nonneg hu.1]
    exact hu.2.trans (mul_le_mul_of_nonneg_left (hM _ _) (by norm_num))
  have hb (j) : |b j| ≤ 2*M := signal_column_le C σ hσ _ i hM j
  have h₁ : ‖A.write p a'‖ ≤ τ/2 := face_norm A hp hτ hs i (Equiv.refl _) (fun _ => rfl) a ha
  have h₂ : ‖A.write p b'‖ ≤ τ/2 := face_norm A hp hτ hs i (advance C i d) (weight_advance i) b hb
  let L : L ℝ p →ₗᵢ[ℝ] L ℝ p := Lp.compMeasurePreservingₗᵢ ℝ (fun x : ℝ => x - lam i)
    (measurePreserving_sub_right volume (lam i))
  have hh : σ i • L (A.write p (a - a')) = A.write p (b - b') := by
    have hm : L (A.write p (a - a')) =ᵐ[volume] fun x => A.raw (a-a') (x - lam i) :=
      (Lp.coeFn_compMeasurePreserving (A.write p (a-a'))
        (measurePreserving_sub_right volume (lam i))).trans
        ((measurePreserving_sub_right volume (lam i)).quasiMeasurePreserving.ae_eq_comp
          (A.write_ae p (a-a')))
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul (σ i) (L (A.write p (a-a'))), hm, A.write_ae p (b-b')]
      with t h₁ h₂ h₃
    rw [h₁, Pi.smul_apply, h₂, h₃]
    exact interior hA he σ p.toReal i t
  rw [map_sub, map_sub, map_sub, smul_sub] at hh
  have hv' : v = A.write p a := Lp.ext (hv.trans (A.write_ae _ _).symm)
  change ‖σ i • L v - A.write p b‖ ≤ τ
  rw [hv', show σ i • L (A.write p a) - A.write p b =
      σ i • L (A.write p a') - A.write p b' from switch_sub hh]
  refine (norm_sub_le _ _).trans ?_
  have hsn : ‖σ i‖ = 1 := by rcases hσ i with h | h <;> simp [h]
  rw [norm_smul, hsn, one_mul, L.norm_map]
  linarith

theorem total_error (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (hp : 0 < p.toReal) {M τ : ℝ} (hτ : 0 < τ) (hM : ∀ k g, (C k).env g ≤ M)
    (hs : total C / (↑(d+1) : ℝ) * (2*M)^p.toReal ≤ (τ/2)^p.toReal)
    (v : L ℝ p) (hv : v =ᵐ[volume] A.raw (amp C (track C σ d))) (x : ι → ℝ) :
    ‖(∑ i, (σ i * x i) • translateClass (lam i) v) -
        U A (track C σ d) p (output C σ p.toReal x)‖ ≤ τ * ∑ i, |x i| := by
  change ‖_ - U A (track C σ d) p (∑ i, x i • column C σ p.toReal i)‖ ≤ _
  rw [map_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [map_smul, mul_comm (σ i), mul_smul, ← smul_sub, norm_smul, Real.norm_eq_abs, mul_comm τ]
  exact mul_le_mul_of_nonneg_left (column_error hA he hσ hp hτ hM hs v hv i) (abs_nonneg _)

end SCSUpdate.Channels
