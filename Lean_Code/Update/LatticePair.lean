module

public import Lean_Code.Update.LatticePairTransfer

@[expose] public section

/-! Reconstruction for a face and guard of the finite lattice.
The mixed-grid multipliers absorb the normalizing scalars, while the
axis phases depend only on the two fixed orders and the cycle lengths. -/
noncomputable section
set_option autoImplicit false

open Finset Filter ShowcaseProofs.D
open scoped ENNReal Topology ComplexConjugate
namespace SCSUpdate.Lattice
namespace Pairing

open Readings

open Sites

variable {F : Scale} {s ε p K : ℝ} (P : Setup F s ε)

def firstPower (F : Scale) (T : Finset (Fin F.d)) (i : Fin F.d) :=
  if i ∈ T then -F.ν else 0

def secondPower (F : Scale) (l i : Fin F.d) := if i < l then F.α else 0

def firstWeight (p : ℝ) (T : Finset P.Dims) (i : P.Dims) :=
  if i ∈ T then F.T P.k p else 1

def secondWeight (p : ℝ) (T : Finset P.Dims) (l i : P.Dims) :=
  if i < l then 1 else if i = l then Scale.P P.n P.a p else if i ∈ T then F.T P.k p else 1

theorem T_pos (hp : Setup.Valid F s p) : 0 < F.T P.k p :=
  zero_lt_one.trans_le ((P.bounds.E_one _ hp.covers).trans (P.bounds.E_le _ hp.covers))

theorem first_pos (hp : Setup.Valid F s p) (T : Finset P.Dims) (i : P.Dims) :
    0 < firstWeight P p T i := by
  unfold firstWeight
  split
  · exact T_pos P hp
  · exact one_pos

theorem second_pos (hp : Setup.Valid F s p) (T : Finset P.Dims) (l i : P.Dims) :
    0 < secondWeight P p T l i := by
  unfold secondWeight
  have ht := T_pos P hp
  have hn := NeZero.pos (size P.n P.a)
  unfold Scale.P
  split_ifs <;> positivity

theorem first (hK : 1 ≤ K) (hp : Setup.Valid F s p) (T : Finset P.Dims)
    (hu : Good p K (phase P.k F.ν)) (i : P.Dims) :
    BiFactor p K (P.mag p T i) (firstPower F T i) 0 (firstWeight P p T i) := by
  unfold Setup.mag firstPower firstWeight
  split_ifs
  · have hv : F.ν < 1 := by
      linarith [F.hv', inv_pos.mpr (zero_lt_one.trans F.W.lower)]
    have he := line_pair (F.W.pos hp.covers) (zero_le_one.trans hK) zero_le_one
      (line_label F.hv hv hu (F.T P.k p)) (line_id (m := size P.n P.a) le_rfl)
    rw [mul_one, mul_one] at he
    exact he
  · simpa only [one_smul] using (bi_scalar (m := P.k) (n := size P.n P.a) (p := p) hK 1)

theorem second (hK : 1 ≤ K) (hp : Setup.Valid F s p) (T : Finset P.Dims) (l : P.Dims)
    (hu : Good p K (phase (size P.n P.a) F.α)) (i : P.Dims) :
    BiFactor p K (P.guardMag p T l i) 0 (secondPower F l i) (secondWeight P p T l i) := by
  unfold Setup.guardMag secondPower secondWeight
  split_ifs
  · have ha : F.α < 1 := F.ha'.trans (inv_lt_one_of_one_lt₀ (F.W.lower.trans F.W.order))
    have he := line_pair (F.W.pos hp.covers) zero_le_one (zero_le_one.trans hK)
      (line_id (m := P.k) le_rfl) (line_diff F.ha ha hu)
    rw [one_mul, one_mul] at he
    exact he
  · exact bi_scalar hK _
  · exact bi_scalar hK _
  · simpa only [one_smul] using (bi_scalar (m := P.k) (n := size P.n P.a) (p := p) hK 1)

theorem Good.mono {I : Type} [Fintype I] {U : COp I I} {K' : ℝ}
    (h : Good p K U) (hk : K ≤ K') : Good p K' U :=
  ⟨fun x => (h.1 x).trans (mul_le_mul_of_nonneg_right hk (countNorm_nonneg _ _)),
    fun x => (h.2 x).trans (mul_le_mul_of_nonneg_right hk (countNorm_nonneg _ _))⟩

end Pairing

open Pairing in
theorem pairDecode : PairDecode := by
  intro F s _
  obtain ⟨B,hB,hb⟩ := good_phase F.W F.ν
  obtain ⟨D,hD,hd⟩ := good_phase F.W F.α
  let K := max B D
  have hK : 1 ≤ K := hB.trans (le_max_left _ _)
  have hK' := zero_le_one.trans hK
  choose C hC h using fun (T : Finset (Fin F.d)) (l : Fin F.d) =>
    uniform F.W (firstPower F T) (secondPower F l) (show 0 ≤ K^F.d by positivity)
  have hn : 0 ≤ ∑ T, ∑ l, C T l := sum_nonneg fun T _ => sum_nonneg fun l _ => hC T l
  refine ⟨1 + ∑ T, ∑ l, C T l, by linarith, ?_⟩
  intro ε P p hp T l w hw
  have hN : 2 ≤ Sites.size P.n P.a := by
    have := P.hN
    have := P.bounds.H_pos
    omega
  have h₁ := (hb P.k P.bounds.k_ge p hp.covers).mono (le_max_left B D)
  have h₂ := (hd _ hN p hp.covers).mono (le_max_right B D)
  have hu := mul_pos hw (prod_pos (s := univ) (fun i _ => first_pos P hp T i))
  have hv := mul_pos one_pos (prod_pos (s := univ) (fun i _ => second_pos P hp T l i))
  have hA := normal_tensor (F.W.pos hp.covers) hK' (first P hK hp T h₁) hu
  have hB := normal_tensor (F.W.pos hp.covers) hK' (second P hK hp T l h₂) hv
  rw [one_smul] at hB
  have bound : C T l ≤ 1 + ∑ t, ∑ i, C t i :=
    (single_le_sum (f := C T) (fun i _ => hC T i) (mem_univ l)).trans
      ((single_le_sum (f := fun t => ∑ i, C t i)
        (fun t _ => sum_nonneg fun i _ => hC t i) (mem_univ T)).trans
        (le_add_of_nonneg_left zero_le_one))
  exact (h T l P.k _ P.bounds.k_ge hN p hp.covers _ _ hu hv _ _ hA hB).mono bound

end SCSUpdate.Lattice
