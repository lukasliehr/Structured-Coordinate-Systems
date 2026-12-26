module

public import Lean_Code.ShowcaseProofs.D.TupleGuardNorm
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Order.PiLex

@[expose] public section

/-! Lexicographic prefixes as disjoint unions of boxes (Showcase D, lemma Uprefix). -/

noncomputable section
open Finset Set
open scoped ENNReal

namespace ShowcaseProofs.D

variable {r : ℕ} {K : Type*} [LinearOrder K]

/-- Strict prefixes in the first-coordinate-major lexicographic order. -/
def tupleLexOpenPrefix (a : Fin r → K) : Set (Fin r → K) :=
  {x | toLex x < toLex a}

/-- Closed prefixes in the first-coordinate-major lexicographic order. -/
def tupleLexClosedPrefix (a : Fin r → K) : Set (Fin r → K) :=
  {x | toLex x ≤ toLex a}

/-- The tuples whose first differing coordinate is `i` and is smaller than that of `a`. -/
def tupleLexBox (a : Fin r → K) (i : Fin r) : Set (Fin r → K) :=
  {x | (∀ j < i, x j = a j) ∧ x i < a i}

theorem tupleLexBox_eq_pi (a : Fin r → K) (i : Fin r) :
    tupleLexBox a i =
      Set.pi Set.univ (fun j => if j < i then {a j} else if j = i then Iio (a j) else Set.univ) := by
  ext x
  change ((∀ j < i, x j = a j) ∧ x i < a i) ↔ _
  simp only [Set.mem_pi, Set.mem_univ, true_implies]
  constructor
  · rintro ⟨hpre, hi⟩ j
    rcases lt_trichotomy j i with hj | rfl | hj
    · simp [hj, hpre j hj]
    · simp [hi]
    · simp [not_lt_of_gt hj, ne_of_gt hj]
  · intro h
    exact ⟨fun j hj => by simpa only [ite_eq_left hj, mem_singleton_iff] using h j,
      by simpa only [lt_irrefl, ite_false, ite_true, Set.mem_Iio] using h i⟩

theorem tupleLexBox_pairwise_disjoint (a : Fin r → K) : Pairwise (fun i j => Disjoint (tupleLexBox a i) (tupleLexBox a j)) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro x hi hj
  rcases lt_or_gt_of_ne hij with hij | hji
  · exact (ne_of_lt hi.2) (hj.1 i hij)
  · exact (ne_of_lt hj.2) (hi.1 j hji)

theorem tupleLexOpenPrefix_eq_iUnion (a : Fin r → K) :
    tupleLexOpenPrefix a = ⋃ i, tupleLexBox a i := by
  ext x
  change Pi.Lex (· < ·) (· < ·) x a ↔ _
  rw [Set.mem_iUnion]
  rfl

theorem tupleLexClosedPrefix_eq_union (a : Fin r → K) :
    tupleLexClosedPrefix a = tupleLexOpenPrefix a ∪ {a} := by
  ext x
  change toLex x ≤ toLex a ↔ toLex x < toLex a ∨ x ∈ ({a} : Set (Fin r → K))
  simp only [le_iff_lt_or_eq, Set.mem_singleton_iff, toLex_inj]
  rfl

theorem disjoint_tupleLexOpenPrefix_singleton (a : Fin r → K) :
    Disjoint (tupleLexOpenPrefix a) {a} := by
  rw [Set.disjoint_left]
  rintro x hx rfl
  exact lt_irrefl (toLex x) hx

private theorem indicator_tupleLexOpenPrefix (a : Fin r → K) (b : (Fin r → K) → ℝ) :
    (tupleLexOpenPrefix a).indicator b = ∑ i, (tupleLexBox a i).indicator b := by
  classical
  ext x
  rw [Finset.sum_apply]
  by_cases hx : x ∈ tupleLexOpenPrefix a
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (tupleLexOpenPrefix_eq_iUnion a ▸ hx)
    rw [indicator_of_mem hx, sum_eq_single_of_mem i (mem_univ i), indicator_of_mem hi]
    intro j _ hj
    exact indicator_of_notMem (fun hj' => Set.disjoint_left.mp
      (tupleLexBox_pairwise_disjoint a hj) hj' hi) _
  · rw [indicator_of_notMem hx, sum_eq_zero]
    intro i _
    exact indicator_of_notMem (fun hi => hx (tupleLexOpenPrefix_eq_iUnion a ▸ Set.mem_iUnion.mpr ⟨i, hi⟩)) _

private theorem indicator_tupleLexClosedPrefix (a : Fin r → K) (b : (Fin r → K) → ℝ) :
    (tupleLexClosedPrefix a).indicator b =
      (∑ i, (tupleLexBox a i).indicator b) + ({a} : Set (Fin r → K)).indicator b := by
  rw [tupleLexClosedPrefix_eq_union, indicator_union_of_disjoint (disjoint_tupleLexOpenPrefix_singleton a),
    ← indicator_tupleLexOpenPrefix]
  rfl

private theorem seminorm_finset_sum_le {V I : Type*} [AddCommGroup V] [Module ℝ V]
    (U : Seminorm ℝ V) (f : I → V) (T : Finset I) : U (∑ i ∈ T, f i) ≤ ∑ i ∈ T, U (f i) := by
  classical
  induction T using Finset.induction_on with
  | empty => rw [sum_empty, sum_empty, map_zero]
  | insert i T hi hT =>
    rw [sum_insert hi, sum_insert hi]
    exact (map_add_le_add U _ _).trans (add_le_add le_rfl hT)

theorem seminorm_tupleLexOpenPrefix_le (U : Seminorm ℝ ((Fin r → K) → ℝ))
    (a : Fin r → K) (b : (Fin r → K) → ℝ) (C : ℝ)
    (hC : ∀ i, U ((tupleLexBox a i).indicator b) ≤ C * U b) :
    U ((tupleLexOpenPrefix a).indicator b) ≤ (r : ℝ) * C * U b := by
  rw [indicator_tupleLexOpenPrefix]
  refine (seminorm_finset_sum_le U _ _).trans ((sum_le_sum fun i _ => hC i).trans_eq ?_)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

theorem seminorm_tupleLexClosedPrefix_le (U : Seminorm ℝ ((Fin r → K) → ℝ))
    (a : Fin r → K) (b : (Fin r → K) → ℝ) (C D : ℝ)
    (hC : ∀ i, U ((tupleLexBox a i).indicator b) ≤ C * U b)
    (hD : U (({a} : Set (Fin r → K)).indicator b) ≤ D * U b) :
    U ((tupleLexClosedPrefix a).indicator b) ≤ ((r : ℝ) * C + D) * U b := by
  rw [indicator_tupleLexClosedPrefix, ← indicator_tupleLexOpenPrefix]
  exact (map_add_le_add U _ _).trans ((add_le_add
    (seminorm_tupleLexOpenPrefix_le U a b C hC) hD).trans_eq (by ring))

/-- The open and closed bounds also give a common bound for the empty and full prefixes. -/
theorem seminorm_tupleLexPrefix_le (U : Seminorm ℝ ((Fin r → K) → ℝ))
    (C : ℝ) (hC : 1 ≤ C) (S : Set (Fin r → K)) (b : (Fin r → K) → ℝ)
    (hS : S = ∅ ∨ S = Set.univ ∨ (∃ a, S = tupleLexOpenPrefix a ∨ S = tupleLexClosedPrefix a))
    (hbox : ∀ a i, U ((tupleLexBox a i).indicator b) ≤ C * U b)
    (hsingle : ∀ a, U (({a} : Set (Fin r → K)).indicator b) ≤ C * U b) :
    U (S.indicator b) ≤ ((r : ℝ) + 1) * C * U b := by
  have hn : 0 ≤ U b := apply_nonneg U _
  have hcoef : 1 ≤ ((r : ℝ) + 1) * C :=
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (Nat.cast_nonneg r)) hC
  rcases hS with rfl | rfl | ⟨a, rfl | rfl⟩
  · rw [indicator_empty, ← Pi.zero_def, map_zero]
    exact mul_nonneg (zero_le_one.trans hcoef) hn
  · rw [indicator_univ]
    exact le_mul_of_one_le_left hn hcoef
  · refine (seminorm_tupleLexOpenPrefix_le U a b C (hbox a)).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) (zero_le_one.trans hC)) hn
  · simpa only [add_mul, one_mul] using seminorm_tupleLexClosedPrefix_le U a b C C (hbox a) (hsingle a)

section ReferenceNorm

variable [Fintype K] {p : ℝ≥0∞} [Fact (1 ≤ p)]

def tupleNormFactorSeminorm (M : Matrix (Fin r → Option K) (Fin r → K) ℝ) :
    Seminorm ℝ ((Fin r → K) → ℝ) :=
  (normSeminorm ℝ (FiniteLp (Fin r → Option K) ℝ p)).comp
    (({ toFun := countingArray
        map_add' := fun _ _ => lp.ext rfl
        map_smul' := fun _ _ => lp.ext rfl } :
          ((Fin r → Option K) → ℝ) →ₗ[ℝ] FiniteLp (Fin r → Option K) ℝ p).comp M.mulVecLin)

omit [LinearOrder K] in
private theorem tupleNormFactorSeminorm_apply
    (M : Matrix (Fin r → Option K) (Fin r → K) ℝ) (b : (Fin r → K) → ℝ) :
    tupleNormFactorSeminorm (p := p) M b = ‖countingArray (p := p) (M.mulVec b)‖ := rfl

/-- The tuple reference norm, packaged with its seminorm structure. -/
def tupleReferenceSeminorm (D : Matrix K K ℝ) (c : K → ℝ) (B w : ℝ) :
    Seminorm ℝ ((Fin r → K) → ℝ) :=
  tupleNormFactorSeminorm (p := p) (tupleFactorMatrix (fun _ : Fin r => weightedPositionAnalysis c w)) +
    ∑ t, tupleNormFactorSeminorm (p := p) (tupleFactorMatrix (tupleGuardFactor D c B w t))

theorem tupleReferenceSeminorm_apply (D : Matrix K K ℝ) (c : K → ℝ) (B w : ℝ)
    (b : (Fin r → K) → ℝ) :
    tupleReferenceSeminorm (p := p) D c B w b = tupleReferenceNorm (p := p) D c B w b := by
  simp only [tupleReferenceSeminorm, add_apply, _root_.sum_apply,
    tupleNormFactorSeminorm_apply, tupleReferenceNorm, tupleGuard]

theorem tupleReferenceNorm_lexPrefix_le (D : Matrix K K ℝ) (c : K → ℝ) (B w C : ℝ)
    (hC : 1 ≤ C) (S : Set (Fin r → K)) (b : (Fin r → K) → ℝ)
    (hS : S = ∅ ∨ S = Set.univ ∨ (∃ a, S = tupleLexOpenPrefix a ∨ S = tupleLexClosedPrefix a))
    (hbox : ∀ a i, tupleReferenceNorm (p := p) D c B w ((tupleLexBox a i).indicator b) ≤
      C * tupleReferenceNorm (p := p) D c B w b)
    (hsingle : ∀ a, tupleReferenceNorm (p := p) D c B w (({a} : Set (Fin r → K)).indicator b) ≤
      C * tupleReferenceNorm (p := p) D c B w b) :
    tupleReferenceNorm (p := p) D c B w (S.indicator b) ≤
      ((r : ℝ) + 1) * C * tupleReferenceNorm (p := p) D c B w b := by
  simp_rw [← tupleReferenceSeminorm_apply] at hbox hsingle ⊢
  exact seminorm_tupleLexPrefix_le _ C hC S b hS hbox hsingle

end ReferenceNorm

end ShowcaseProofs.D
