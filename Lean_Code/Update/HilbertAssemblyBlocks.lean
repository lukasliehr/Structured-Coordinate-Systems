module

public import Lean_Code.Update.HilbertAssemblyRational
public import Lean_Code.ShowcaseProofs.D.FiniteBlockSynthesis

@[expose] public section

/-! Orthogonal finite blocks. Only the single block containing the cut
contributes a nontrivial factor to the norm estimate. -/
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter StructuredBases ShowcaseProofs
open scoped ENNReal Topology RealInnerProductSpace
namespace SCSUpdate.Hilbert

structure Packet where
  n : ℕ
  hn : 0 < n
  v : Fin n → X
  ne : ∀ i, v i ≠ 0
  a : Fin n → ℝ

namespace Packet

def mix (p : Packet) (c : Fin p.n → ℝ) : X := ∑ i, c i • p.v i

def space (p : Packet) := Submodule.span ℝ (Set.range p.v)

theorem mix_mem (p : Packet) (c : Fin p.n → ℝ) : p.mix c ∈ p.space :=
  (Submodule.mem_span_range_iff_exists_fun ℝ).mpr ⟨c, rfl⟩

def Cuts (p : Packet) (C : ℝ) : Prop :=
  ∀ k (c : Fin p.n → ℝ), ‖p.mix (fun i => if i.val < k then c i else 0)‖ ≤ C * ‖p.mix c‖

def Error (p : Packet) (u : X) (e : ℝ) : Prop :=
  ∀ c : Fin p.n → ℝ, ‖(∑ i, c i • translateClass (p.a i) u) - p.mix c‖ ≤ e * ‖p.mix c‖

end Packet

variable (P : ℕ → Packet)

def sizes (j : ℕ) := (P j).n

theorem sizes_pos (j : ℕ) : 0 < sizes P j := (P j).hn

def order : (Σ j, Fin (P j).n) ≃ ℕ := blockIndexEquiv (sizes_pos P)

def atom (k : ℕ) := (P ((order P).symm k).1).v ((order P).symm k).2

def shift (k : ℕ) := (P ((order P).symm k).1).a ((order P).symm k).2

theorem atom_order (j : ℕ) (i : Fin (P j).n) :
    atom P (order P ⟨j,i⟩) = (P j).v i := by
  unfold atom
  rw [Equiv.symm_apply_apply]

theorem shift_order (j : ℕ) (i : Fin (P j).n) :
    shift P (order P ⟨j,i⟩) = (P j).a i := by
  unfold shift
  rw [Equiv.symm_apply_apply]

theorem birth_tendsto : Tendsto (birthBlock (sizes_pos P)) atTop atTop := by
  refine tendsto_atTop.2 fun k => ?_
  filter_upwards [eventually_ge_atTop (blockOffset (sizes P) (k+1))] with n hn
  exact (lt_of_not_ge (mt (birthBlock_le_iff (sizes_pos P) n k).mp hn.not_gt)).le

def Ortho : Prop :=
  ∀ i j, i < j → ∀ x ∈ (P i).space, ∀ y ∈ (P j).space, ⟪x,y⟫ = 0

theorem ortho_sq {x y : X} (h : ⟪x,y⟫ = 0) : ‖x+y‖^2 = ‖x‖^2 + ‖y‖^2 := by
  simpa only [pow_two] using (norm_add_sq_eq_norm_sq_add_norm_sq_iff_real_inner_eq_zero x y).mpr h

theorem energy (h : Ortho P) (c : ∀ j, Fin (P j).n → ℝ) (N : ℕ) :
    ‖∑ j ∈ Finset.range N, (P j).mix (c j)‖ ^ 2 =
      ∑ j ∈ Finset.range N, ‖(P j).mix (c j)‖ ^ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ,
      ortho_sq ?_, ih]
    rw [sum_inner]
    exact Finset.sum_eq_zero fun j hj =>
      h j N (Finset.mem_range.mp hj) _ ((P j).mix_mem _) _ ((P N).mix_mem _)

theorem prefix_mask (u : ℕ → X) (k : ℕ) (d : ℕ →₀ ℝ) :
    finitePrefix u k d = Finsupp.linearCombination ℝ (fun i => if i < k then u i else 0) d := by
  let m := max k (d.support.sup id + 1)
  have hk : k ≤ m := le_max_left _ _
  have hm (i : ℕ) (hi : i ∈ d.support) : i < m :=
    lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)) (le_max_right _ _)
  rw [← finitePrefix_eq_linearCombination _ _ hm, finitePrefix_apply, finitePrefix_apply]
  simp only [smul_ite, smul_zero, ← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

variable {P} {C : ℕ → ℝ}

theorem mixed_cut (hl : ∀ j, 1 ≤ C j) (hc : ∀ j, (P j).Cuts (C j))
    (k j : ℕ) (c : Fin (P j).n → ℝ) :
    ‖(P j).mix (fun i => if order P ⟨j,i⟩ < k then c i else 0)‖ ≤
      C (birthBlock (sizes_pos P) k) * ‖(P j).mix c‖ := by
  let t := birthBlock (sizes_pos P) k
  have he (i : Fin (P j).n) : order P ⟨j,i⟩ = blockOffset (sizes P) j + i.val := rfl
  rcases lt_trichotomy j t with hj | hj | hj
  · have hs (i : Fin (P j).n) : order P ⟨j,i⟩ < k := by
      have h := (blockOffset_strictMono (sizes_pos P)).monotone (show j+1 ≤ t from hj)
      have h' := h.trans (blockOffset_birthBlock_le (sizes_pos P) k)
      rw [blockOffset_succ] at h'
      rw [he]
      exact lt_of_lt_of_le (Nat.add_lt_add_left i.isLt _) h'
    simp only [ite_eq_left (hs _)]
    exact le_mul_of_one_le_left (norm_nonneg _) (hl _)
  · have hmask (i : Fin (P j).n) : order P ⟨j,i⟩ < k ↔ i.val < k - blockOffset (sizes P) j := by
      rw [he]
      omega
    rw [show birthBlock (sizes_pos P) k = j from hj.symm]
    simp only [hmask]
    exact hc j _ _
  · have hs (i : Fin (P j).n) : ¬order P ⟨j,i⟩ < k := by
      have h := (blockOffset_strictMono (sizes_pos P)).monotone (show t+1 ≤ j from hj)
      have h' := ((birthBlock_le_iff (sizes_pos P) k t).mp le_rfl).trans_le h
      rw [he]
      omega
    have hn : 0 ≤ C t := zero_le_one.trans (hl _)
    simp only [ite_eq_right (hs _), Packet.mix, zero_smul, Finset.sum_const_zero, norm_zero]
    exact mul_nonneg hn (norm_nonneg _)

theorem finite_cut (h : Ortho P) (hl : ∀ j, 1 ≤ C j) (hc : ∀ j, (P j).Cuts (C j))
    (k : ℕ) (d : ℕ →₀ ℝ) :
    ‖finitePrefix (atom P) k d‖ ≤ C (birthBlock (sizes_pos P) k) *
      ‖Finsupp.linearCombination ℝ (atom P) d‖ := by
  obtain ⟨N, hN⟩ := D.exists_blockSum_eq (X := X) (order P) d
  let c (j : ℕ) (i : Fin (P j).n) := d (order P ⟨j,i⟩)
  let c' (j : ℕ) (i : Fin (P j).n) := if order P ⟨j,i⟩ < k then c j i else 0
  have he : finitePrefix (atom P) k d = ∑ j ∈ Finset.range N, (P j).mix (c' j) := by
    rw [prefix_mask, hN]
    simp only [Packet.mix, c', c, smul_ite, ite_smul, smul_zero, zero_smul, atom_order]
  have he' : Finsupp.linearCombination ℝ (atom P) d =
      ∑ j ∈ Finset.range N, (P j).mix (c j) := by
    rw [hN]
    simp only [Packet.mix, c, atom_order]
  have hn : 0 ≤ C (birthBlock (sizes_pos P) k) := zero_le_one.trans (hl _)
  rw [he, he', ← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow,
    energy P h c' N, energy P h c N, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (mixed_cut hl hc k j (c j)) _

/-- The uniform cut estimate supplies the basis. Extending each finite cut
with its own bound gives the sharp asymptotic conclusion. -/
theorem reference {D : ℝ} (h : Ortho P) (hl : ∀ j, 1 ≤ C j)
    (hu : ∀ j, C j ≤ D) (ht : Tendsto C atTop (𝓝 1)) (hc : ∀ j, (P j).Cuts (C j))
    (hd : Dense (Submodule.span ℝ (Set.range (atom P)) : Set X)) :
    ∃ b : B ℝ 2, (∀ j i, b (order P ⟨j,i⟩) = (P j).v i) ∧ AM b ∧ ∀ n, ‖b.proj n‖ ≤ D := by
  have hn (k : ℕ) : atom P k ≠ 0 := (P _).ne _
  have hd' : DenseRange (Finsupp.linearCombination ℝ (atom P)) := by
    change Dense (↑(LinearMap.range (Finsupp.linearCombination ℝ (atom P))) : Set X)
    rwa [Finsupp.range_linearCombination]
  have hD : 0 ≤ D := zero_le_one.trans ((hl 0).trans (hu _))
  have hcut (N : ℕ) (d : ℕ →₀ ℝ) : ‖finitePrefix (atom P) N d‖ ≤
      D * ‖Finsupp.linearCombination ℝ (atom P) d‖ :=
    (finite_cut h hl hc N d).trans (mul_le_mul_of_nonneg_right (hu _) (norm_nonneg _))
  have hexp (x : X) : Tendsto
      (fun N => ∑ n ∈ Finset.range N, extendedCoordinate ℝ (atom P) n x • atom P n)
      atTop (𝓝 x) := by
    simpa [extendedPrefix_eq_sum hn hd' hcut] using extendedPrefix_tendsto hd' hD hcut x
  let b := ofCoord (atom P) (extendedCoordinate ℝ (atom P))
    (fun n m => extendedCoordinate_basis hd' hcut n (hn n) m) hexp
  have he (N : ℕ) : ‖b.proj N‖ ≤ C (birthBlock (sizes_pos P) N) := by
    unfold b
    rw [ofCoord_proj, ← extendedPrefix_eq_sum hn hd' hcut]
    exact LinearMap.opNorm_extendOfNorm_le hd' (zero_le_one.trans (hl _)) (finite_cut h hl hc N)
  refine ⟨b, atom_order P, ?_, fun n => (he n).trans (hu _)⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (ht.comp (birth_tendsto P))
    ((eventually_gt_atTop 0).mono fun _ hn => one_le_norm_proj b hn) (Eventually.of_forall he)

end SCSUpdate.Hilbert
