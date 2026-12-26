module

public import Lean_Code.Update.LatticeMeasureSharpBlocks

@[expose] public section

/-! Pair and triple readings for any finite profile which is one away from
two boundary windows. The exterior blocks are counted before applying the
uniform permutation estimate. -/

noncomputable section
open Finset
namespace SCSUpdate.SharpModel.Triples
open SCSUpdate.Lattice SCSUpdate.SharpModel.Dyadic

variable {N L W : ℕ}

def readEnergy (R : Readings (Fin N)) (x : Vec N) :=
  ∑ z, ‖R.read 2 (fun t => (x t : ℂ)) z‖ ^ 2

def envelopeEnergy (R : Readings (Fin N)) (x : Vec N) :=
  ∑ z, ‖R.env (fun _ => 1) 2 x.ofLp z‖ ^ 2

structure Estimates (b : Fin N → ℝ) (W L : ℕ) (R : Readings (Fin N)) : Prop where
  kill : R.read 2 (fun i => (b i : ℂ)) = 0
  cost : R.cost 2 ≤ 1 / Real.sqrt L
  peak : R.peak 1
  upper : ∀ x : Vec N, readEnergy R x ≤ 3 * ‖C L x‖^2
  upperEnv : ∀ x : Vec N, envelopeEnergy R x ≤ 3 * ‖C L x‖^2
  estimate : ∀ x : Vec N, (∑ i, x i) = 0 →
    |readEnergy R x - ‖C L x‖ ^ 2| ≤
      (40 * ((W:ℝ) + L) / N) * ‖C L x‖^2

private theorem interior_card {k m : ℕ} (h : 2*k ≤ m) :
    Fintype.card {u : Fin m // k ≤ u.val ∧ u.val + k < m} = m - 2*k := by
  let e : {u : Fin m // k ≤ u.val ∧ u.val + k < m} ≃ Fin (m-2*k) :=
    { toFun := fun u => ⟨u.val.val-k, by have := u.property; omega⟩
      invFun := fun u => ⟨⟨u.val+k, by omega⟩, by dsimp; omega⟩
      left_inv := fun u => Subtype.ext (Fin.ext (Nat.sub_add_cancel u.property.1))
      right_inv := fun u => Fin.ext (Nat.add_sub_cancel u.val k) }
  exact (Fintype.card_congr e).trans (Fintype.card_fin _)

private theorem loss_bound {k m i j : ℕ}
    (hL : 0 < L) (hd : m*L = N) (hs : 16*(W+L) ≤ N)
    (hk : k*L ≤ W+L) (hi : i = m-2*k) (hj : j = 2*k) :
    (4 * (j:ℝ) + 2) / i ≤ 40 * ((W:ℝ)+L) / N := by
  have hn : 0 < N := by omega
  have hk' : 16*k ≤ m := Nat.le_of_mul_le_mul_right (by
    rw [mul_assoc, hd]; omega) hL
  have hi' : m ≤ 2*i := by omega
  have hip : 0 < i := by
    have hm : 0 < m := Nat.pos_of_ne_zero (by intro h; rw [h,zero_mul] at hd; omega)
    omega
  have h1 : (N:ℝ) ≤ 2 * i * L := by
    exact_mod_cast (hd.ge.trans (Nat.mul_le_mul_right L hi'))
  have h2 : (j:ℝ) * L ≤ 2 * ((W:ℝ)+L) := by
    exact_mod_cast (show j*L ≤ 2*(W+L) by rw [hj,mul_assoc]; omega)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hw : (4*(j:ℝ)+2) * (2*L) ≤ 40*((W:ℝ)+L) := by
    linarith [Nat.cast_nonneg (α := ℝ) W,Nat.cast_nonneg (α := ℝ) L]
  exact (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4*(j:ℝ)+2)).trans
    ((by ring : (4*(j:ℝ)+2) * (2*i*L) = (4*(j:ℝ)+2) * (2*L) * i).trans_le
      (mul_le_mul_of_nonneg_right hw (by positivity)))

theorem exists_readings (b : Fin N → ℝ) (hb : ∀ i, b i ∈ Set.Icc (0:ℝ) 1)
    (hmid : ∀ i : Fin N, W ≤ i.val → i.val + W < N → b i = 1)
    (hL : 0 < L) (hd : L ∣ N) (hEven : 2 ∣ N / L) (hs : 16*(W+L) ≤ N) :
    ∃ R : Readings (Fin N), Estimates b W L R := by
  classical
  let k := (W+L-1) / L
  let m := N/L
  have hm : m*L = N := Nat.div_mul_cancel hd
  have hk : k*L ≤ W+L := (Nat.div_mul_le_self (W+L-1) L).trans (Nat.sub_le _ _)
  have hk' : W ≤ k*L := by
    have hh : W+L-1 < (k+1)*L := (Nat.div_lt_iff_lt_mul hL).mp (Nat.lt_succ_self k)
    rw [Nat.add_mul,one_mul] at hh
    omega
  have hkm : 16*k ≤ m := Nat.le_of_mul_le_mul_right (by rw [mul_assoc,hm]; omega) hL
  have hm16 : 16 ≤ m := Nat.le_of_mul_le_mul_right (by rw [hm]; omega) hL
  let good (u : Fin m) := k ≤ u.val ∧ u.val + k < m
  let I := {u : Fin m // good u}
  let J := {u : Fin m // ¬good u}
  let ρ : Fin (N/L) ≃ I ⊕ J := (Equiv.sumCompl good).symm
  have hI : Fintype.card I = m-2*k := interior_card (by omega)
  have hJ : Fintype.card J = 2*k := by
    have := Fintype.card_congr ρ
    rw [Fintype.card_sum, Fintype.card_fin, hI] at this
    unfold m at *
    omega
  have hI2 : 2 ≤ Fintype.card I := by omega
  let K := Fin (m/2 - 3*k)
  have hcard : Fintype.card I = Fintype.card ((J ⊕ K) × Bool) := by
    rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_sum,hJ]
    have hme : 2 ∣ m := hEven
    rw [show Fintype.card K = _ from Fintype.card_fin (m/2-3*k)]
    omega
  let e := Fintype.equivOfCardEq hcard
  let : NeZero (Fintype.card (J ⊕ K)) := ⟨by
    rw [Fintype.card_prod, Fintype.card_bool] at hcard
    omega⟩
  let loc := (Fintype.equivFin (J ⊕ K)).trans (residues _).symm
  let B (j : J) := (L:ℝ)⁻¹ * ∑ i ∈ cell N L j.val.val, b i
  have hc (u : Fin m) : (cell N L u.val).card = L :=
    cell_card hL ((Nat.mul_le_mul_right L u.isLt).trans_eq hm)
  have hB (j : J) : B j ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨mul_nonneg (by positivity) (sum_nonneg fun i _ => (hb i).1), ?_⟩
    unfold B
    refine (mul_le_mul_of_nonneg_left (sum_le_card_nsmul _ _ 1 (fun i _ => (hb i).2))
      (by positivity : 0 ≤ (L:ℝ)⁻¹)).trans_eq ?_
    rw [hc, nsmul_eq_mul, mul_one, inv_mul_cancel₀ (by positivity)]
  let A := Layout.blocks hL hd ρ e loc B hB
  have ha (u : Fin m) :
      A.totals b (ρ u) = (Real.sqrt L)⁻¹ * ∑ i ∈ cell N L u.val, b i :=
    Layout.blocks_apply hL hd ρ e loc B hB (WithLp.toLp 2 b) u
  have hi (i : I) : A.totals b (.inl i) = Real.sqrt L := by
    have he : ρ i.val = Sum.inl i := Equiv.sumCompl_symm_apply_of_pos i.property
    rw [← he, ha]
    have hu (j : Fin N) (hj : j ∈ cell N L i.val.val) : b j = 1 := by
      obtain ⟨hl,hr⟩ := (cell_bounds hL).mp hj
      have h1 := Nat.mul_le_mul_right L i.property.1
      have h2 := Nat.mul_le_mul_right L (Nat.succ_le_of_lt i.property.2)
      rw [Nat.succ_mul, Nat.add_mul, hm] at h2
      exact hmid j (by omega) (by omega)
    rw [sum_congr rfl hu, sum_const, hc, nsmul_eq_mul, mul_one]
    apply mul_left_cancel₀ (by positivity : Real.sqrt (L:ℝ) ≠ 0)
    rw [mul_inv_cancel_left₀ (by positivity), ← sq, Real.sq_sqrt (by positivity)]
  have hj (j : J) : A.totals b (.inr j) = Real.sqrt L * A.b j := by
    have he : ρ j.val = Sum.inr j := Equiv.sumCompl_symm_apply_of_neg j.property
    rw [← he, ha]
    change _ = _ * B j
    unfold B
    rw [← mul_assoc]
    congr 1
    apply mul_left_cancel₀ (by positivity : Real.sqrt (L:ℝ) ≠ 0)
    rw [mul_inv_cancel₀ (by positivity), ← mul_assoc, ← sq, Real.sq_sqrt (by positivity),
      mul_inv_cancel₀ (by positivity)]
  refine ⟨A.bank, A.kill b _ hi hj, A.cost.le.trans_eq (one_div _).symm, ?_, ?_, ?_, ?_⟩
  · intro π g
    refine (A.peak π g).trans ?_
    exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by exact_mod_cast hL))
  · exact fun x => (Layout.blocks_upper hL hd ρ e loc B hB x).1
  · exact fun x => (Layout.blocks_upper hL hd ρ e loc B hB x).2
  · intro x hx
    exact (Layout.blocks_estimate hL hd ρ e loc B hB hI2 x hx).trans
      (mul_le_mul_of_nonneg_right (loss_bound hL hm hs hk hI hJ) (sq_nonneg _))

end SCSUpdate.SharpModel.Triples
