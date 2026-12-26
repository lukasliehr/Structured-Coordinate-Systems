module

public import Lean_Code.Update.SharpScalar
public import Lean_Code.Update.SharpModelEmbed
public import Lean_Code.Update.SharpModelAlternating

@[expose] public section

/-! Sampling the plateau at the punctured sites of a finite dyadic interval. -/
noncomputable section
namespace SCSUpdate.SharpModel.Scalar
open SCSUpdate.SharpModel.Dyadic
open SCSUpdate.SharpModel.Cycle (punctured compactPos insertAt)
open Finset
open scoped InnerProductSpace
variable {Q n a w m : ℕ} [NeZero Q]

def sample (n : ℕ) (b : Arr Q) : Vec (2*n) :=
  WithLp.toLp 2 fun i => (Real.sqrt (2*(n:ℝ)))⁻¹ * b (punctured Q n i)

def level (n : ℕ) : Vec (2*n) :=
  WithLp.toLp 2 fun _ => (Real.sqrt (2*(n:ℝ)))⁻¹

def mask (Q n : ℕ) : Fin (2*n) → ℝ := fun i => χ (punctured Q n i)

omit [NeZero Q] in
theorem sample_apply (b : Arr Q) (i : Fin (2*n)) :
    sample n b i = (Real.sqrt (2*(n:ℝ)))⁻¹ * b (punctured Q n i) := rfl
theorem level_apply (i : Fin (2*n)) :
    level n i = (Real.sqrt (2*(n:ℝ)))⁻¹ := rfl

theorem level_norm (hn : 0 < n) : ‖level n‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [level_apply,Real.norm_eq_abs,sq_abs,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_mul,Nat.cast_ofNat,inv_pow,Real.sq_sqrt (by positivity : 0 ≤ 2*(n:ℝ)),one_pow]
  exact mul_inv_cancel₀ (by positivity)

omit [NeZero Q] in
theorem mask_alternating (hE : Even Q) (hn : 2*n = 2^m) (hm : 2 ≤ m) :
    Alternating (mask Q n) := by
  have hd : 2^2 ∣ 2*n := hn.symm ▸ pow_dvd_pow _ hm
  obtain ⟨k,hk⟩ : 2 ∣ n := by omega
  have hχ : χ (1 : ZMod Q) = -1 := by simpa using χ_cast (Q := Q) hE 1
  refine ⟨fun _ => χ_abs _,?_⟩
  intro i
  let j : Fin (2*n) := ⟨i.val/2*2,by omega⟩
  let l : Fin (2*n) := ⟨i.val/2*2+1,by omega⟩
  have he : cell (2*n) 2 (i.val/2) = {j,l} := by
    ext z
    simp only [mem_cell,mem_insert,mem_singleton,Fin.ext_iff,j,l]
    omega
  have hne : j ≠ l := by simp [j,l]
  have hpos : punctured Q n l = punctured Q n j + 1 := by
    have hh : l.val < n ↔ j.val < n := by simp only [l,j]; omega
    unfold punctured compactPos
    simp only [hh]
    rw [show l.val = j.val + 1 from rfl, Nat.cast_add,Nat.cast_one]
    abel
  rw [he,sum_pair hne,mask,mask,hpos,χ_add hE,hχ,mul_neg_one,add_neg_cancel]

private theorem boundary_count (n k : ℕ) :
    (Finset.univ.filter (fun i : Fin (2*n) => i.val < k ∨ 2*n-k ≤ i.val)).card ≤ 2*k := by
  let U := Finset.univ.filter (fun i : Fin (2*n) => i.val < k)
  let V := Finset.univ.filter (fun i : Fin (2*n) => 2*n-k ≤ i.val)
  have he : Finset.univ.filter (fun i : Fin (2*n) => i.val < k ∨ 2*n-k ≤ i.val) = U ∪ V := by
    ext; simp [U,V]
  have hu : U.card ≤ k := by
    rw [← card_range k]
    exact card_le_card_of_injOn Fin.val
      (fun i hi => mem_range.mpr (mem_filter.mp hi).2) Fin.val_injective.injOn
  have hv : V.card ≤ k := by
    rw [← card_range k]
    apply card_le_card_of_injOn (fun i => 2*n-1-i.val)
    · intro i hi
      have hh := (mem_filter.mp hi).2
      exact mem_range.mpr (show 2*n-1-i.val < k by omega)
    · intro i hi j hj he
      simp only at he
      exact Fin.ext (by omega)
  rw [he,two_mul k]
  exact (card_union_le _ _).trans (Nat.add_le_add hu hv)


variable {b : Arr Q} (hb : ProfileBounds Q n a w b)
include hb

theorem ProfileBounds.sample_norm (hn : 0 < n) : ‖sample n b‖ ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  have he := level_norm hn
  calc
    ‖sample n b‖^2 ≤ ‖level n‖^2 := by
      rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
      apply Finset.sum_le_sum
      intro i _
      rw [sample_apply,level_apply,norm_mul,Real.norm_eq_abs (b _),abs_of_nonneg (hb.good _).1]
      exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (hb.good _).1)
        (mul_le_of_le_one_right (norm_nonneg _) (hb.good _).2) _
    _ = _ := by rw [he]

theorem ProfileBounds.sample_close (hQ : 2*n < Q) :
    ‖sample n b - level n‖ ^ 2 ≤ (4*(a:ℝ)*w)/(2*n) := by
  let k := 2*(a*w)
  let S := Finset.univ.filter (fun i : Fin (2*n) => i.val < k ∨ 2*n-k ≤ i.val)
  have he (i : Fin (2*n)) (hi : i ∉ S) : (sample n b - level n) i = 0 := by
    have hh : k ≤ i.val ∧ i.val + k < 2*n := by simpa [S] using hi
    have hval : (punctured Q n i).valMinAbs.natAbs + 2*(a*w) ≤ n := by
      rw [Cycle.punctured_valMin hQ]
      unfold k at hh
      split <;> omega
    rw [PiLp.sub_apply,sample_apply,level_apply,hb.inner _ hval,mul_one,sub_self]
  have hi (i : Fin (2*n)) :
      ‖(sample n b-level n) i‖ ^ 2 ≤ (2*(n:ℝ))⁻¹ := by
    have h₀ : |b (punctured Q n i)-1| ≤ 1 := by
      have hh := hb.good (punctured Q n i)
      exact abs_le.mpr ⟨by linarith [hh.1],by linarith [hh.2]⟩
    rw [PiLp.sub_apply,sample_apply,level_apply,← mul_sub_one,Real.norm_eq_abs,abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ (Real.sqrt (2*(n:ℝ)))⁻¹)]
    apply (pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right (by positivity) h₀) 2).trans_eq
    rw [inv_pow,Real.sq_sqrt (by positivity)]
  rw [PiLp.norm_sq_eq_of_L2, ← sum_subset (subset_univ S) (fun i _ h => by rw [he i h]; simp)]
  apply (sum_le_card_nsmul S _ _ (fun i _ => hi i)).trans
  rw [nsmul_eq_mul,div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hh : (S.card:ℝ) ≤ (2*k:ℕ) := by exact_mod_cast boundary_count n k
  apply hh.trans_eq
  unfold k
  push_cast
  ring

theorem ProfileBounds.full (hQ : 2*n < Q) (hn : 0 < n) :
    b = (Real.sqrt (2*(n:ℝ))) • insertAt (punctured Q n) (sample n b) + Pi.single 0 1 := by
  funext z
  rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  by_cases hz : z ∈ Set.range (punctured Q n)
  · obtain ⟨i,rfl⟩ := hz
    rw [Cycle.insert_point (Cycle.punctured_inj hQ),Pi.single_eq_of_ne (Cycle.punctured_ne_zero hQ i),
      add_zero,sample_apply,mul_inv_cancel_left₀ (by positivity)]
  rw [Cycle.insert_other hz,mul_zero,zero_add]
  by_cases h : z = 0
  · rw [h,hb.anchor, Pi.single_eq_same]
  rw [Pi.single_eq_of_ne h]
  exact hb.outer _ (lt_of_not_ge fun h' => hz ((Cycle.punctured_range hQ z).mpr ⟨h,h'⟩))


private theorem sample_diff_nat (t : ZMod Q) (j : ℕ) :
    |b (t+j)-b t| ≤ (j:ℝ) * (w:ℝ)⁻¹ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.cast_succ,Nat.cast_succ,← add_assoc,add_mul,one_mul,add_comm ((j:ℝ)*_)]
    exact (abs_sub_le _ (b (t+j)) _).trans (add_le_add (hb.step _) ih)

private theorem sample_diff_int (t : ZMod Q) (z : ℤ) :
    |b (t+z)-b t| ≤ (z.natAbs:ℝ) * (w:ℝ)⁻¹ := by
  obtain ⟨j,rfl | rfl⟩ : ∃ j : ℕ, z = (j:ℤ) ∨ z = -(j:ℤ) := ⟨z.natAbs,by omega⟩
  · simpa using sample_diff_nat hb t j
  · rw [abs_sub_comm, Int.cast_neg,Int.cast_natCast,Int.natAbs_neg, Int.natAbs_natCast]
    simpa only [add_assoc,neg_add_cancel,add_zero] using sample_diff_nat hb (t+ -(j:ZMod Q)) j

private theorem sample_local {L : ℕ} (hL : 0 < L)
    (i j : Fin (2*n)) (hj : j ∈ cell (2*n) L (i.val/L)) :
    |sample n b i - sample n b j| ≤
      (Real.sqrt (2*(n:ℝ)))⁻¹ * (2*(L:ℝ) * (w:ℝ)⁻¹) := by
  let d (k : Fin (2*n)) : ℤ := k.val - (n:ℤ) + if k.val < n then 0 else 1
  have he (k : Fin (2*n)) : punctured Q n k = (d k : ZMod Q) := by
    unfold punctured compactPos d
    split <;> simp
  have h₀ := (cell_bounds hL).mp hj
  have h₁ := (cell_bounds hL (u := i.val/L) (i := i)).mp (mem_cell.mpr rfl)
  have hd : (d i - d j).natAbs ≤ 2*L := by
    unfold d
    split_ifs <;> omega
  have hh := sample_diff_int hb (punctured Q n j) (d i - d j)
  rw [Int.cast_sub, ← he, ← he, add_sub_cancel] at hh
  rw [sample_apply,sample_apply,← mul_sub, abs_mul,abs_of_nonneg
    (by positivity : 0 ≤ (Real.sqrt (2*(n:ℝ)))⁻¹)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact hh.trans (mul_le_mul_of_nonneg_right (by simpa only [Nat.cast_mul,Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr hd) (by positivity))

theorem ProfileBounds.local_error {L : ℕ} (hn : 0 < n) (hL : 0 < L) (hd : L ∣ 2*n) :
    ‖sample n b - C L (sample n b)‖^2 ≤ (2*(L:ℝ)/w)^2 := by
  let x := sample n b
  let c := (Real.sqrt (2*(n:ℝ)))⁻¹ * (2*(L:ℝ) * (w:ℝ)⁻¹)
  have hh (i : Fin (2*n)) : ‖(x-C L x) i‖ ≤ c := by
    let S := cell (2*n) L (i.val/L)
    have hcard : S.card = L := cell_card_at hL hd i
    have hc : x i - C L x i = (L:ℝ)⁻¹ * ∑ j ∈ S, (x i - x j) := by
      rw [sum_sub_distrib,sum_const,hcard,nsmul_eq_mul,mul_sub,inv_mul_cancel_left₀ (by positivity)]
      rfl
    rw [PiLp.sub_apply,Real.norm_eq_abs,hc,abs_mul,abs_of_nonneg
      (by positivity : 0 ≤ (L:ℝ)⁻¹)]
    have hs : ∑ j ∈ S, |x i-x j| ≤ S.card • c :=
      sum_le_card_nsmul S _ _ (fun j hj => sample_local hb hL i j hj)
    rw [hcard,nsmul_eq_mul] at hs
    apply (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans hs)
      (by positivity : 0 ≤ (L:ℝ)⁻¹)).trans_eq
    rw [inv_mul_cancel_left₀ (by positivity)]
  rw [PiLp.norm_sq_eq_of_L2]
  apply (sum_le_card_nsmul _ _ _ (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hh i) 2)).trans_eq
  unfold c
  rw [card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat,mul_pow,inv_pow,
    Real.sq_sqrt (by positivity),mul_inv_cancel_left₀ (by positivity),div_eq_mul_inv]


omit hb [NeZero Q] in
private theorem coarse_id {N L : ℕ} (hL : 0 < L) (hd : L ∣ N) (x : Vec N) :
    ‖x - C L x‖^2 = ‖x‖^2 - ‖C L x‖^2 := by
  have he := C_symm L x (C L x)
  rw [real_inner_self_eq_norm_sq,C_nested hL hd (dvd_refl L)] at he
  rw [norm_sub_sq_real, ← he]
  ring

omit hb [NeZero Q] in
private theorem coarse_sq {N L : ℕ} (hL : 0 < L) (hd : L ∣ N) (x : Vec N) :
    ‖C L x‖^2 ≤ ‖x‖^2 := by
  exact sub_nonneg.mp ((sq_nonneg _).trans_eq (coarse_id hL hd x))

theorem ProfileBounds.guards_bound (hE : Even Q) (hn : 2*n = 2^m) (hm : 2 ≤ m)
    {s : Finset ℕ} (hs : s ⊆ range m) (T : ℝ) :
    guards s T (mask Q n) (sample n b) ≤ 100 * T^2 / (w:ℝ)^2 := by
  let x := sample n b
  let χ' := mask Q n
  have hd : 2 ∣ 2*n := dvd_mul_right _ _
  have hn' : 0 < n := by
    have hp : (0:ℕ) < 2^m := by positivity
    omega
  have hχ : Alternating χ' := mask_alternating hE hn hm
  have hh (i : ℕ) (hi : i ∈ s) :
      ‖C (2^(i+1)) (twist χ' x)‖^2 ≤ (2*(↑(2:ℕ):ℝ)/w)^2 := by
    let L := 2^(i+1)
    have hL : L ∣ 2*n := hn.symm ▸ pow_dvd_pow _ (mem_range.mp (hs hi))
    have h2 : C L (twist χ' (C 2 x)) = 0 := by
      rw [← C_coarse (by norm_num) hd (dvd_pow_self _ (Nat.succ_ne_zero i)),hχ.cancel]
      apply PiLp.ext
      intro j
      simp [C_apply]
    have he : C L (twist χ' (x-C 2 x)) = C L (twist χ' x) := by
      have ha : twist χ' (x - C 2 x) = twist χ' x - twist χ' (C 2 x) := by
        apply PiLp.ext; intro z
        simp only [twist_apply,PiLp.sub_apply,mul_sub]
      rw [ha,C_sub,h2,sub_zero]
    change ‖C L (twist χ' x)‖^2 ≤ _
    rw [← he]
    exact (coarse_sq (by unfold L; positivity) hL _).trans
      ((congrArg (fun r : ℝ => r^2) (twist_norm hχ.unit _)).trans_le
        (hb.local_error hn' (by norm_num) hd))
  rcases s.eq_empty_or_nonempty with h | h
  · rw [guards,h,sum_empty,mul_zero]
    positivity
  have hcard : (s.card:ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr h).ne'
  apply (mul_le_mul_of_nonneg_left (sum_le_card_nsmul _ _ _ hh)
    (by positivity : 0 ≤ T^2/(s.card:ℝ))).trans
  rw [nsmul_eq_mul,← mul_assoc,div_mul_cancel₀ _ hcard]
  calc
    _ = 16 * T^2 / (w:ℝ)^2 := by push_cast; ring
    _ ≤ _ := by gcongr; norm_num

omit hb [NeZero Q] in
private theorem weighted_series {a : ℝ} (ha : 2 ≤ a) (m : ℕ) :
    ∑ i ∈ range m, a^i ≤ a^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,pow_succ]
    have hp : 0 ≤ a := by linarith
    nlinarith [mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ a^m)]

theorem ProfileBounds.weight_bound (hn : 2*n = 2^m)
    (ha : 0 < a) (hw : 0 < w) (hsmall : 16*a*w < 2*n)
    {q : ℝ} (hq : 8/9 ≤ q) :
    W m q (sample n b) ≤ 100 * q^m * (2*(n:ℝ)/w)^2 := by
  let x := sample n b
  have hq' : 0 < q := by linarith
  have hp : 0 < n := by omega
  have hd : 2^m ∣ 2*n := dvd_of_eq hn.symm
  have hh (j) (hj : j ∈ range m) :
      q^j * ‖layers m j x‖^2 ≤ (4*q)^j * (16/(w:ℝ)^2) := by
    have h1 := (pow_dvd_pow 2 (mem_range.mp hj)).trans hd
    have h0 := (pow_dvd_pow 2 (mem_range.mp hj).le).trans hd
    have h2 := hb.local_error hp (by positivity) h1
    rw [coarse_id (by positivity) h1] at h2
    rw [layers_norm hd _ (mem_range.mp hj)]
    apply le_trans (b := q^j * (2 * ((2^(j+1):ℕ):ℝ) / w)^2)
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (sub_le_sub_right (coarse_sq (by positivity) h0 x) _).trans h2
    apply le_of_eq
    push_cast
    rw [pow_succ, mul_pow (4:ℝ),show (4:ℝ)^j = ((2:ℝ)^j)^2 by
      rw [← pow_mul,mul_comm j, pow_mul]; norm_num]
    ring
  have hsum : ∑ j ∈ range m, q^j * ‖layers m j x‖^2 ≤
      16 * q^m * (2*(n:ℝ)/w)^2 := by
    apply (Finset.sum_le_sum hh).trans
    rw [← sum_mul]
    apply (mul_le_mul_of_nonneg_right (weighted_series (by linarith : 2 ≤ 4*q) m)
      (by positivity : 0 ≤ 16/(w:ℝ)^2)).trans_eq
    have he : 2*(n:ℝ) = 2^m := by exact_mod_cast hn
    rw [he,mul_pow,show (4:ℝ)^m = ((2:ℝ)^m)^2 by rw [← pow_mul,mul_comm m,pow_mul]; norm_num]
    ring
  have hw' : w ≤ 2*n := (show w ≤ 16*a*w from le_mul_of_one_le_left (Nat.zero_le _) (by omega)).trans hsmall.le
  have h1 : 1 ≤ 2*(n:ℝ)/w := (one_le_div (by positivity : 0 < (w:ℝ))).mpr (by exact_mod_cast hw')
  have hx : ‖C (2^m) x‖^2 ≤ 1 := by
    exact (coarse_sq (by positivity) hd x).trans
      ((pow_le_pow_left₀ (norm_nonneg _) (hb.sample_norm hp) 2).trans_eq (one_pow _))
  have hl := mul_le_mul_of_nonneg_left (hx.trans (one_le_pow₀ (n := 2) h1))
    (by positivity : 0 ≤ q^m)
  change W m q x ≤ _
  rw [W,sum_range_succ,show layers m m x = C (2^m) x from ite_eq_right (lt_irrefl _)]
  linarith [mul_nonneg (by positivity : 0 ≤ q^m) (sq_nonneg (2*(n:ℝ)/w))]

end SCSUpdate.SharpModel.Scalar
