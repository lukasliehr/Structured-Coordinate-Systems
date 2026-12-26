module

public import Lean_Code.Update.PowerNorm

@[expose] public section

/-! Uniformization of signed translate lists on compact sets of real exponents.
Doubling the whole word before zero padding removes parity constraints. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace SCSUpdate.Density
variable {v h : Raw} {p ε B : ℝ} {n : ℕ}

def word (l : SignedList n) (v : Raw) : Raw :=
  fun x => l.wd⁻¹ * ∑ i, l.sign i * v (x - l.offset i)

def approx (l : SignedList n) (v h : Raw) (p ε : ℝ) : Prop :=
  power p (word l v - (power p h)⁻¹ • h) < ε

lemma word_all (l : SignedList n) (hv : AllLp v) : AllLp (word l v) := by
  intro t ht
  exact (memLp_finsetSum Finset.univ (f := fun i x => l.sign i * v (x-l.offset i))
    (fun i _ => ((hv t ht).comp_measurePreserving
      (measurePreserving_sub_right volume (l.offset i))).const_smul (l.sign i))).const_smul l.wd⁻¹

lemma approx_near {l : SignedList n} (hv : AllLp v) (hh : AllLp h)
    (h0 : ¬ h =ᵐ[volume] 0) (hp : 1 < p) (e : approx l v h p ε) :
    ∀ᶠ q in 𝓝 p, approx l v h q ε := error_near (word_all l hv) hh h0 hp e

lemma good_near {l : SignedList n} (hn : 0 < n) (hv : AllLp v) (hh : AllLp h)
    (h0 : ¬ h =ᵐ[volume] 0) (hp : 1 < p) (e : GoodList l v h B ε p) :
    ∀ᶠ q in 𝓝 p, GoodList l v h B ε q := by
  have hc : ContinuousAt (fun q : ℝ => l.wd * (n:ℝ)^(-(1/q))) p := by
    have hp0 : 0 < p := by linarith
    fun_prop (disch := positivity)
  have he : approx l v h p ε := e.2.2
  filter_upwards [hc.eventually (lt_mem_nhds e.1),
    hc.eventually (gt_mem_nhds e.2.1), approx_near hv hh h0 hp he] with q h1 h2 h3
  exact ⟨h1,h2,h3⟩

theorem pad (l : SignedList n) (v : Raw) {N m : ℕ} (hm : 0 < m) (h : m*n ≤ N) :
    ∃ b : SignedList (2*N), b.wd = 2 * (m:ℝ) * l.wd ∧ word b v = word l v := by
  let P := Fin (N-m*n)
  let A := (Fin (2*m) × Fin n) ⊕ P ⊕ P
  have hc : Fintype.card (Fin (2*N)) = Fintype.card A := by
    simp only [A, P, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, mul_assoc]
    omega
  let e : Fin (2*N) ≃ A := Fintype.equivOfCardEq hc
  let s : A → ℝ := Sum.elim (fun x => l.sign x.2)
    (Sum.elim (fun _ => 1) (fun _ => -1))
  let t : A → ℝ := Sum.elim (fun x => l.offset x.2) (fun _ => 0)
  have signs (x : A) : s x = 1 ∨ s x = -1 := by
    rcases x with x | (x | x)
    · exact l.signs _
    · exact .inl rfl
    · exact .inr rfl
  have hl := l.pos
  refine ⟨⟨2 * (m:ℝ) * l.wd, by positivity, s ∘ e, fun i => signs _, t ∘ e⟩, rfl, ?_⟩
  funext x
  have hs : ∑ i : Fin (2*N), s (e i) * v (x - t (e i)) =
      (2 * (m:ℝ)) * ∑ j : Fin n, l.sign j * v (x - l.offset j) := by
    rw [e.sum_comp (fun i => s i * v (x-t i))]
    simp only [A, P, Fintype.sum_sum_type, Fintype.sum_prod_type, s, t, Sum.elim_inl, Sum.elim_inr,
      neg_mul, one_mul, sub_zero, Finset.sum_neg_distrib, add_neg_cancel, add_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  change (2 * (m:ℝ) * l.wd)⁻¹ * (∑ i, s (e i) * v (x - t (e i))) = _
  rw [hs]
  unfold word
  field_simp

lemma scaled_length (l : SignedList n) {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) (hB : 0 < B) :
    ∀ᶠ N : ℕ in atTop, ∀ q ∈ Icc a b, ∃ m : ℕ, 0 < m ∧ m*n ≤ N ∧
      B < 2 * (m:ℝ) * l.wd * ((2*N : ℕ) : ℝ)^(-(1/q)) ∧
      2 * (m:ℝ) * l.wd * ((2*N : ℕ) : ℝ)^(-(1/q)) < 2*B := by
  have ha0 : 0 < a := by linarith
  have hb : 0 < b := by linarith
  have he : 0 < 1-1/a := sub_pos.mpr (by simpa using one_div_lt_one_div_of_lt zero_lt_one ha)
  have hl := l.pos
  have ht : Tendsto (fun N : ℕ => ((2*N : ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n => show n ≤ 2*n by omega) tendsto_id)
  have low := ((tendsto_rpow_atTop (one_div_pos.mpr hb)).comp ht).eventually
    (eventually_gt_atTop (2*l.wd/B))
  have high := ((tendsto_rpow_atTop he).comp ht).eventually
    (eventually_gt_atTop (2*B*n/l.wd))
  filter_upwards [low, high, eventually_gt_atTop 0] with N hL hH hN q hq
  let u := ((2*N:ℕ) : ℝ)
  have hu : 1 ≤ u := by unfold u; exact_mod_cast (show 1 ≤ 2*N by omega)
  have hu0 : 0 < u := by linarith
  let y := u ^ (1 / q)
  have hy : 0 < y := by unfold y; positivity
  have hq0 : 0 < q := ha0.trans_le hq.1
  have h1 : 2*l.wd < B*y := by
    rw [mul_comm B, ← div_lt_iff₀ hB]
    exact lt_of_lt_of_le hL (Real.rpow_le_rpow_of_exponent_le hu
      (one_div_le_one_div_of_le hq0 hq.2))
  have h2 : B*y*n < (N:ℝ)*l.wd := by
    have h' : 2*B*n/l.wd < u/y := by
      unfold y
      have hcmp := Real.rpow_le_rpow_of_exponent_le hu
        (sub_le_sub_left (one_div_le_one_div_of_le ha0 hq.1) (1 : ℝ))
      rw [Real.rpow_sub hu0, Real.rpow_one, Real.rpow_sub hu0, Real.rpow_one] at hcmp
      have hh : 2*B*n/l.wd < u^(1-1/a) := hH
      rw [Real.rpow_sub hu0, Real.rpow_one] at hh
      exact hh.trans_le hcmp
    rw [div_lt_div_iff₀ hl hy] at h'
    have hcast : u = 2 * (N:ℝ) := by simp [u]
    rw [hcast] at h'
    nlinarith
  let x := B*y/(2*l.wd)
  let m := ⌊x⌋₊+1
  have hx : 0 < x := by unfold x; positivity
  have hx' : x < m := by simpa [m] using Nat.lt_floor_add_one x
  have hm : (m:ℝ) ≤ x+1 := by simpa [m] using add_le_add_left (Nat.floor_le hx.le) 1
  have h3 : B*y < 2*(m:ℝ)*l.wd := by
    unfold x at hx'
    rw [div_lt_iff₀ (by positivity)] at hx'
    linarith
  have h4 : 2*(m:ℝ)*l.wd < 2*B*y := by
    have hxE : x * (2*l.wd) = B*y := div_mul_cancel₀ _ (by positivity)
    linarith [mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ 2*l.wd)]
  have h5 : (m:ℝ)*n < N := by
    apply lt_of_mul_lt_mul_right _ hl.le
    linarith [mul_le_mul_of_nonneg_right h4.le (Nat.cast_nonneg (α := ℝ) n)]
  refine ⟨m, Nat.succ_pos _, by exact_mod_cast h5.le, ?_⟩
  rw [Real.rpow_neg hu0.le, ← div_eq_mul_inv, lt_div_iff₀ hy, div_lt_iff₀ hy]
  exact ⟨h3,h4⟩

/-- Compactness is used first to choose a common sufficient length and a second
time to retain only finitely many of the padded lists. -/
theorem hasLists_of_approx {J : Set ℝ} (hc : IsCompact J) (hne : J.Nonempty)
    (hj : J ⊆ Ioi 1) (hv : AllLp v) (hh : AllLp h) (h0 : ¬ h =ᵐ[volume] 0)
    (hA : ∀ p ∈ J, ∀ e : ℝ, 0 < e → ∃ n : ℕ, ∃ l : SignedList n, approx l v h p e) :
    HasLists v h J := by
  classical
  intro B ε hB he
  let W := Σ n : ℕ, SignedList n
  let O (w : W) := interior {p | approx w.2 v h p ε}
  have cover : J ⊆ ⋃ w, O w := by
    intro p hp
    obtain ⟨n,l,hl⟩ := hA p hp ε he
    exact mem_iUnion.mpr ⟨⟨n,l⟩, mem_interior_iff_mem_nhds.mpr
      (approx_near hv hh h0 (hj hp) hl)⟩
  obtain ⟨S,hS⟩ := hc.elim_finite_subcover O (fun _ => isOpen_interior) cover
  have ha : 1 < sInf J := hj (hc.sInf_mem hne)
  have incl (p) (hp : p ∈ J) : p ∈ Icc (sInf J) (sSup J) :=
    ⟨csInf_le hc.bddBelow hp, le_csSup hc.bddAbove hp⟩
  have hab : sInf J ≤ sSup J := le_csSup hc.bddAbove (hc.sInf_mem hne)
  have eventual : ∀ᶠ N : ℕ in atTop, ∀ w ∈ S, ∀ p ∈ J,
      approx w.2 v h p ε → ∃ l : SignedList (2*N), GoodList l v h B ε p := by
    rw [Filter.eventually_all_finset]
    intro w _
    filter_upwards [scaled_length w.2 ha hab hB] with N hN p hp herr
    obtain ⟨m, hm, hmn, h₁, h₂⟩ := hN p (incl p hp)
    obtain ⟨l,hl,e⟩ := pad w.2 v hm hmn
    refine ⟨l, by rwa [hl], by rwa [hl], ?_⟩
    change approx l v h p ε
    unfold approx; rw [e]; exact herr
  obtain ⟨N,hN,hn⟩ := (eventual.and (eventually_gt_atTop 0)).exists
  have hn' : 0 < 2*N := by omega
  let T (l : SignedList (2*N)) := interior {p | GoodList l v h B ε p}
  have cover' : J ⊆ ⋃ l, T l := by
    intro p hp
    obtain ⟨w, hw, hw'⟩ := mem_iUnion₂.mp (hS hp)
    obtain ⟨l,hl⟩ := hN w hw p hp (interior_subset (s := {q | approx w.2 v h q ε}) hw')
    exact mem_iUnion.mpr ⟨l, mem_interior_iff_mem_nhds.mpr (good_near hn' hv hh h0 (hj hp) hl)⟩
  obtain ⟨S',hS'⟩ := hc.elim_finite_subcover T (fun _ => isOpen_interior) cover'
  let e := (Fintype.equivFin ↥S').symm
  have hs : S'.Nonempty := by
    obtain ⟨p,hp⟩ := hne
    obtain ⟨l,hl,-⟩ := mem_iUnion₂.mp (hS' hp)
    exact ⟨l,hl⟩
  refine ⟨2*N, Fintype.card ↥S', fun i => (e i).val, hn', ?_, ?_⟩
  · rw [Fintype.card_coe]
    exact Finset.card_pos.mpr hs
  · intro p hp
    obtain ⟨l,hl,hl'⟩ := mem_iUnion₂.mp (hS' hp)
    refine ⟨e.symm ⟨l,hl⟩, ?_⟩
    simp only [e.apply_symm_apply]
    exact interior_subset (s := {q | GoodList l v h B ε q}) hl'

end SCSUpdate.Density
