module

public import Lean_Code.Update.RankProofTest
public import Lean_Code.Update.RankProofWindows

@[expose] public section

/-! Necessity in Theorem 1.7. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace SCSUpdate
namespace RankProof
variable {𝕜 : Type} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
variable {b : B 𝕜 p} {a : ℕ → ℝ} {g : L 𝕜 p}

private theorem reserve_head (b : B 𝕜 p) (hp : Interior p) (M : ℕ)
    {e : ℝ} (he : 0 < e) :
    ∀ᶠ N in atTop, ∃ y : ℕ → L 𝕜 p, Pieces b e N (Iic M) (Icc 0 1) y := by
  let c (i : ℕ) := (i:ℝ) / ((M:ℝ)+1)
  have hc : StrictMono c := fun _ _ h =>
    div_lt_div_of_pos_right (by exact_mod_cast h) (by positivity)
  have hc0 : c 0 = 0 := by simp [c]
  have hcM : c (M+1) = 1 := by
    simp only [c, Nat.cast_add, Nat.cast_one]
    exact div_self (by positivity)
  have ha (i : ℕ) := ShowcaseProofs.exists_supported_annihilator
    (zero_lt_one.trans hp.hp).ne' hp.hf.ne b 0 (hc (Nat.lt_succ_self i))
  choose x hx hs _ using ha
  let y (i) := normalize (x i)
  have hu (i : ℕ) : ∀ᵐ t, y i t ≠ 0 → t ∈ Ico (c i) (c (i+1)) := by
    filter_upwards [hs i, normalize_ae (x i)] with t ht ht' hn
    exact by_contra fun h => hn (ht' (ht h))
  have hd : ∀ᶠ N in atTop, ∀ i ∈ Finset.range (M+1), ‖b.proj N (y i) - y i‖ ≤ e := by
    apply (eventually_all_finset _).mpr
    intro i _
    filter_upwards [Metric.tendsto_nhds.mp (b.tendsto_proj (y i)) e he] with N hN
    rw [← dist_eq_norm]
    exact hN.le
  filter_upwards [hd] with N hN
  refine ⟨y, fun i _ => normalize_norm (hx i), ?_, ?_,
    fun i hi => hN i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))⟩
  · intro i hi
    filter_upwards [hu i] with t ht hn
    have hh := ht hn
    exact ⟨hc0 ▸ (hc.monotone (Nat.zero_le i)).trans hh.1,
      hcM ▸ hh.2.le.trans (hc.monotone (Nat.succ_le_succ hi))⟩
  · intro i _ j _ hij
    filter_upwards [hu i, hu j] with t h1 h2
    by_contra! h
    exact (h1 h.1).2.not_ge ((hc.monotone hij).trans (h2 h.2).1)

private theorem join_pieces {e : ℝ} {M N : ℕ} {x y : ℕ → L 𝕜 p}
    (hy : Pieces b e N (Iic M) (Icc 0 1) y)
    (hx : Pieces b e N (Ico M N) (Icc 0 1)ᶜ x) :
    AlmostFixed (b.proj N) e N := by
  let z (i : Fin (N+1)) := if (i:ℕ) ≤ M then y i else x (i.val-1)
  have hi {i : Fin (N+1)} (h : ¬ i.val ≤ M) : i.val-1 ∈ Ico M N :=
    ⟨by omega,by omega⟩
  have ha (i j : Fin (N+1)) (h : i < j) : Apart (z i) (z j) := by
    have hij : i.val < j.val := h
    unfold z
    split_ifs with h1 h2
    · exact hy.apart _ h1 _ h2 h
    · filter_upwards [hy.support i h1, hx.support _ (hi h2)] with t ht ht'
      exact or_iff_not_imp_left.mpr fun hn => by_contra fun hn' => ht' hn' (ht hn)
    · omega
    · exact hx.apart _ (hi h1) _ (hi (i := j) (by omega)) (by omega)
  refine ⟨z, ?_, ?_, ?_⟩
  · intro i
    unfold z
    split
    · next h => exact hy.unit _ h
    · next h => exact hx.unit _ (hi h)
  · intro i j h
    rcases lt_or_gt_of_ne h with h | h
    · exact ha _ _ h
    · exact (ha _ _ h).symm
  · intro i
    unfold z
    split
    · next h => exact hy.defect _ h
    · next h => exact hx.defect _ (hi h)

theorem Orbit.late (O : Orbit b a g) (hs : Separated a) : LatePieces b := by
  intro e he N₀
  obtain ⟨M, hM⟩ := O.reserve hs he
  obtain ⟨N, ⟨y,hy⟩, hn, hm⟩ :=
    ((reserve_head b O.hp M he).and ((eventually_ge_atTop N₀).and (eventually_ge_atTop M))).exists
  obtain ⟨x,hx⟩ := hM N hm
  exact ⟨N,hn,join_pieces hy hx⟩

end RankProof

/-- Both the dimension-free estimate and the additional almost-fixed vector,
uniformly for real and complex scalar fields. -/
theorem rankInputs (𝕜 : Type) [RCLike 𝕜] : RankInputs 𝕜 := by
  intro p i hp hf h2
  refine ⟨RankProof.rankTest 𝕜 hp hf h2, ?_⟩
  intro g a b hb hs ham
  have hn : p.toReal ≠ 2 := by
    simpa using mt (ENNReal.toReal_eq_toReal_iff' hf.ne (by norm_num : (2:ℝ≥0∞) ≠ ∞)).mp h2
  have O : RankProof.Orbit b a (hb.memLp.toLp g) :=
    ⟨⟨hp,hf,hn⟩, ham, ShowcaseProofs.isTranslateBasis_iff.mp (hb.congr hb.memLp.coeFn_toLp.symm)⟩
  exact O.late hs

theorem rankInputsReal : RankInputs ℝ := rankInputs ℝ
theorem rankInputsComplex : RankInputs ℂ := rankInputs ℂ

end SCSUpdate
