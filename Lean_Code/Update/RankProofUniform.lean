module

public import Lean_Code.Update.RankProofCluster

@[expose] public section

/-! Compactness for late blocks with a bounded number of nearby columns. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
namespace SCSUpdate.RankProof
variable {𝕜 : Type} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
variable {b : B 𝕜 p} {a : ℕ → ℝ} {g : L 𝕜 p} {d : ℝ}
variable {n : ℕ} {F : Ultrafilter ℕ} {c : ℕ → ℝ}

def weight (δ : ℝ) (i j : ℕ) := if i < j then δ⁻¹ else δ

def localPiece (b : B 𝕜 p) (δ : ℝ) (i : ℕ) (j : Fin n → ℕ) :=
  piece (b i) (fun k => weight δ i (j k) • b (j k))

theorem Cluster.weight_eq (C : Cluster F a c n) (δ : ℝ) (k : Fin n) :
    ∀ᶠ m in (F : Filter ℕ), RankProof.weight δ (C.center.i m) ((C.near k).i m) =
      C.weight δ k := by
  classical
  by_cases h : C.later k
  · have hh : ∀ᶠ m in (F : Filter ℕ), C.center.i m < (C.near k).i m := h
    filter_upwards [hh] with m hm
    simp [weight, RankProof.weight, hm, h]
  · have hh := (C.side k).resolve_left h
    filter_upwards [hh] with m hm
    simp [weight, RankProof.weight, not_lt.mpr hm.le, h]

theorem Cluster.piece_limit (C : Cluster F a c n) (O : Orbit b a g) (δ : ℝ) :
    Tendsto (fun m => shift (-c m) (localPiece b δ (C.center.i m)
      (fun k => (C.near k).i m))) (F : Filter ℕ) (𝓝 (piece g (C.rival g δ))) := by
  have hh := O.column_lim C.center.ht
  rw [C.zero, shift_zero] at hh
  simp only [localPiece, shift_piece]
  apply piece_tendsto hh
  intro k
  apply ((O.column_lim (C.near k).ht).const_smul (C.weight δ k)).congr'
  filter_upwards [C.weight_eq δ k] with m hm
  rw [(shift (-c m)).map_smul_of_tower, hm]

theorem Cluster.piece_fixed (C : Cluster F a c n) (O : Orbit b a g) (δ : ℝ)
    {N : ℕ → ℕ} (hi : ∀ᶠ m in (F : Filter ℕ), C.center.i m < N m)
    (hj : ∀ k, ∀ᶠ m in (F : Filter ℕ), (C.near k).i m < N m) :
    piece g (C.rival g δ) ∈ fixed F (RankProof.center b c N) := by
  have ht := tendsto_atTop_mono' _ (hi.mono fun _ h => h.le) C.center.hi
  have hg := O.earlier ht hi C.center.ht
  rw [C.zero, shift_zero] at hg
  apply piece_mem (center_bound O.am _ ht) O.hp hg
  intro k
  have hu := O.earlier ht (hj k) (C.near k).ht
  apply mem_fixed.mpr
  simp only [rival, ContinuousLinearMap.map_smul_of_tower]
  exact (mem_fixed.mp hu).const_smul (C.weight δ k)

theorem Cluster.eventual (C : Cluster F a c n) (O : Orbit b a g) (δ : ℝ)
    {N : ℕ → ℕ} (hi : ∀ᶠ m in (F : Filter ℕ), C.center.i m < N m)
    (hj : ∀ k, ∀ᶠ m in (F : Filter ℕ), (C.near k).i m < N m)
    {r ε : ℝ} (hr : 0 < r) (he : 0 < ε) (hgap : r ≤ ‖piece g (C.rival g δ)‖) :
    ∀ᶠ m in (F : Filter ℕ),
      let x := localPiece b δ (C.center.i m) (fun k => (C.near k).i m)
      r/2 ≤ ‖x‖ ∧ ‖b.proj (N m) x - x‖ ≤ ε := by
  let x (m : ℕ) := localPiece b δ (C.center.i m) (fun k => (C.near k).i m)
  have ht := tendsto_atTop_mono' _ (hi.mono fun _ h => h.le) C.center.hi
  have hh := C.piece_limit O δ
  have hy := mem_fixed.mp (C.piece_fixed O δ hi hj)
  have hlim := (((center_bound O.am c ht).vary_iff hh).mpr hy).sub hh
  rw [sub_self] at hlim
  have hg := (tendsto_order.mp hh.norm).1 _ ((half_lt_self hr).trans_le hgap)
  have hl := Metric.tendsto_nhds.mp hlim ε he
  filter_upwards [hg,hl] with m hm hm'
  rw [shift_norm] at hm
  change r/2 ≤ ‖x m‖ ∧ ‖b.proj (N m) (x m) - x m‖ ≤ ε
  change dist (RankProof.center b c N m (shift (-c m) (x m)) - shift (-c m) (x m)) 0 < ε at hm'
  rw [dist_zero_right, center_apply, shift_trans, add_neg_cancel, shift_zero, ← map_sub,
    shift_norm] at hm'
  exact ⟨hm.le, hm'.le⟩


structure Window (a : ℕ → ℝ) (R : ℝ) (L N i : ℕ) (j : Fin n → ℕ) : Prop where
  head : L ≤ i
  last : i < N
  verts : ∀ k, L ≤ j k ∧ j k < N ∧ j k ≠ i ∧ |a (j k)-a i| ≤ R
  order : StrictMono j

def Accurate (b : B 𝕜 p) (r ε : ℝ) (N : ℕ) (x : L 𝕜 p) :=
  r/2 ≤ ‖x‖ ∧ ‖b.proj N x - x‖ ≤ ε

theorem Orbit.window_uniform (O : Orbit b a g) {r ε : ℝ} (hr : 0 < r) (he : 0 < ε)
    (R δ : ℝ)
    (hgap : ∀ {F c} (C : Cluster F a c n), r ≤ ‖piece g (C.rival g δ)‖) :
    ∃ B₀ : ℕ, ∀ N i (j : Fin n → ℕ), Window a R B₀ N i j →
      Accurate b r ε N (localPiece b δ i j) := by
  by_contra! h
  choose N i j hw hbad using h
  let F : Ultrafilter ℕ := Ultrafilter.of atTop
  have ht : Tendsto id (F : Filter ℕ) atTop := Ultrafilter.of_le atTop
  have hi : Tendsto i (F : Filter ℕ) atTop := tendsto_atTop_mono (fun m => (hw m).head) ht
  let c (m : ℕ) := a (i m)
  let u : Moving F a c :=
    ⟨i, 0, hi, by simp only [c,sub_self]; exact tendsto_const_nhds⟩
  have hm (k : Fin n) : ∃ t,
      Tendsto (fun m => a (j m k) - c m) (F : Filter ℕ) (𝓝 t) := by
    obtain ⟨t, -, hh⟩ := compact_limit (s := Set.Icc (-R) R) isCompact_Icc (F := F)
      (fun m => a (j m k)-c m) (Eventually.of_forall fun m =>
        abs_le.mp ((hw m).verts k).2.2.2)
    exact ⟨t, hh⟩
  choose t hlim using hm
  let v (k : Fin n) : Moving F a c :=
    ⟨fun m => j m k, t k, tendsto_atTop_mono (fun m => ((hw m).verts k).1) ht, hlim k⟩
  have hs (k) : u.before (v k) ∨ (v k).before u :=
    Ultrafilter.eventually_or.mp (Eventually.of_forall fun m =>
      lt_or_gt_of_ne (Ne.symm ((hw m).verts k).2.2.1))
  let C : Cluster F a c n := ⟨u,v,rfl,hs, fun k l h =>
    Eventually.of_forall (fun m => (hw m).order h)⟩
  have hh := C.eventual O δ (N := N) (Eventually.of_forall fun m => (hw m).last)
    (fun k => Eventually.of_forall fun m => ((hw m).verts k).2.1) hr he (hgap C)
  obtain ⟨m, hm⟩ := hh.exists
  exact hbad m hm

theorem Orbit.window_all (O : Orbit b a g) {r ε : ℝ} (hr : 0 < r) (he : 0 < ε)
    (M : ℕ) (R δ : ℝ)
    (hgap : ∀ n, n ≤ M → ∀ {F c} (C : Cluster F a c n), r ≤ ‖piece g (C.rival g δ)‖) :
    ∀ᶠ B₀ : ℕ in atTop, ∀ n, n ≤ M → ∀ N i (j : Fin n → ℕ), Window a R B₀ N i j →
      Accurate b r ε N (localPiece b δ i j) := by
  have hh : ∀ᶠ B₀ : ℕ in atTop, ∀ n ∈ Finset.range (M+1),
      ∀ N i (j : Fin n → ℕ), Window a R B₀ N i j →
        Accurate b r ε N (localPiece b δ i j) := by
    apply (eventually_all_finset _).mpr
    intro n hn
    obtain ⟨B,hB⟩ := O.window_uniform hr he R δ (hgap n (Nat.le_of_lt_succ (Finset.mem_range.mp hn)))
    filter_upwards [eventually_ge_atTop B] with L hL N i j hw
    exact hB N i j ⟨hL.trans hw.head, hw.last,
      fun k => ⟨hL.trans (hw.verts k).1, (hw.verts k).2⟩, hw.order⟩
  simpa only [Finset.mem_range, Nat.lt_succ_iff] using hh

end SCSUpdate.RankProof
