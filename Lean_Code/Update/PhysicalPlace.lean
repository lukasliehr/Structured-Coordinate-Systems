module

public import Lean_Code.Update.PhysicalChannels
public import Lean_Code.ShowcaseProofs.D.StageShifts

@[expose] public section

/-! Scale up all sites, then perturb the requested shifts within a common tolerance. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology Function
namespace SCSUpdate.Lattice.Physical
open Density
variable {r m R : ℕ} {P : Packet r m} {A : Fin m → SignedList r}
  {L T δ : ℝ}

structure Placement (P : Packet r m) (A : Fin m → SignedList r) (R : ℕ) (T L δ : ℝ) where
  scale : ℝ
  lam : Fin m × Fin P.n → ℝ
  independent : LinearIndependent ℚ lam
  far : ∀ i, (R:ℝ) < |lam i|
  sep : ∀ i j, i ≠ j → (R:ℝ) < |lam i - lam j|
  close : ∀ j i, |lam (j,i) - (scale * P.mark (j,i) + (A j).offset (P.entry i))| < δ
  zfar : ∀ i, L < |scale * P.z i|
  zsep : ∀ i j, i ≠ j → L < |scale * P.z i - scale * P.z j|
  H : ℝ
  hH : (R:ℝ) < H
  cell : Option P.Ω → Set ℝ
  meas : ∀ k, MeasurableSet (cell k)
  dis : Pairwise (Disjoint on cell)
  shell : ∀ k, cell (some k) ⊆ region R H
  fit : ∀ k j l t, |t - (scale * P.place k + (A j).offset l)| ≤ T → t ∈ cell k

private theorem scale_far {ι : Type} [Finite ι] (f : ι → ℝ) (hf : ∀ i, f i ≠ 0) (B : ℝ) :
    ∀ᶠ D : ℝ in atTop, ∀ i, B < |D * f i| := by
  apply eventually_all.mpr
  intro i
  have hh := abs_pos.mpr (hf i)
  filter_upwards [eventually_gt_atTop (B/|f i|)] with D hD
  rw [abs_mul]
  exact ((div_lt_iff₀ hh).mp hD).trans_le
    (mul_le_mul_of_nonneg_right (le_abs_self _) hh.le)

private theorem scale_sep {ι : Type} [Finite ι] (f : ι → ℝ) (hf : Function.Injective f) (B : ℝ) :
    ∀ᶠ D : ℝ in atTop, ∀ i j, i ≠ j → B < |D*f i-D*f j| := by
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  by_cases h : i = j
  · simp [h]
  have hh := abs_pos.mpr (sub_ne_zero.mpr (hf.ne h))
  filter_upwards [eventually_gt_atTop (B/|f i-f j|)] with D hD _
  rw [← mul_sub,abs_mul]
  exact ((div_lt_iff₀ hh).mp hD).trans_le
    (mul_le_mul_of_nonneg_right (le_abs_self _) hh.le)

private theorem independent {ι : Type} [Fintype ι] (f : ι → ℝ) {d : ℝ} (hd : 0 < d) :
    ∃ lam : ι → ℝ, LinearIndependent ℚ lam ∧ ∀ i, |lam i - f i| < d := by
  let e := Fintype.equivFin ι
  obtain ⟨s,hs,h⟩ := ShowcaseProofs.D.exists_independent_shifts (Fintype.card ι)
    (fun i => f (e.symm i)-d) (fun i => f (e.symm i)+d) (fun _ => by linarith)
  refine ⟨s ∘ e, hs.comp e e.injective, ?_⟩
  intro i
  have hh := h (e i)
  rw [Equiv.symm_apply_apply] at hh
  rw [Function.comp_apply,abs_lt]
  exact ⟨by linarith [hh.1],by linarith [hh.2]⟩

private theorem place_inj (P : Packet r m) : Function.Injective P.place := by
  intro i j h
  cases i <;> cases j
  · rfl
  · exact (P.hsite _ h.symm).elim
  · exact (P.hsite _ h).elim
  · exact congrArg some (P.inj_site h)

theorem place (P : Packet r m) (A : Fin m → SignedList r) (R : ℕ) (L : ℝ)
    (hT : 0 ≤ T) (hδ : 0 < δ) : Nonempty (Placement P A R T L δ) := by
  let K := ∑ j, ∑ i, |(A j).offset i|
  have hK : 0 ≤ K := by unfold K; positivity
  have ho (j i) : |(A j).offset i| ≤ K :=
    (Finset.single_le_sum (f := fun i => |(A j).offset i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ _)).trans (Finset.single_le_sum (f := fun j => ∑ i, |(A j).offset i|)
        (fun _ _ => by positivity) (Finset.mem_univ _))
  let S := K+T+1
  let B := R+2*S
  have hR : 0 ≤ (R:ℝ) := Nat.cast_nonneg _
  obtain ⟨D,⟨hf,hs⟩,⟨hz,hz'⟩,hd⟩ :=
    (((scale_far P.mark P.hm B).and (scale_sep P.mark P.inj_m B)).and
      (((scale_far P.z P.hz L).and (scale_sep P.z P.inj_z L)).and
        (scale_sep P.place (place_inj P) B))).exists
  let initial (k : Fin m × Fin P.n) := D * P.mark k + (A k.1).offset (P.entry k.2)
  obtain ⟨lam,hind,hclose⟩ := independent initial (lt_min hδ zero_lt_one)
  have hc (i) : |lam i - D * P.mark i| ≤ S := by
    have hh := abs_sub_le (lam i) (initial i) (D * P.mark i)
    have ht : initial i - D * P.mark i = (A i.1).offset (P.entry i.2) := by unfold initial; ring
    rw [ht] at hh
    unfold S
    linarith [ho i.1 (P.entry i.2), (lt_min_iff.mp (hclose i)).2]
  let H := R+S+1+∑ k, |D * P.site k|
  have hsum : 0 ≤ ∑ k, |D * P.site k| := by positivity
  let I (k : Option P.Ω) := {x : ℝ | |x - D*P.place k| ≤ S}
  refine ⟨⟨D,lam,hind,?_,?_,fun j i => (lt_min_iff.mp (hclose (j,i))).1,hz,hz',H,
    by unfold H S; linarith,I,fun _ => measurableSet_le (measurable_id.sub_const _).abs
      measurable_const,?_,?_,?_⟩⟩
  · intro i
    have hh := abs_sub_le (D*P.mark i) (lam i) 0
    rw [sub_zero,sub_zero,abs_sub_comm (D*P.mark i)] at hh
    have hi := hf i
    unfold B S at *
    linarith [hc i, show S = K+T+1 from rfl]
  · intro i j hij
    have hh := abs_sub_le (D*P.mark i) (lam i) (D*P.mark j)
    rw [abs_sub_comm (D*P.mark i) (lam i)] at hh
    have hk := hs i j hij
    unfold B at hk
    linarith [hc i,hc j,abs_sub_le (lam i) (lam j) (D*P.mark j)]
  · intro i j hij
    apply disjoint_left.mpr
    intro x h1 h2
    have hb := hd i j hij
    unfold B at hb
    change |x - D*P.place i| ≤ S at h1
    change |x - D*P.place j| ≤ S at h2
    rw [abs_sub_comm] at h1
    linarith [abs_sub_le (D*P.place i) x (D*P.place j)]
  · intro i x hx
    change |x-D*P.site i| ≤ S at hx
    have hi : B < |D * P.site i| := by
      simpa only [Packet.place, mul_zero, sub_zero] using hd (some i) none (by simp)
    have hh := abs_sub_le (D*P.site i) x 0
    have hh' := abs_sub_le x (D*P.site i) 0
    rw [sub_zero,sub_zero,abs_sub_comm (D*P.site i)] at hh
    rw [sub_zero,sub_zero] at hh'
    have hbound := Finset.single_le_sum (f := fun k => |D * P.site k|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have hS : 0 ≤ S := by unfold S; positivity
    unfold B at hi
    constructor
    · linarith
    · unfold H; linarith
  · intro k j l t ht
    have hh := abs_sub_le t (D*P.place k + (A j).offset l) (D*P.place k)
    rw [add_sub_cancel_left] at hh
    change |t - D * P.place k| ≤ S
    unfold S
    linarith [ho j l]


open SchauderTranslates.LpConstruction (SupportedOn)

namespace Placement
variable {p : ℝ≥0∞} [Fact (1 ≤ p)] (S : Placement P A R T L δ)
  (j : Fin m) (v : X p)

def tile (a : ℝ) (l : Fin r) : X p :=
  tr (S.scale * a + (A j).offset l) v

def mainTiles (i : P.Ω) := S.tile j v (P.site i) (P.tag j i)

theorem tile_support (hv : ∀ᵐ x, T < |x| → v x = 0) (k : Option P.Ω) (l : Fin r) :
    SupportedOn (S.tile j v (P.place k) l) (S.cell k) := by
  let t := S.scale * P.place k + (A j).offset l
  filter_upwards [tr_ae t v, (measurePreserving_sub_right volume t).quasiMeasurePreserving.ae hv]
    with x hx h hn
  exact hx.trans (h (lt_of_not_ge (fun h => hn (S.fit k j l x h))))

theorem main_frame (hf : p ≠ ∞) {M : ℝ} (hv : ∀ᵐ x, T < |x| → v x = 0)
    (hpos : 0 < ‖v‖) (hlo : ‖v‖⁻¹ ≤ 2*M) (hhi : ‖v‖ ≤ M) :
    ∃ G : Main p P R S.H M, G.put = synth (S.mainTiles j v) := by
  exact cell_frame hf (fun i => S.meas (some i))
    (fun _ _ h => S.dis (Option.some_injective _ |>.ne h)) S.shell
    (fun i => S.tile_support j v hv (some i) (P.tag j i)) hpos
    (fun _ => tr_norm _ _) hhi hlo

theorem error_array (hf : p ≠ ∞) (hv : ∀ᵐ x, T < |x| → v x = 0)
    (e : Fin r → Option P.Ω → ℝ) :
    ‖∑ l, ∑ z, e l z • S.tile j v (P.place z) l‖ ≤
      ‖v‖ * ∑ l, countNorm p.toReal (e l) := by
  rw [Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  exact Finset.sum_le_sum fun l _ =>
    (synth_norm hf S.dis (fun z => S.tile_support j v hv z l) (norm_nonneg v)
      (fun z => tr_norm _ _) (e l)).le

def shiftOf (i : Fin P.N) := S.scale * P.z i

def engine : X p := v + ∑ k, P.c k • tr (S.shiftOf k) v

def reference (i : Fin P.n) := S.scale * P.mark (j,i) + (A j).offset (P.entry i)

theorem transmit (i : Fin P.n) :
    tr (S.reference j i) (S.engine v) = S.tile j v (P.mark (j,i)) (P.entry i) +
      ∑ k, P.c k • S.tile j v (P.mark (j,i)+P.z k) (P.entry i) := by
  rw [engine,map_add,map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul,tr_trans,tile]
  have he : S.reference j i + S.shiftOf k = S.scale * (P.mark (j,i)+P.z k) + (A j).offset (P.entry i) := by
    unfold reference shiftOf
    ring
  rw [he]

end Placement
end SCSUpdate.Lattice.Physical
