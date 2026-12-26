module

public import Lean_Code.Update.Rank
public import Lean_Code.PositiveBiorthogonal.PairingNorms

@[expose] public section

/-! Working with measurable representatives of closed subspaces and their norming maps. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology ComplexConjugate
open SchauderTranslates.LpConstruction (integral_norm_rpow integrable_norm_rpow)
open PositiveBiorthogonal (pairing)
namespace SCSUpdate.RankProof

variable {𝕜 : Type} [RCLike 𝕜] {p q : ℝ≥0∞}

def J (r : ℝ) (z : 𝕜) : 𝕜 := (‖z‖ ^ (r-2) : ℝ) • conj z

@[simp] theorem J_zero (r : ℝ) : J r (0 : 𝕜) = 0 := by simp [J]

theorem J_mul (r : ℝ) (x y : 𝕜) : J r (x * y) = J r x * J r y := by
  simp only [J, RCLike.real_smul_eq_coe_mul, norm_mul, map_mul,
    Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  ring

theorem J_eq (r : ℝ) (z : 𝕜) :
    J r z = PositiveBiorthogonal.powerNormingPhase z (r-1) := by
  by_cases hz : z = 0
  · simp [hz, PositiveBiorthogonal.powerNormingPhase, PositiveBiorthogonal.normingPhase]
  have hn := norm_ne_zero_iff.mpr hz
  have hn' : (‖z‖ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hn
  unfold J PositiveBiorthogonal.powerNormingPhase PositiveBiorthogonal.normingPhase
  rw [RCLike.real_smul_eq_coe_mul, show r - 1 = r - 2 + 1 by ring,
    Real.rpow_add_one hn, RCLike.ofReal_mul]
  field_simp

theorem norm_J {r : ℝ} (hr : 1 < r) (z : 𝕜) : ‖J r z‖ = ‖z‖ ^ (r-1) := by
  rw [J_eq]
  exact PositiveBiorthogonal.norm_powerNormingPhase _ _ (sub_pos.mpr hr)

theorem mul_J {r : ℝ} (hr : 1 < r) (z : 𝕜) : z * J r z = (‖z‖ ^ r : ℝ) := by
  rw [J_eq, PositiveBiorthogonal.mul_powerNormingPhase z _ (sub_pos.mpr hr), sub_add_cancel]

theorem J_ne_zero {r : ℝ} (hr : 1 < r) {z : 𝕜} (hz : z ≠ 0) : J r z ≠ 0 := by
  rw [← norm_pos_iff, norm_J hr]
  exact Real.rpow_pos_of_pos (norm_pos_iff.mpr hz) _

theorem J_inv {r s : ℝ} (hrs : r.HolderConjugate s) (z : 𝕜) : J s (J r z) = z := by
  by_cases hz : z = 0
  · simp [hz]
  apply mul_left_cancel₀ (J_ne_zero hrs.lt hz)
  rw [mul_J hrs.symm.lt, norm_J hrs.lt, ← Real.rpow_mul (norm_nonneg _), hrs.sub_one_mul_conj,
    mul_comm, mul_J hrs.lt]

theorem J_memLp [ENNReal.HolderConjugate p q] (hp : p ≠ ∞) (hq : q ≠ ∞) (f : L 𝕜 p) :
    ∃ g : L 𝕜 q, (g : ℝ → 𝕜) =ᵐ[volume] (J p.toReal ∘ f) ∧
      ‖g‖ = ‖f‖ ^ (p.toReal-1) ∧ pairing f g = (‖f‖ ^ p.toReal : ℝ) := by
  have hr := ENNReal.HolderConjugate.toReal_of_ne_top hp hq
  have hp0 : p ≠ 0 := (ENNReal.toReal_pos_iff.mp hr.pos).1.ne'
  have ht := sub_pos.mpr hr.lt
  have he : q * ENNReal.ofReal (p.toReal-1) = p := by
    conv_lhs => lhs; rw [← ENNReal.ofReal_toReal hq]
    rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg, mul_comm, hr.sub_one_mul_conj,
      ENNReal.ofReal_toReal hp]
  let raw := J p.toReal ∘ f
  have hrm : AEStronglyMeasurable raw volume := by
    simp only [raw, Function.comp_def, J_eq]
    exact (PositiveBiorthogonal.stronglyMeasurable_powerNormingPhase f
      (Lp.stronglyMeasurable f) _).aestronglyMeasurable
  have hm : eLpNorm raw q volume = eLpNorm f p volume ^ (p.toReal-1) := by
    have hh : eLpNorm raw q volume = eLpNorm (fun x => ‖f x‖ ^ (p.toReal-1)) q volume := by
      exact eLpNorm_congr_norm_ae hrm
        ((Lp.stronglyMeasurable f).norm.measurable.pow_const (p.toReal-1)).aestronglyMeasurable
        (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        exact norm_J hr.lt (f x))
    rw [hh, eLpNorm_norm_rpow f (Lp.aestronglyMeasurable f) ht, he]
  have hraw : MemLp raw q volume := by
    rw [memLp_iff, hm]
    exact ENNReal.rpow_lt_top_of_nonneg ht.le (Lp.eLpNorm_ne_top f)
  refine ⟨hraw.toLp raw, hraw.coeFn_toLp, ?_, ?_⟩
  · rw [Lp.norm_toLp, hm, ← ENNReal.toReal_rpow, Lp.norm_def]
  · unfold pairing
    rw [← integral_norm_rpow f hp0 hp, ← integral_ofReal]
    exact integral_congr_ae (hraw.coeFn_toLp.mono fun x hx => by dsimp only; rw [hx]; exact mul_J hr.lt _)


/-- Membership of a representative in an Lp subspace, modulo null sets. -/
def InSpace (U : Submodule 𝕜 (L 𝕜 p)) (f : ℝ → 𝕜) : Prop :=
  ∃ x ∈ U, (x : ℝ → 𝕜) =ᵐ[volume] f

namespace InSpace
variable {U : Submodule 𝕜 (L 𝕜 p)} {f g : ℝ → 𝕜}

theorem memLp (h : InSpace U f) : MemLp f p volume := by
  obtain ⟨x, _, he⟩ := h
  exact (Lp.memLp x).ae_eq he

theorem cong (h : InSpace U f) (he : f =ᵐ[volume] g) : InSpace U g := by
  obtain ⟨x, hx, h'⟩ := h
  exact ⟨x, hx, h'.trans he⟩

theorem ext (h : InSpace U f) (he : ∀ t, f t = g t) : InSpace U g :=
  h.cong (Eventually.of_forall he)

theorem coe {x : L 𝕜 p} (h : x ∈ U) : InSpace U x := ⟨x, h, EventuallyEq.rfl⟩

theorem to_mem {x : L 𝕜 p} (h : InSpace U x) : x ∈ U := by
  obtain ⟨y, hy, he⟩ := h
  rwa [← Lp.ext he]

theorem add (h : InSpace U f) (k : InSpace U g) : InSpace U (fun x => f x + g x) := by
  obtain ⟨x, hx, he⟩ := h
  obtain ⟨y, hy, hf⟩ := k
  exact ⟨x+y, U.add_mem hx hy, (Lp.coeFn_add x y).trans (he.add hf)⟩

theorem sub (h : InSpace U f) (k : InSpace U g) : InSpace U (fun x => f x - g x) := by
  obtain ⟨x, hx, he⟩ := h
  obtain ⟨y, hy, hf⟩ := k
  exact ⟨x-y, U.sub_mem hx hy, (Lp.coeFn_sub x y).trans (he.sub hf)⟩

theorem mul (h : InSpace U f) (c : 𝕜) : InSpace U (fun x => c * f x) := by
  obtain ⟨x, hx, he⟩ := h
  refine ⟨c • x, U.smul_mem c hx, ?_⟩
  filter_upwards [Lp.coeFn_smul c x, he] with t ht ht'
  rw [ht, Pi.smul_apply, ht', smul_eq_mul]

theorem smul (h : InSpace U f) (c : ℝ) : InSpace U (fun x => c • f x) :=
  (h.mul (c : 𝕜)).ext (fun _ => (RCLike.real_smul_eq_coe_mul _ _).symm)

theorem lim [Fact (1 ≤ p)] (hp : p ≠ ∞) (hc : IsClosed (U : Set (L 𝕜 p)))
    {w : ℕ → ℝ → 𝕜} (hw : ∀ n, InSpace U (w n))
    {b : ℝ → ℝ} (hb : MemLp b p volume)
    (hbound : ∀ n x, ‖w n x‖ ≤ b x)
    (hlim : ∀ x, Tendsto (fun n => w n x) atTop (𝓝 (f x))) : InSpace U f := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hr := ENNReal.toReal_ne_zero.mpr ⟨hp0, hp⟩
  have hf : MemLp f p volume := hb.of_le
    (aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hw n).memLp.aestronglyMeasurable)
      (Eventually.of_forall hlim))
    (Eventually.of_forall fun x => (le_of_tendsto (hlim x).norm
      (Eventually.of_forall fun n => hbound n x)).trans (le_abs_self _))
  choose u hu hue using hw
  let v := hf.toLp f
  suffices hh : Tendsto u atTop (𝓝 v) from
    ⟨v, hc.mem_of_tendsto hh (Eventually.of_forall hu), hf.coeFn_toLp⟩
  let g (n : ℕ) (x : ℝ) := ‖(u n - v) x‖ ^ p.toReal
  let d := fun x => b x + ‖v x‖
  have hd : MemLp d p volume := hb.add (Lp.memLp v).norm
  have hi : Integrable (fun x => ‖d x‖ ^ p.toReal) volume :=
    memLp_one_iff_integrable.mp (hd.norm_rpow hp0 hp)
  have he (n) : ∀ᵐ x, (u n - v) x = w n x - v x := by
    filter_upwards [Lp.coeFn_sub (u n) v, hue n] with x hx h'
    rw [hx, Pi.sub_apply, h']
  have hl : Tendsto (fun n => ∫ x, g n x) atTop (𝓝 (∫ _ : ℝ, (0:ℝ))) := by
    refine tendsto_integral_of_dominated_convergence _
      (fun n => (integrable_norm_rpow (u n-v) hp0 hp).1) hi ?_ ?_
    · intro n
      filter_upwards [he n] with x hx
      unfold g
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), hx]
      apply Real.rpow_le_rpow (norm_nonneg _) _ ENNReal.toReal_nonneg
      exact ((norm_sub_le _ _).trans (add_le_add_left (hbound n x) _)).trans (le_abs_self _)
    · filter_upwards [ae_all_iff.mpr he, hf.coeFn_toLp] with x hx hv
      have hh := ((hlim x).sub (tendsto_const_nhds (x := f x))).norm.rpow_const
        (Or.inr (show 0 ≤ p.toReal from ENNReal.toReal_nonneg))
      simp only [sub_self, norm_zero, Real.zero_rpow hr] at hh
      simpa only [g, hx, v, hv] using hh
  simp only [g, integral_zero, integral_norm_rpow _ hp0 hp] at hl
  have h := hl.rpow_const (Or.inr (inv_nonneg.mpr ENNReal.toReal_nonneg) :
    (0:ℝ) ≠ 0 ∨ 0 ≤ p.toReal⁻¹)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [ Real.rpow_rpow_inv (norm_nonneg _) hr,
    Real.zero_rpow (inv_ne_zero hr)] using h

end InSpace
end SCSUpdate.RankProof
