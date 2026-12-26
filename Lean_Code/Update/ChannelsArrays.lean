module

public import Lean_Code.Update.ChannelsPhase
public import Lean_Code.Update.ChannelsPlacement

@[expose] public section

/-! Assemble the encoders over all channel coordinates and all lattice
points. Mass normalization makes the matrices independent of the shapes of
the tiles and gives the exact energy identity at exponent two. -/
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter
open scoped ENNReal Topology
namespace SCSUpdate.Channels

variable {ι κ β : Type} [Fintype κ] [Fintype β] [Nonempty β]
    (C : κ → Channel ι)

abbrev Label := Σ k, (C k).G
abbrev Index (β : Type) := Label C × Readings β

def weight (a : Index C β) := (C a.1.1).mass / count β

omit [Fintype κ] in
theorem weight_pos (a : Index C β) : 0 < weight C a :=
  div_pos (C _).pos (count_pos _)

omit [Nonempty β] in
theorem index_sum (F : Index C β → ℝ) :
    ∑ a, F a = ∑ k, ∑ g : (C k).G, ∑ i, F (⟨k,g⟩,i) := by
  rw [Fintype.sum_prod_type, Fintype.sum_sigma]

variable (q : κ → β → ℂ)

def put (r : ℝ) : Data C →ₗ[ℝ] (Index C β → ℝ) where
  toFun y a := encode (q a.1.1) (C a.1.1).mass r (y a.1.1 a.1.2) a.2
  map_add' x y := by funext a; simp only [Pi.add_apply, map_add]
  map_smul' t x := by funext a; simp only [Pi.smul_apply, map_smul, RingHom.id_apply]

def get (r : ℝ) : (Index C β → ℝ) →ₗ[ℝ] Data C where
  toFun x k g := decode (q k) (C k).mass r (fun i => x (⟨k,g⟩,i))
  map_add' x y := by
    funext k g
    exact map_add (decode (q k) (C k).mass r) (fun i => x (⟨k,g⟩,i)) (fun i => y (⟨k,g⟩,i))
  map_smul' t x := by
    funext k g
    exact map_smul (decode (q k) (C k).mass r) t (fun i => x (⟨k,g⟩,i))

abbrev Layout := Tiles (Index C β) (weight C)

variable {C q} (A : Layout (β := β) C)

def U (q : κ → β → ℂ) (p : ℝ≥0∞) [Fact (1 ≤ p)] : Data C →ₗ[ℝ] L ℝ p :=
  (A.write p).comp (put C q p.toReal)

def D (q : κ → β → ℂ) (p : ℝ≥0∞) [Fact (1 ≤ p)] : L ℝ p →ₗ[ℝ] Data C :=
  (get C q p.toReal).comp (A.read p)

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

theorem DU (hq : ∀ k i, ‖q k i‖ = 1) (y : Data C) : D A q p (U A q p y) = y := by
  unfold U D
  rw [LinearMap.comp_apply, LinearMap.comp_apply, A.read_write]
  funext k g
  exact left_inv (hq k) (C k).pos _ (y k g)

theorem norm_U (hq : ∀ k i, ‖q k i‖ = 1) (hp : 0 < p.toReal) (y : Data C) :
    ‖U A q p y‖ ≤ 3 * dataNorm C p.toReal y := by
  unfold U dataNorm
  rw [LinearMap.comp_apply, ← Real.rpow_le_rpow_iff (norm_nonneg _) (by positivity) hp,
    A.write_norm hp, Real.mul_rpow (by norm_num) (by positivity),
    Real.rpow_inv_rpow (by positivity) hp.ne', index_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun g _ => encode_power (hq k) (C k).pos hp (y k g)

theorem norm_D (hq : ∀ k i, ‖q k i‖ = 1) (hp : 1 ≤ p.toReal) (x : L ℝ p) :
    dataNorm C p.toReal (D A q p x) ≤ 3 * ‖x‖ := by
  have hp0 := zero_lt_one.trans_le hp
  unfold D dataNorm
  rw [LinearMap.comp_apply, ← Real.rpow_le_rpow_iff (by positivity) (by positivity) hp0,
    Real.rpow_inv_rpow (by positivity) hp0.ne', Real.mul_rpow (by norm_num) (norm_nonneg _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (A.read_norm hp x) (by positivity))
  rw [index_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun g _ =>
    decode_power (hq k) (C k).pos hp (fun i => A.read p x (⟨k,g⟩,i))

theorem norm_U_sq (hq : ∀ k i, ‖q k i‖ = 1) (hp : p.toReal = 2) (y : Data C) :
    ‖U A q p y‖^2 = ∑ k, ∑ g, (‖(y k g).1‖^2 / 2 + |(y k g).2|^2) := by
  have h := A.write_norm (show 0 < p.toReal by rw [hp]; norm_num) (put C q p.toReal y)
  rw [index_sum, hp] at h
  simp only [Real.rpow_two] at h
  unfold U
  rw [LinearMap.comp_apply, hp, h]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun g _ =>
    encode_sq (hq k) (C k).pos (y k g)

omit [Nonempty β] in
theorem U_support {B T : ℝ} (h : ∀ a, A.cell a ⊆ Set.Icc B T) (y : Data C) :
    ∀ᵐ t : ℝ, U A q p y t ≠ 0 → t ∈ Set.Icc B T := by
  filter_upwards [A.write_ae p (put C q p.toReal y)] with t ht
  change A.write p (put C q p.toReal y) t ≠ 0 → _
  rw [ht]
  intro hn
  obtain ⟨a,ha⟩ := A.raw_ne hn
  exact h a ha

omit [Fintype κ] [Nonempty β] in
theorem D_agree {B T : ℝ} (h : ∀ a, A.cell a ⊆ Set.Icc B T) (x z : L ℝ p)
    (hx : ∀ᵐ t : ℝ, t ∈ Set.Icc B T → x t = z t) : D A q p x = D A q p z := by
  have he : A.read p x = A.read p z := by
    funext i
    rw [A.read_apply, A.read_apply,
      setIntegral_congr_ae (A.meas i) (hx.mono fun _ ht hi => ht (h i hi))]
  rw [D, LinearMap.comp_apply, LinearMap.comp_apply, he]

/-- Amplitude of the common step function. The mass scaling needed for
the linear embedding is absent here and so the step is independent of p. -/
def amp (C : κ → Channel ι) (q : κ → β → ℂ) (i : Index C β) : ℝ :=
  signal (spin (q i.1.1) i.2) ((C i.1.1).f i.1.2, (C i.1.1).env i.1.2)

omit [Fintype κ] [Fintype β] [Nonempty β] in
theorem amp_bound (hq : ∀ k i, ‖q k i‖ = 1) (i : Index C β) :
    0 ≤ amp C q i ∧ amp C q i ≤ 2 * (C i.1.1).env i.1.2 :=
  signal_bound (spin_norm (hq _) _) ((C _).dom _)

omit [Fintype κ] [Fintype β] [Nonempty β] in
theorem env_nonneg (k : κ) (g : (C k).G) : 0 ≤ (C k).env g :=
  (norm_nonneg _).trans ((C k).dom g)

omit [Nonempty β] in
theorem raw_nonneg (hq : ∀ k i, ‖q k i‖ = 1) (x : ℝ) : 0 ≤ A.raw (amp C q) x := by
  by_cases hx : A.raw (amp C q) x = 0
  · exact hx.ge
  obtain ⟨i,hi⟩ := A.raw_ne hx
  rw [A.raw_mem _ hi]
  exact (amp_bound hq _).1

omit [Nonempty β] in
theorem raw_sup (hq : ∀ k i, ‖q k i‖ = 1) {M : ℝ} (hM : 0 ≤ M)
    (hu : ∀ k g, (C k).env g ≤ M) :
    eLpNorm (A.raw (amp C q)) ∞ volume ≤ ENNReal.ofReal (2*M) := by
  have hm := (Lp.memLp (A.write ∞ (amp C q))).ae_eq (A.write_ae ∞ _)
  rw [eLpNorm_exponent_top hm.aestronglyMeasurable]
  refine eLpNormEssSup_le_of_ae_bound (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (raw_nonneg A hq x)]
  by_cases hx : A.raw (amp C q) x = 0
  · rw [hx]; positivity
  obtain ⟨i,hi⟩ := A.raw_ne hx
  rw [A.raw_mem _ hi]
  exact (amp_bound hq _).2.trans (mul_le_mul_of_nonneg_left (hu _ _) (by norm_num))

theorem raw_cost (hq : ∀ k i, ‖q k i‖ = 1) {r : ℝ} (hr : 1 ≤ r) :
    eLpNorm (A.raw (amp C q)) (.ofReal r) volume ≤ ENNReal.ofReal (2 * cost C r) := by
  let : Fact (1 ≤ ENNReal.ofReal r) := ⟨ENNReal.one_le_ofReal.mpr hr⟩
  let v := A.write (ENNReal.ofReal r) (amp C q)
  have he : eLpNorm (A.raw (amp C q)) (.ofReal r) volume = ENNReal.ofReal ‖v‖ := by
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp v).eLpNorm_ne_top]
    exact (eLpNorm_congr_ae (A.write_ae _ _)).symm
  have hr0 := zero_lt_one.trans_le hr
  have hc := count_pos β
  have hnon : 0 ≤ ∑ k, (C k).mass * ∑ g, (C k).env g ^ r :=
    Finset.sum_nonneg fun k _ => mul_nonneg (C k).pos.le
      (Finset.sum_nonneg fun g _ => Real.rpow_nonneg (env_nonneg k g) _)
  rw [he]
  apply ENNReal.ofReal_le_ofReal
  have hv := A.write_norm (p := ENNReal.ofReal r)
    (by rwa [ENNReal.toReal_ofReal hr0.le]) (amp C q)
  rw [ENNReal.toReal_ofReal hr0.le] at hv
  unfold cost v
  rw [← Real.rpow_le_rpow_iff (norm_nonneg _) (by positivity) hr0, hv,
    Real.mul_rpow (by norm_num) (by positivity), Real.rpow_inv_rpow hnon hr0.ne',
    index_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun g _ => ?_
  calc
    _ ≤ ∑ _ : Readings β, (C k).mass / count β * (2 * (C k).env g) ^ r := by
      refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_
        (div_nonneg (C k).pos.le hc.le)
      rw [abs_of_nonneg (amp_bound hq _).1]
      exact Real.rpow_le_rpow (amp_bound hq _).1 (amp_bound hq _).2 hr0.le
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
        show (↑(Fintype.card (Readings β)) : ℝ) * ((C k).mass / count β) = (C k).mass
          from mul_div_cancel₀ _ hc.ne', Real.mul_rpow (by norm_num) (env_nonneg k g)]
      ring

end SCSUpdate.Channels
