module

public import Lean_Code.Update.LatticeSigned

@[expose] public section

/-!
# Numbering the single bank and reading its observations
-/

noncomputable section
namespace SCSUpdate.Lattice
open Finset Sites Density Channels
namespace Setup
variable {F : Scale} {s ε p H B : ℝ} (P : Setup F s ε) {r m : ℕ}

abbrev Length (r : ℕ) := Fintype.card (P.Input r)
abbrev Index (r : ℕ) := Fin (P.Length r)
abbrev Order (r : ℕ) := P.Index r ≃ P.Input r

def code (e : P.Order r) (m : ℕ) : Fin m × P.Index r ≃ Fin m × P.Input r :=
  (Equiv.refl _).prodCongr e

structure Location where
  loc : P.Physical → ℝ
  inj : Function.Injective loc
  zero : loc 0 = 0
  add : ∀ i z, P.positive z ≠ 0 → loc (axisMarker i + z) = loc (axisMarker i) + loc z

lemma placement : Nonempty P.Location := by
  obtain ⟨e,he,h₀,ha⟩ := bank_placement P.Dims P.K (n:=P.n) (a:=P.a)
    (P.bounds.radius.trans (by omega)) P.bounds.H_pos
  exact ⟨⟨e,he,h₀,fun i z hz => ha i z (right_ne_zero_of_mul hz)⟩⟩

variable [NeZero r]

lemma length_pos : 0 < P.Length r := Fintype.card_pos

abbrev pack (e : P.Order r) (U : Readings (Fin m × P.Input r)) (g : P.Location) : Bank r m where
  n := P.Length r
  hn := P.length_pos
  G := P.Physical
  a := P.positive
  ha := P.positive_nonneg
  h0 := P.positive_zero
  mark i := axisMarker (e i).1
  hm _ := axisMarker_ne _
  entry i := (e i).2
  distinct _ _ he hm := e.injective (Prod.ext (axisMarker_inj hm) he)
  e := g.loc
  e0 := g.zero
  inj := g.inj
  add i := g.add (e i).1
  sign v := P.markerSign (P.code e m v)
  hs i := (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp (P.markerSign_abs _)
  K := U.K
  ch := (U.reindex (P.code e m)).ch

variable (e : P.Order r) (U : Readings (Fin m × P.Input r)) (g : P.Location)

lemma pack_off (δ : ℝ) (hδ : 0 ≤ δ) (hu : (1+(2*ε)^s)^F.d-1 ≤ δ^s) :
    countNorm s (P.pack e U g).off ≤ δ := by
  have he : (P.pack e U g).off = (fun z : P.Physical => if z = 0 then 0 else P.positive z) := by
    funext z
    unfold Bank.off
    by_cases hz : z = 0
    · rw [ite_eq_left hz, ite_eq_left hz]
    · rw [ite_eq_right hz, ite_eq_right hz]
  rw [he]
  exact P.product_tail δ hδ hu

lemma pack_extras (p : ℝ) (j : Fin m) (x : P.Index r → ℝ) :
    (P.pack e U g).extras p j x = P.reading U p j (x ∘ e.symm) := by
  unfold Bank.extras reading
  rw [← e.sum_comp]
  apply sum_congr rfl
  intro i _
  rw [Function.comp_apply, Equiv.symm_apply_apply]
  rfl

lemma pack_obs (j : Fin m) (x : P.Index r → ℝ) (l : Fin r) (z : P.Physical) :
    (P.pack e U g).obs j x (l,z) =
      P.phase z * left P.physical (Fin r) (x ∘ e.symm) (z,l) := by
  change (∑ i : P.Index r, if (e i).2 = l then
    (P.markerSign (j, e i) * x i) * P.positive (z - axisMarker (e i).1) else 0) = _
  let f (i : P.Input r) :=
    if i.2 = l then (P.markerSign (j,i) * x (e.symm i)) * P.positive (z - axisMarker i.1) else 0
  have he : (∑ i : P.Index r, if (e i).2 = l then
    (P.markerSign (j,e i) * x i) * P.positive (z - axisMarker (e i).1) else 0) =
      ∑ i, f i := by
    rw [← e.sum_comp]
    exact sum_congr rfl fun i _ => by simp [f]
  rw [he, Fintype.sum_prod_type, left_apply, physical_apply, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single l]
  · simp only [f, ite_true, markerSign, Function.comp_apply]
    rw [mul_right_comm, P.signed, mul_assoc]
  · exact fun a _ ha => ite_eq_right ha
  · simp

lemma pack_norm (j : Fin m) (x : P.Index r → ℝ) (p : ℝ) :
    countNorm p ((P.pack e U g).obs j x) =
      countNorm p (left P.physical (Fin r) (x ∘ e.symm)) := by
  rw [← countNorm_reindex p (Equiv.prodComm (Fin r) P.Physical)
      (left P.physical (Fin r) (x ∘ e.symm))]
  unfold countNorm
  congr 1
  apply sum_congr rfl
  rintro ⟨l,z⟩ _
  rw [P.pack_obs, Real.norm_eq_abs, abs_mul, P.phase_abs, one_mul]
  rfl

def unmodulate : Op (Fin r × P.Physical) (P.Physical × Fin r) where
  toFun y z := P.phase z.1 * y (z.2,z.1)
  map_add' x y := by funext z; simp [mul_add]
  map_smul' t x := by funext z; simp [mul_left_comm]

omit [NeZero r] in
lemma unmodulate_norm (p : ℝ) (x : Fin r × P.Physical → ℝ) :
    countNorm p (P.unmodulate x) = countNorm p x := by
  rw [← countNorm_reindex p (Equiv.prodComm P.Physical (Fin r)) x]
  unfold countNorm
  congr 1
  apply sum_congr rfl
  intro z _
  change ‖P.phase z.1 * x (z.2,z.1)‖ ^ p = _
  rw [Real.norm_eq_abs, abs_mul, P.phase_abs, one_mul]
  rfl

lemma unmodulate_obs (j : Fin m) (x : P.Index r → ℝ) (y : Fin r × P.Physical → ℝ)
    (hy : ∀ l z, z ≠ 0 → y (l,z) = (P.pack e U g).obs j x (l,z)) (z : P.Physical)
    (l : Fin r) (hz : z ≠ 0) :
    P.unmodulate y (z,l) = left P.physical (Fin r) (x ∘ e.symm) (z,l) := by
  change P.phase z * y (l,z) = _
  rw [hy l z hz, pack_obs, ← mul_assoc, P.phase_sq, one_mul]

def coordCost (r : ℕ) := (P.Length r : ℝ) * (numFaces F * 2^F.d)

lemma coordCost_pos : 0 < P.coordCost r := by
  have hn := P.length_pos (r:=r)
  unfold coordCost numFaces
  positivity

omit [NeZero r] in
lemma pack_coords (hp : Valid F s p) (σ : Fin r → ℝ) (H : ℝ) (x : P.Index r → ℝ) :
    ∑ i, |x i| ≤ P.coordCost r * P.W σ p H (x ∘ e.symm) := by
  rw [← e.symm.sum_comp]
  refine (sum_le_card_nsmul _ _ _ (fun i _ =>
    P.coordinate hp σ H (x ∘ e.symm) i)).trans_eq ?_
  rw [card_univ, nsmul_eq_mul, ← mul_assoc]
  rfl

omit [NeZero r] in
lemma pack_cuts {σ : Fin r → ℝ} {C : ℝ} (h : P.Ordered e σ p H C)
    (k : ℕ) (x : P.Index r → ℝ) :
    P.W σ p H ((Block.trunc k x) ∘ e.symm) ≤ C * P.W σ p H (x ∘ e.symm) :=
  h k (x ∘ e.symm)

abbrev dataIn := (Fin r × P.Physical → ℝ) × Channels.Data U.ch

lemma pack_decoder {σ : Fin r → ℝ} {j : Fin m} {A D : ℝ}
    (hA : 1 ≤ A)
    (h : P.ReadsAux U p H A j σ) (hd : P.reconstructs σ p H D) :
    ∃ V : P.dataIn U →ₗ[ℝ] (P.Index r → ℝ),
      (∀ x (y : Fin r × P.Physical → ℝ), (∀ l z, z ≠ 0 → y (l,z) = (P.pack e U g).obs j x (l,z)) →
        V (y, (P.pack e U g).extras p j x) = x) ∧
      ∀ y t, P.W σ p H (V (y,t) ∘ e.symm) ≤
        D*A * (countNorm p y + Channels.dataNorm U.ch p t) := by
  obtain ⟨L, hi, hl⟩ := hd
  choose T hT htr using h.decode
  let J : Channels.Data U.ch →ₗ[ℝ] (Aux F.d → P.Output r → ℝ) := LinearMap.pi T
  let R := (P.unmodulate (r:=r)).prodMap J
  let V := (LinearMap.funLeft ℝ ℝ e).comp (L.comp R)
  refine ⟨V, ?_, ?_⟩
  · intro x y hy
    have he : J ((P.pack e U g).extras p j x) =
        fun row => P.auxRow σ p H row (x ∘ e.symm) := by
      rw [P.pack_extras]
      exact funext fun i => htr i _
    change (LinearMap.funLeft ℝ ℝ e) (L (P.unmodulate y, J ((P.pack e U g).extras p j x))) = _
    rw [he, hi _ _ (P.unmodulate_obs e U g j x y hy)]
    funext i
    rw [LinearMap.funLeft_apply, Function.comp_apply, Equiv.symm_apply_apply]
  · intro y t
    have he : V (y,t) ∘ e.symm = L (P.unmodulate y, J t) := by
      funext i
      change L _ (e (e.symm i)) = _
      rw [e.apply_symm_apply]
      rfl
    have hn : 0 ≤ Channels.dataNorm U.ch p t := by unfold Channels.dataNorm; positivity
    have hx := countNorm_nonneg p y
    have ha := zero_le_one.trans hA
    rw [he, mul_assoc]
    apply hl _ _ _ (by positivity)
    · rw [P.unmodulate_norm]
      exact (le_add_of_nonneg_right hn : countNorm p y ≤ _).trans
        (le_mul_of_one_le_left (add_nonneg hx hn) hA)
    · intro row
      exact (hT row t).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hx) ha)

lemma pack_model {σ : Fin r → ℝ} {j : Fin m} {A D K C δ : ℝ}
    (hB : F.Rules B) (hp : Valid F s p) (hσ : ∀ i, |σ i| = 1) (hH : 0 < H)
    (hA : 1 ≤ A) (h : P.ReadsAux U p H A j σ) (hd : P.reconstructs σ p H D)
    (ho : P.Ordered e σ p H K)
    (h₁ : K ≤ C) (h₂ : numFaces F * 6^F.d + A ≤ C) (h₃ : D*A ≤ C)
    (ht : (B+2)^F.d * ε ≤ 1) (hc : r * ((numFaces F)^2 * (7*ε) + H⁻¹) ≤ δ) :
    Nonempty ((P.pack e U g).Model σ j p C δ (P.coordCost r)) := by
  obtain ⟨V,hi,hv⟩ := P.pack_decoder e U g hA h hd
  refine ⟨⟨fun x => P.W σ p H (x ∘ e.symm),
    (P.u σ p).comp (LinearMap.funLeft ℝ ℝ e.symm), V,
    fun _ => P.W_nonneg _ _ _ _, ?_, P.pack_coords e hp σ H, ?_, ?_, ?_, hi, ?_, ?_⟩⟩
  · intro k x
    exact (P.pack_cuts e ho k x).trans (mul_le_mul_of_nonneg_right h₁ (P.W_nonneg _ _ _ _))
  · intro x
    exact P.u_bound hp hσ H (x ∘ e.symm)
  · obtain ⟨y,hy,hw⟩ := P.witness_test hB hp σ hσ H ht
    refine ⟨y ∘ e, ?_⟩
    change P.u σ p ((y ∘ e) ∘ e.symm) = 1 ∧ P.W σ p H ((y ∘ e) ∘ e.symm) ≤ 2
    simpa only [Function.comp_assoc, e.self_comp_symm, Function.comp_id] using And.intro hy hw
  · intro x
    rw [P.pack_norm, P.pack_extras]
    change countNorm p _ + Channels.dataNorm U.ch p _ ≤ _
    exact (add_le_add (P.physical_bound hp r σ H (x ∘ e.symm)) (h.upper _)).trans
      ((add_mul _ _ _).ge.trans (mul_le_mul_of_nonneg_right h₂ (P.W_nonneg _ _ _ _)))
  · intro y t
    have hn : 0 ≤ Channels.dataNorm U.ch p t := by unfold Channels.dataNorm; positivity
    exact (hv y t).trans
      (mul_le_mul_of_nonneg_right h₃ (add_nonneg (countNorm_nonneg p y) hn))
  · intro x
    simp only [P.pack_obs, P.phase_zero, LinearMap.comp_apply]
    exact (P.center_bound hp σ hH (x ∘ e.symm)).trans
      (mul_le_mul_of_nonneg_right hc (P.W_nonneg _ _ _ _))

end Setup
end SCSUpdate.Lattice
