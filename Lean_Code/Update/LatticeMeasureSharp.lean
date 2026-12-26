module

public import Lean_Code.Update.LatticeMeasureChannel
public import Lean_Code.Update.SharpModelTriples

@[expose] public section

/-! Pair and triple channels for the sharp model. The same channel formula
allows either individual sites or a normalized sum over each block. -/

noncomputable section
open Finset
namespace SCSUpdate.SharpModel.Triples
open SCSUpdate.Lattice SCSUpdate.Lattice.MeasureSite
variable {T I J K G : Type} [Fintype T] [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]
  [Fintype G] [AddCommGroup G] [DecidableEq G]

structure Layout (T I J K G : Type) where
  e : I ≃ (J ⊕ K) × Bool
  loc : (J ⊕ K) ≃ G
  block : T → I ⊕ J
  b : J → ℝ
  hb : ∀ j, b j ∈ Set.Icc (0:ℝ) 1
  a : ℝ
  ha : 0 ≤ a

namespace Layout
variable (H : Layout T I J K G)

def totals (x : T → ℝ) (i : I ⊕ J) :=
  H.a * ∑ t ∈ univ with H.block t = i, x t

def group (π : Equiv.Perm I) : I ⊕ J → J ⊕ K :=
  Sum.elim (fun i => (H.e (π i)).1) Sum.inl

def angle (π : Equiv.Perm I) (i : I) := phase (β H.b (H.e (π i)).1) (H.e (π i)).2

omit [Fintype I] [Fintype T] [Fintype J] [Fintype K] [DecidableEq I] [DecidableEq J]
  [DecidableEq K] [Fintype G] [AddCommGroup G] [DecidableEq G] in
theorem unit (π : Equiv.Perm I) (i : I) : ‖H.angle π i‖ = 1 :=
  phase_unit (β_bound H.b H.hb _) _

def omega (π : Equiv.Perm I) := Sum.elim (H.angle π) (fun _ : J => (1:ℂ))

abbrev bank : Readings T where
  K := Equiv.Perm I
  ch π := spike (show 0 < (Fintype.card (Equiv.Perm I):ℝ)⁻¹ by positivity) H.ha
    (H.loc ∘ H.group π ∘ H.block) (H.omega π ∘ H.block)
    (fun t => by unfold omega; cases he : H.block t <;> simp [he,H.unit])

def signal (x : T → ℝ) (π : Equiv.Perm I) :=
  synth (π.trans H.e) (H.angle π) (H.totals x ∘ Sum.inl) (H.totals x ∘ Sum.inr)

def plus (x : T → ℝ) (π : Equiv.Perm I) :=
  synth (π.trans H.e) (fun _ => 1) (H.totals x ∘ Sum.inl) (H.totals x ∘ Sum.inr)

omit [Fintype K] [DecidableEq K] [Fintype G] [AddCommGroup G] [DecidableEq G] in
theorem factor (x : T → ℝ) (r : ℝ) (f : I ⊕ J → ℂ) :
    ∑ t, (x t : ℂ) * (((r * H.a : ℝ) : ℂ) * f (H.block t)) =
      (r:ℂ) * ∑ i, (H.totals x i : ℂ) * f i := by
  rw [← sum_fiberwise _ H.block, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [totals,Complex.ofReal_mul H.a,Complex.ofReal_sum,mul_sum, sum_mul, mul_sum]
  refine sum_congr rfl fun t ht => ?_
  rw [(mem_filter.mp ht).2,Complex.ofReal_mul]
  ring

omit [Fintype K] [Fintype G] [AddCommGroup G] [DecidableEq G] in
theorem as_synth (x : T → ℝ) (π : Equiv.Perm I) (ω : I → ℂ) (g : J ⊕ K) :
    ∑ i, (H.totals x i : ℂ) * (if H.group π i = g then Sum.elim ω (fun _ => 1) i else 0) =
      synth (π.trans H.e) ω (H.totals x ∘ Sum.inl) (H.totals x ∘ Sum.inr) g := by
  rw [Fintype.sum_sum_type, synth, ← PiLp.proj_apply (𝕜 := ℝ)]
  simp only [map_add, map_sum, map_smul, PiLp.proj_apply, exceptional, EuclideanSpace.single,
    PiLp.single_apply, Complex.real_smul, group, Function.comp_apply,
    Equiv.trans_apply, Sum.elim_inl, Sum.elim_inr, eq_comm]

def out (π : Equiv.Perm I) (g : J ⊕ K) : H.bank.Out := ⟨π,H.loc g⟩

def normal (I : Type) [Fintype I] [DecidableEq I] :=
  ((Fintype.card (Equiv.Perm I) : ℝ)⁻¹) ^ ((2:ℝ)⁻¹)


omit [Fintype K] in
theorem read (x : T → ℝ) (π : Equiv.Perm I) (g : J ⊕ K) :
    H.bank.read 2 (fun t => (x t:ℂ)) (H.out π g) =
      (normal I : ℂ) * H.signal x π g := by
  have he (t : T) : H.bank.coeff 2 t (H.out π g) =
      (((normal I * H.a : ℝ) : ℂ)) *
        (if H.group π (H.block t) = g then H.omega π (H.block t) else 0) := by
    have hu : ∀ t, ‖(H.omega π ∘ H.block) t‖ = 1 := by
      intro i
      unfold omega
      cases hi : H.block i <;> simp [hi,H.unit]
    have h := spike_coefficient (show 0 < (Fintype.card (Equiv.Perm I):ℝ)⁻¹ by positivity) H.ha
      (H.loc ∘ H.group π ∘ H.block) _ hu 2 t (H.loc g)
    refine h.trans ?_
    simp only [Function.comp_apply, Equiv.apply_eq_iff_eq,
      normal,mul_ite,mul_zero]
  change ∑ t, (x t : ℂ) * H.bank.coeff 2 t (H.out π g) = _
  simp_rw [he]
  rw [H.factor x (normal I) (fun i => if H.group π i = g then H.omega π i else 0)]
  exact congrArg (_ * ·) (H.as_synth x π (H.angle π) g)

omit [Fintype K] in
theorem envelope (x : T → ℝ) (π : Equiv.Perm I) (g : J ⊕ K) :
    (H.bank.env (fun _ => 1) 2 x (H.out π g) : ℂ) =
      (normal I : ℂ) * H.plus x π g := by
  have he (t : T) : H.bank.envelope (fun _ => 1) 2 t (H.out π g) =
      normal I * H.a * (if H.group π (H.block t) = g then 1 else 0) := by
    have hu : ∀ t, ‖(H.omega π ∘ H.block) t‖ = 1 := by
      intro i
      unfold omega
      cases hi : H.block i <;> simp [hi,H.unit]
    have h := spike_envelope (show 0 < (Fintype.card (Equiv.Perm I):ℝ)⁻¹ by positivity) H.ha
      (H.loc ∘ H.group π ∘ H.block) _ hu 2 (fun _ => 1) t (H.loc g)
    refine h.trans ?_
    simp only [Function.comp_apply, Equiv.apply_eq_iff_eq,
      normal,mul_ite,mul_zero]
  change ((∑ t, x t * H.bank.envelope (fun _ => 1) 2 t (H.out π g) : ℝ):ℂ) = _
  simp only [Complex.ofReal_sum, he, Complex.ofReal_mul, apply_ite Complex.ofReal,
    Complex.ofReal_one, Complex.ofReal_zero]
  have h := H.factor x (normal I) (fun i => if H.group π i = g then 1 else 0)
  rw [Complex.ofReal_mul] at h
  rw [h]
  refine congrArg (_ * ·) ?_
  have hi := H.as_synth x π (fun _ => 1) g
  have hc : Sum.elim (fun _ : I => (1:ℂ)) (fun _ : J => 1) = fun _ => 1 := by
    funext i; cases i <;> rfl
  rw [hc] at hi
  exact hi


def phasedEnergy (x : T → ℝ) :=
  ∑ z, ‖H.bank.read 2 (fun t => (x t : ℂ)) z‖^2

def envEnergy (x : T → ℝ) :=
  ∑ z, ‖H.bank.env (fun _ => 1) 2 x z‖^2

def perm (I : Type) [Fintype I] [DecidableEq I] := (Fintype.card (Equiv.Perm I) : ℝ)⁻¹

theorem normal_sq : normal I ^ 2 = perm I := by
  rw [normal, ← one_div (2:ℝ), ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  rfl

omit [Fintype T] [DecidableEq J] [DecidableEq K] in
theorem stack_sum (y : H.bank.Out → ℂ) (z : Equiv.Perm I → Signal J K)
    (hy : ∀ π g, y (H.out π g) = (normal I : ℂ) * z π g) :
    ∑ i, ‖y i‖ ^ 2 = perm I * ∑ π, ‖z π‖ ^ 2 := by
  rw [Fintype.sum_sigma, mul_sum]
  change ∑ π : Equiv.Perm I, ∑ g : G, ‖y ⟨π,g⟩‖^2 = _
  refine sum_congr rfl fun π _ => ?_
  rw [← H.loc.sum_comp (fun g => ‖y ⟨π,g⟩‖^2), PiLp.norm_sq_eq_of_L2, mul_sum]
  refine sum_congr rfl fun g _ => ?_
  change ‖y (H.out π g)‖^2 = _
  rw [hy, norm_mul, mul_pow, Complex.norm_real,Real.norm_eq_abs,sq_abs,normal_sq]

theorem phased_eq (x : T → ℝ) :
    H.phasedEnergy x = perm I * ∑ π, ‖H.signal x π‖ ^ 2 :=
  H.stack_sum _ _ (H.read x)

theorem env_eq (x : T → ℝ) :
    H.envEnergy x = perm I * ∑ π, ‖H.plus x π‖ ^ 2 := by
  have hh := H.stack_sum (fun z => (H.bank.env (fun _ => 1) 2 x z : ℂ)) _ (H.envelope x)
  simpa only [Complex.norm_real] using! hh

omit [Fintype G] [AddCommGroup G] [DecidableEq G] in
theorem average_upper (ω : Equiv.Perm I → I → ℂ) (hω : ∀ π i, ‖ω π i‖ = 1) (x : T → ℝ) :
    perm I * (∑ π : Equiv.Perm I, ‖synth (π.trans H.e) (ω π)
      (H.totals x ∘ Sum.inl) (H.totals x ∘ Sum.inr)‖^2) ≤ 3 * energy (H.totals x) := by
  have h (π : Equiv.Perm I) := synth_bound (π.trans H.e) (ω π) (hω π)
    (H.totals x ∘ Sum.inl) (H.totals x ∘ Sum.inr)
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun π _ => h π)
    (show 0 ≤ perm I by unfold perm; positivity)).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,perm,inv_mul_cancel_left₀ (by positivity)]
  simp [energy,Fintype.sum_sum_type]

theorem upper (x : T → ℝ) : H.phasedEnergy x ≤ 3 * energy (H.totals x) := by
  rw [H.phased_eq]
  exact H.average_upper H.angle H.unit x

theorem upperEnv (x : T → ℝ) : H.envEnergy x ≤ 3 * energy (H.totals x) := by
  rw [H.env_eq]
  exact H.average_upper (fun _ _ => 1) (fun _ _ => norm_one) x

theorem averaged (hI : 2 ≤ Fintype.card I) (x : T → ℝ) (hz : ∑ i, H.totals x i = 0) :
    |H.phasedEnergy x - energy (H.totals x)| ≤
      ((4 * Fintype.card J + 2) / (Fintype.card I : ℝ)) * energy (H.totals x) := by
  rw [H.phased_eq]
  rw [Fintype.sum_sum_type] at hz
  have he : energy (H.totals x) =
      energy (H.totals x ∘ Sum.inl) + energy (H.totals x ∘ Sum.inr) := by
    simp [energy,Fintype.sum_sum_type]
  rw [he]
  exact averaged_energy H.e H.b H.hb hI _ _ hz

theorem kill (x : T → ℝ) (u : ℝ)
    (hi : ∀ i, H.totals x (.inl i) = u) (hj : ∀ j, H.totals x (.inr j) = u * H.b j) :
    H.bank.read 2 (fun t => (x t:ℂ)) = 0 := by
  have h0 (π : Equiv.Perm I) : H.signal x π = 0 := by
    let A := rows (π.trans H.e) H.b H.hb
    have hh : H.signal x π = u • ((∑ i, A.col i) + ∑ j, A.β j • A.ex j) := by
      rw [smul_add, smul_sum, smul_sum]
      apply congrArg₂ (· + ·)
      · refine sum_congr rfl fun i _ => ?_
        rw [Function.comp_apply,hi]
        rfl
      · refine sum_congr rfl fun j _ => ?_
        rw [Function.comp_apply,hj,smul_smul]
        rfl
    rw [hh,A.vanish,smul_zero]
  funext z
  obtain ⟨π,g⟩ := z
  obtain ⟨g,rfl⟩ := H.loc.surjective g
  exact (H.read x π g).trans (by rw [h0]; simp)


omit [Fintype T] [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K] in
theorem peak : H.bank.peak H.a := by
  intro π g
  exact spike_peak (show 0 < (Fintype.card (Equiv.Perm I):ℝ)⁻¹ by positivity) H.ha
    (H.loc ∘ H.group π ∘ H.block) (H.omega π ∘ H.block)
    (fun t => by unfold omega; cases he : H.block t <;> simp [he,H.unit]) g

omit [Fintype T] [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K] in
theorem cost : H.bank.cost 2 = H.a := by
  have he (π : H.bank.K) : ∑ g, (H.bank.ch π).env g ^ (2:ℝ) = H.a ^ (2:ℝ) :=
    spike_cost (show 0 < (Fintype.card (Equiv.Perm I):ℝ)⁻¹ by positivity) H.ha
      (H.loc ∘ H.group π ∘ H.block) (H.omega π ∘ H.block)
      (fun t => by unfold omega; cases he : H.block t <;> simp [he,H.unit]) (by norm_num)
  simp only [Readings.cost, Channels.cost, he, sum_const,card_univ,nsmul_eq_mul]
  change ((Fintype.card (Equiv.Perm I):ℝ) *
    ((Fintype.card (Equiv.Perm I):ℝ)⁻¹ * H.a ^ (2:ℝ))) ^ (2:ℝ)⁻¹ = H.a
  rw [mul_inv_cancel_left₀ (by positivity), Real.rpow_rpow_inv H.ha (by norm_num)]

end Layout
end SCSUpdate.SharpModel.Triples
