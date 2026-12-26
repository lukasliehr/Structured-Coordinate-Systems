module

public import Mathlib

@[expose] public section

/-! Weighted Hölder and summation for the Hardy kernel (Showcase-D, lem:hardy). -/

noncomputable section

open Finset MeasureTheory intervalIntegral Filter
open scoped Topology

namespace ShowcaseProofs.D

/-- The Schur bounds on the two weighted sums imply the finite-section Hardy
estimate by the weighted Hölder calculation in the manuscript. -/
theorem weightedHardy_finset {J H : Type*} (rows : Finset J) (cols : Finset H)
    {p q : ℝ} (hpq : p.HolderConjugate q)
    (K : J → H → ℝ) (u : J → ℝ) (w x : H → ℝ)
    (hK : ∀ j h, 0 ≤ K j h) (hu : ∀ j, 0 < u j) (hw : ∀ h, 0 < w h)
    (C₁ C₂ : ℝ) (hC₁ : 0 ≤ C₁)
    (hrow : ∀ j ∈ rows, ∑ h ∈ cols, K j h * w h ^ q ≤ C₁ * u j ^ q)
    (hcol : ∀ h ∈ cols, ∑ j ∈ rows, K j h * u j ^ p ≤ C₂ * w h ^ p) :
    ∑ j ∈ rows, |∑ h ∈ cols, K j h * x h| ^ p ≤
      (C₁ ^ (p / q) * C₂) * ∑ h ∈ cols, |x h| ^ p := by
  have hp : 0 < p := hpq.pos
  have hq : 0 < q := hpq.symm.pos
  have hrowLp (j : J) (hj : j ∈ rows) :
      |∑ h ∈ cols, K j h * x h| ^ p ≤
        C₁ ^ (p / q) * u j ^ p * ∑ h ∈ cols, K j h * (|x h| / w h) ^ p := by
    let a (h : H) := (K j h) ^ (1 / p) * (|x h| / w h)
    let b (h : H) := (K j h) ^ (1 / q) * w h
    have ha (h : H) : 0 ≤ a h :=
      mul_nonneg (Real.rpow_nonneg (hK j h) _) (div_nonneg (abs_nonneg _) (hw h).le)
    have hb (h : H) : 0 ≤ b h := mul_nonneg (Real.rpow_nonneg (hK j h) _) (hw h).le
    have hab (h : H) : a h * b h = K j h * |x h| := by
      dsimp [a, b]
      rw [show K j h ^ (1 / p) * (|x h| / w h) * (K j h ^ (1 / q) * w h) =
          (K j h ^ (1 / p) * K j h ^ (1 / q)) * ((|x h| / w h) * w h) by ring,
        div_mul_cancel₀ _ (hw h).ne', ← Real.rpow_add_of_nonneg (hK j h)
          (by positivity) (by positivity), show 1 / p + 1 / q = 1 by simpa only [one_div] using hpq.inv_add_inv_eq_one, Real.rpow_one]
    have hap (h : H) : a h ^ p = K j h * (|x h| / w h) ^ p := by
      dsimp [a]
      rw [Real.mul_rpow (Real.rpow_nonneg (hK j h) _) (div_nonneg (abs_nonneg _) (hw h).le),
        ← Real.rpow_mul (hK j h),
        one_div_mul_cancel hp.ne', Real.rpow_one]
    have hbq (h : H) : b h ^ q = K j h * w h ^ q := by
      dsimp [b]
      rw [Real.mul_rpow (Real.rpow_nonneg (hK j h) _) (hw h).le, ← Real.rpow_mul (hK j h),
        one_div_mul_cancel hq.ne', Real.rpow_one]
    have hsa : 0 ≤ ∑ h ∈ cols, a h ^ p := sum_nonneg fun h _ => Real.rpow_nonneg (ha h) _
    have hsb : 0 ≤ ∑ h ∈ cols, b h ^ q := sum_nonneg fun h _ => Real.rpow_nonneg (hb h) _
    have hcu : 0 ≤ C₁ * u j ^ q := mul_nonneg hC₁ (Real.rpow_nonneg (hu j).le _)
    have hsum : |∑ h ∈ cols, K j h * x h| ≤
        (∑ h ∈ cols, a h ^ p) ^ (1 / p) * (C₁ * u j ^ q) ^ (1 / q) := calc
      _ ≤ ∑ h ∈ cols, |K j h * x h| := abs_sum_le_sum_abs _ _
      _ = ∑ h ∈ cols, a h * b h := by
        exact sum_congr rfl fun h _ => by rw [hab, abs_mul, abs_of_nonneg (hK j h)]
      _ ≤ (∑ h ∈ cols, a h ^ p) ^ (1 / p) * (∑ h ∈ cols, b h ^ q) ^ (1 / q) :=
        Real.inner_le_Lp_mul_Lq_of_nonneg cols hpq (fun _ _ => ha _) (fun _ _ => hb _)
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hsb (by simpa only [hbq] using hrow j hj) (by positivity))
        (Real.rpow_nonneg hsa _)
    apply (Real.rpow_le_rpow (abs_nonneg _) hsum hp.le).trans
    rw [Real.mul_rpow (Real.rpow_nonneg hsa _) (Real.rpow_nonneg hcu _), ← Real.rpow_mul hsa,
      one_div_mul_cancel hp.ne', Real.rpow_one, ← Real.rpow_mul hcu]
    rw [one_div_mul_eq_div, Real.mul_rpow hC₁ (Real.rpow_nonneg (hu j).le _),
      ← Real.rpow_mul (hu j).le, show q * (p / q) = p by field_simp]
    simp_rw [hap]
    ring_nf
    rfl
  calc
    _ ≤ ∑ j ∈ rows, C₁ ^ (p / q) * u j ^ p *
        ∑ h ∈ cols, K j h * (|x h| / w h) ^ p := sum_le_sum hrowLp
    _ = C₁ ^ (p / q) * ∑ h ∈ cols, (|x h| / w h) ^ p *
        ∑ j ∈ rows, K j h * u j ^ p := by
      simp_rw [mul_assoc, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun h hh => sum_congr rfl fun j hj => ?_
      ring
    _ ≤ C₁ ^ (p / q) * ∑ h ∈ cols, (|x h| / w h) ^ p *
        (C₂ * w h ^ p) := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun h hh => ?_) (Real.rpow_nonneg hC₁ _)
      exact mul_le_mul_of_nonneg_left (hcol h hh)
        (Real.rpow_nonneg (div_nonneg (abs_nonneg _) (hw h).le) _)
    _ = _ := by
      rw [mul_assoc]
      congr 1
      rw [mul_sum]
      refine sum_congr rfl fun h hh => ?_
      rw [Real.div_rpow (abs_nonneg _) (hw h).le]
      have hn : w h ^ p ≠ 0 := (Real.rpow_pos_of_pos (hw h) _).ne'
      field_simp


private theorem sum_shifted_rpow_le_integral (m : ℝ) (hm : 0 ≤ m)
    (r : ℝ) (hr : r ≤ 0) (n : ℕ) (hreg : -1 < r ∨ 0 < m) :
    ∑ i ∈ range n, (m + (i : ℝ) + 1) ^ r ≤ ∫ x in m..m + n, x ^ r := by
  let a (i : ℕ) : ℝ := m + (i : ℝ)
  have hI (i : ℕ) : IntervalIntegrable (fun x : ℝ => x ^ r) volume (a i) (a (i + 1)) := by
    rcases hreg with h | h
    · exact intervalIntegral.intervalIntegrable_rpow' h
    · apply intervalIntegral.intervalIntegrable_rpow (Or.inr ?_)
      rw [Set.uIcc_of_le (by simp [a, Nat.cast_succ])]
      intro hz
      have hmin := hz.1
      dsimp [a] at hmin
      linarith [Nat.cast_nonneg (α := ℝ) i]
  calc
    _ = ∑ i ∈ range n, ∫ _ in a i..a (i + 1), (m + (i : ℝ) + 1) ^ r := by
      apply sum_congr rfl
      intro i _
      rw [intervalIntegral.integral_const]
      simp [a, Nat.cast_succ]
    _ ≤ ∑ i ∈ range n, ∫ x in a i..a (i + 1), x ^ r := by
      apply sum_le_sum
      intro i _
      apply intervalIntegral.integral_mono_on_of_le_Ioo (by simp [a, Nat.cast_succ])
        intervalIntegrable_const (hI i)
      intro x hx
      have hx₀ : 0 < x := lt_of_le_of_lt (by dsimp [a]; positivity) hx.1
      exact Real.rpow_le_rpow_of_nonpos hx₀
        (by simpa [a, Nat.cast_succ, add_assoc] using hx.2.le) hr
    _ = _ := by
      simpa [a] using sum_integral_adjacent_intervals (a := a) (n := n)
        (f := fun x : ℝ => x ^ r) (μ := volume) (fun i _ => hI i)

/-- The initial part of a power sum, including the integrable singularity at zero. -/
theorem sum_initial_rpow_le (r : ℝ) (h₁ : -1 < r) (h₂ : r ≤ 0) (n : ℕ) :
    ∑ i ∈ range n, ((i : ℝ) + 1) ^ r ≤ (n : ℝ) ^ (r + 1) / (r + 1) := by
  have hs := sum_shifted_rpow_le_integral 0 le_rfl r h₂ n (Or.inl h₁)
  rw [integral_rpow (Or.inl h₁), Real.zero_rpow (by linarith : r + 1 ≠ 0), sub_zero] at hs
  simpa only [zero_add] using hs

/-- A finite tail of a power sum bounded independently of its upper endpoint. -/
theorem sum_tail_rpow_le (r : ℝ) (hr : r < -1) (m : ℝ) (hm : 0 < m) (n : ℕ) :
    ∑ i ∈ range n, (m + (i : ℝ) + 1) ^ r ≤ m ^ (r + 1) / (-(r + 1)) := by
  have h₀ : (0 : ℝ) ∉ Set.uIcc m (m + n) := by
    rw [Set.uIcc_of_le (show m ≤ m + n by linarith [Nat.cast_nonneg (α := ℝ) n])]
    exact fun h => (not_le_of_gt hm) h.1
  refine (sum_shifted_rpow_le_integral m hm.le r (by linarith) n (Or.inr hm)).trans ?_
  rw [integral_rpow (Or.inr ⟨by linarith, h₀⟩)]
  calc
    _ = (m ^ (r + 1) - (m + n) ^ (r + 1)) / (-(r + 1)) := by
      rw [div_neg, ← neg_div, neg_sub]
    _ ≤ _ := div_le_div_of_nonneg_right
      (sub_le_self _ (Real.rpow_nonneg (by positivity) _)) (by linarith)


/-- The numerical sum used for both the row and column estimates in eq:schur. -/
theorem one_sided_power_sum {r : ℝ} (hr₁ : -1 < r) (hr₂ : r < 0)
    (j n : ℕ) (hj : 0 < j) :
    ∑ i ∈ range n, ((i : ℝ) + 1) ^ r / ((j : ℝ) + i) ≤
      (1 / (r + 1) + 1 / (-r)) * (j : ℝ) ^ r := by
  have hj' : 0 < (j : ℝ) := by exact_mod_cast hj
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  let f (i : ℕ) := ((i : ℝ) + 1) ^ r / ((j : ℝ) + i)
  have hnn (i : ℕ) : 0 ≤ f i := by dsimp [f]; positivity
  have hinit : ∑ i ∈ range j, f i ≤ (1 / (r + 1)) * (j : ℝ) ^ r := by
    calc
      _ ≤ ∑ i ∈ range j, ((i : ℝ) + 1) ^ r / (j : ℝ) := by
        apply sum_le_sum fun i _ => ?_
        apply div_le_div_of_nonneg_left (by positivity) hj'
        linarith [Nat.cast_nonneg (α := ℝ) i]
      _ = (∑ i ∈ range j, ((i : ℝ) + 1) ^ r) / (j : ℝ) := by rw [sum_div]
      _ ≤ ((j : ℝ) ^ (r + 1) / (r + 1)) / (j : ℝ) :=
        div_le_div_of_nonneg_right (sum_initial_rpow_le r hr₁ hr₂.le j) hj'.le
      _ = _ := by rw [Real.rpow_add hj', Real.rpow_one]; field_simp
  have htail (m : ℕ) : ∑ i ∈ range m, f (j + i) ≤ (1 / (-r)) * (j : ℝ) ^ r := by
    calc
      _ ≤ ∑ i ∈ range m, ((j : ℝ) + i + 1) ^ (r - 1) := by
        apply sum_le_sum fun i _ => ?_
        dsimp [f]
        push_cast
        calc
          _ ≤ ((j : ℝ) + i + 1) ^ r / ((j : ℝ) + i + 1) := by
            apply div_le_div_of_nonneg_left (by positivity) (by positivity)
            linarith
          _ = _ := by
            rw [Real.rpow_sub (by positivity), Real.rpow_one]
      _ ≤ (j : ℝ) ^ ((r - 1) + 1) / (-((r - 1) + 1)) :=
         sum_tail_rpow_le (r - 1) (by linarith) (j : ℝ) hj' m
      _ = _ := by rw [sub_add_cancel]; ring
  have he : ∑ i ∈ range (j + (n - j)), f i ≤
      (1 / (r + 1) + 1 / (-r)) * (j : ℝ) ^ r := by
    rw [sum_range_add, add_mul]
    exact add_le_add hinit (htail (n - j))
  refine (sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun i _ _ => hnn i).trans he


/-- j is zero-based, so the first row corresponds to the manuscript's j = 1. -/
def hardyKernel (θ : ℝ) (j h : ℕ) : ℝ :=
  ((j : ℝ) + 1) ^ (-θ) * ((h : ℝ) + 1) ^ θ / ((j : ℝ) + 1 + h)

/-- Uniform bound for finite rectangular sections of the Hardy kernel. -/
theorem hardyKernel_finset {p q θ : ℝ} (hpq : p.HolderConjugate q)
    (hθ : 0 < θ) (hθp : θ < 1 / p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (J H : ℕ) (x : ℕ → ℝ),
      ∑ j ∈ range J, |∑ h ∈ range H, hardyKernel θ j h * x h| ^ p ≤
        C * ∑ h ∈ range H, |x h| ^ p := by
  have hp : 0 < p := hpq.pos
  have hq : 0 < q := hpq.symm.pos
  have hinv : 1 / p + 1 / q = 1 := by simpa [one_div] using hpq.inv_add_inv_eq_one
  have hinterval : θ / q < min ((1 - θ) / p) ((1 + θ) / q) := by
    apply lt_min
    · calc
        _ = θ * (1 / q) := by ring
        _ = θ - θ / p := by
          rw [show 1 / q = 1 - 1 / p by linarith]
          ring
        _ < 1 / p - θ / p := sub_lt_sub_right hθp _
        _ = (1 - θ) / p := by ring
    · exact div_lt_div_of_pos_right (by linarith) hq
  obtain ⟨σ, hslo, hshi⟩ := exists_between hinterval
  have hσ : 0 < σ := (div_pos hθ hq).trans hslo
  have ha₁ : -1 < θ - σ * q := by
    have hh := (lt_div_iff₀ hq).mp (hshi.trans_le (min_le_right _ _))
    linarith
  have ha₂ : θ - σ * q < 0 := by
    have hh := (div_lt_iff₀ hq).mp hslo
    linarith
  have hb₁ : -1 < -θ - σ * p := by
    have hh := (lt_div_iff₀ hp).mp (hshi.trans_le (min_le_left _ _))
    linarith
  have hb₂ : -θ - σ * p < 0 := by nlinarith
  let c₁ := 1 / (θ - σ * q + 1) + 1 / (-(θ - σ * q))
  let c₂ := 1 / (-θ - σ * p + 1) + 1 / (-(-θ - σ * p))
  have hc₁ : 0 ≤ c₁ := add_nonneg (div_nonneg zero_le_one (by linarith))
    (div_nonneg zero_le_one (by linarith))
  have hc₂ : 0 ≤ c₂ := add_nonneg (div_nonneg zero_le_one (by linarith))
    (div_nonneg zero_le_one (by linarith))
  let w (i : ℕ) := ((i : ℝ) + 1) ^ (-σ)
  have hw (i : ℕ) : 0 < w i := Real.rpow_pos_of_pos (by positivity) _
  have hwPow (i : ℕ) (b : ℝ) : w i ^ b = ((i : ℝ) + 1) ^ ((-σ) * b) :=
    (Real.rpow_mul (by positivity) _ _).symm
  refine ⟨c₁ ^ (p / q) * c₂, by positivity, fun J H x => ?_⟩
  apply weightedHardy_finset _ _ hpq (hardyKernel θ) w w x
    (fun j h => by unfold hardyKernel; positivity) hw hw c₁ c₂ hc₁
  · intro j _
    have hj : 0 < (j : ℝ) + 1 := by positivity
    have hh := one_sided_power_sum ha₁ ha₂ (j + 1) H (by omega)
    push_cast at hh
    simp_rw [hardyKernel, hwPow]
    calc
      _ = ((j : ℝ) + 1) ^ (-θ) *
          ∑ h ∈ range H, ((h : ℝ) + 1) ^ (θ - σ * q) / ((j : ℝ) + 1 + h) := by
        rw [mul_sum]
        apply sum_congr rfl fun h _ => ?_
        have hp' : 0 < (h : ℝ) + 1 := by positivity
        rw [show θ - σ * q = θ + (-σ) * q by ring, Real.rpow_add hp']
        ring
      _ ≤ ((j : ℝ) + 1) ^ (-θ) * (c₁ * ((j : ℝ) + 1) ^ (θ - σ * q)) :=
        mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hj.le _)
      _ = _ := by
        rw [mul_left_comm, ← Real.rpow_add hj, show -θ + (θ - σ * q) = (-σ) * q by ring]
  · intro h _
    have hhp : 0 < (h : ℝ) + 1 := by positivity
    have hh := one_sided_power_sum hb₁ hb₂ (h + 1) J (by omega)
    push_cast at hh
    simp_rw [hardyKernel, hwPow]
    calc
      _ = ((h : ℝ) + 1) ^ θ *
          ∑ j ∈ range J, ((j : ℝ) + 1) ^ (-θ - σ * p) / ((h : ℝ) + 1 + j) := by
        rw [mul_sum]
        apply sum_congr rfl fun j _ => ?_
        have hp' : 0 < (j : ℝ) + 1 := by positivity
        rw [show -θ - σ * p = -θ + (-σ) * p by ring, Real.rpow_add hp']
        ring
      _ ≤ ((h : ℝ) + 1) ^ θ * (c₂ * ((h : ℝ) + 1) ^ (-θ - σ * p)) :=
        mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hhp.le _)
      _ = _ := by
        rw [mul_left_comm, ← Real.rpow_add hhp, show θ + (-θ - σ * p) = (-σ) * p by ring]


/-- The weighted Hardy estimate on the whole counting-measure sequence space. -/
theorem hardyKernel_tsum {p q θ : ℝ} (hpq : p.HolderConjugate q)
    (hθ : 0 < θ) (hθp : θ < 1 / p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : ℕ → ℝ), Summable (fun h => |x h| ^ p) →
      (∀ j, Summable fun h => ‖hardyKernel θ j h * x h‖) ∧
        Summable (fun j => |∑' h, hardyKernel θ j h * x h| ^ p) ∧
        (∑' j, |∑' h, hardyKernel θ j h * x h| ^ p) ≤ C * ∑' h, |x h| ^ p := by
  obtain ⟨C, hC, he⟩ := hardyKernel_finset hpq hθ hθp
  refine ⟨C, hC, fun x hx => ?_⟩
  let B := C * ∑' h, |x h| ^ p
  have hn (j h : ℕ) : 0 ≤ hardyKernel θ j h := by unfold hardyKernel; positivity
  have hB : 0 ≤ B := mul_nonneg hC (tsum_nonneg fun h => Real.rpow_nonneg (abs_nonneg _) _)
  have hfin (J H : ℕ) : ∑ j ∈ range J, |∑ h ∈ range H, hardyKernel θ j h * x h| ^ p ≤ B :=
    (he J H x).trans (mul_le_mul_of_nonneg_left
      (hx.sum_le_tsum _ fun h _ => Real.rpow_nonneg (abs_nonneg _) _) hC)
  have hrows (j : ℕ) : Summable fun h => ‖hardyKernel θ j h * x h‖ := by
    refine summable_of_sum_range_le (c := B ^ (1 / p)) (fun _ => norm_nonneg _) fun N => ?_
    have hrow := single_le_sum (f := fun i => |(∑ h ∈ range N, hardyKernel θ i h * |x h|)| ^ p)
      (fun i _ => Real.rpow_nonneg (abs_nonneg _) _) (mem_range.mpr (Nat.lt_succ_self j))
    have hsum := (he (j + 1) N (fun h => |x h|)).trans
      (mul_le_mul_of_nonneg_left
        (by simpa only [abs_abs] using hx.sum_le_tsum (range N) (fun h _ => Real.rpow_nonneg (abs_nonneg _) _))
        hC)
    have hh : (∑ h ∈ range N, ‖hardyKernel θ j h * x h‖) ^ p ≤ B := by
      have hh' := hrow.trans hsum
      have hnn : 0 ≤ ∑ h ∈ range N, hardyKernel θ j h * |x h| :=
        sum_nonneg fun h _ => mul_nonneg (hn j h) (abs_nonneg _)
      simpa only [abs_of_nonneg hnn, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hn j _)] using hh'
    have hh' := Real.rpow_le_rpow (Real.rpow_nonneg (sum_nonneg fun _ _ => norm_nonneg _) _)
      hh (one_div_nonneg.mpr hpq.pos.le)
    rwa [← Real.rpow_mul (sum_nonneg fun _ _ => norm_nonneg _),
      mul_one_div_cancel hpq.pos.ne', Real.rpow_one] at hh'
  have hlimit (J : ℕ) : ∑ j ∈ range J, |∑' h, hardyKernel θ j h * x h| ^ p ≤ B := by
    apply le_of_tendsto
      (f := fun H : ℕ => ∑ j ∈ range J, |∑ h ∈ range H, hardyKernel θ j h * x h| ^ p)
      (x := atTop) _ (Eventually.of_forall (fun H => hfin J H))
    apply tendsto_finsetSum
    intro j _
    exact (((hrows j).of_norm.hasSum.tendsto_sum_nat).abs).rpow_const (Or.inr hpq.pos.le)
  have hnn (j : ℕ) : 0 ≤ |∑' h, hardyKernel θ j h * x h| ^ p :=
    Real.rpow_nonneg (abs_nonneg _) _
  exact ⟨hrows, summable_of_sum_range_le hnn hlimit, Real.tsum_le_of_sum_range_le hnn hlimit⟩


/-- The Hardy estimate retains its constant on arbitrary finite subsets. -/
theorem hardyKernel_submatrix {p q θ : ℝ} (hpq : p.HolderConjugate q)
    (hθ : 0 < θ) (hθp : θ < 1 / p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (rows cols : Finset ℕ) (x : ℕ → ℝ),
      ∑ j ∈ rows, |∑ h ∈ cols, hardyKernel θ j h * x h| ^ p ≤
        C * ∑ h ∈ cols, |x h| ^ p := by
  obtain ⟨C, hC, hh⟩ := hardyKernel_tsum hpq hθ hθp
  refine ⟨C, hC, fun rows cols x => ?_⟩
  let z (h : ℕ) := if h ∈ cols then x h else 0
  have hp0 : p ≠ 0 := hpq.pos.ne'
  have hsumₓ : HasSum (fun h => |z h| ^ p) (∑ h ∈ cols, |x h| ^ p) := by
    have hf : HasSum (fun h => |z h| ^ p) (∑ h ∈ cols, |z h| ^ p) :=
      hasSum_sum_of_ne_finset_zero (fun h he => by simp [z, he, Real.zero_rpow hp0])
    have he : (∑ h ∈ cols, |z h| ^ p) = ∑ h ∈ cols, |x h| ^ p := by
      exact sum_congr rfl fun h hh => by simp [z, hh]
    rwa [he] at hf
  obtain ⟨_, hs, hb⟩ := hh z hsumₓ.summable
  have hterm (j : ℕ) : (∑' h, hardyKernel θ j h * z h) = ∑ h ∈ cols, hardyKernel θ j h * x h := by
    rw [tsum_eq_sum (s := cols) (fun h he => by simp [z, he])]
    exact sum_congr rfl fun h he => by simp [z, he]
  calc
    _ = ∑ j ∈ rows, |∑' h, hardyKernel θ j h * z h| ^ p := by simp_rw [hterm]
    _ ≤ ∑' j, |∑' h, hardyKernel θ j h * z h| ^ p :=
      hs.sum_le_tsum rows (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
    _ ≤ _ := by rw [← hsumₓ.tsum_eq]; exact hb

/-- An entrywise dominated finite matrix inherits the Hardy norm bound
after embedding its active rows and columns into the kernel. -/
theorem hardyKernel_domination {p q θ : ℝ} (hpq : p.HolderConjugate q)
    (hθ : 0 < θ) (hθp : θ < 1 / p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {J H : Type} [Fintype J] [Fintype H]
      (r : J ↪ ℕ) (c : H ↪ ℕ) (M : J → H → ℝ) (x : H → ℝ) (L : ℝ), 0 ≤ L →
      (∀ j h, |M j h| ≤ L * hardyKernel θ (r j) (c h)) →
      (∑ j, |∑ h, M j h * x h| ^ p) ≤ C * L ^ p * ∑ h, |x h| ^ p := by
  classical
  obtain ⟨C, hC, hsub⟩ := hardyKernel_submatrix hpq hθ hθp
  refine ⟨C, hC, ?_⟩
  intro J H _ _ r c M x L hL hM
  let v : ℕ → ℝ := Function.extend c (fun h => |x h|) 0
  have hv (h : H) : v (c h) = |x h| := c.injective.extend_apply _ _ _
  have he := hsub (univ.map r) (univ.map c) v
  simp only [Finset.sum_map, hv, abs_abs] at he
  have hrow (j : J) :
      |∑ h, M j h * x h| ≤ L * |∑ h, hardyKernel θ (r j) (c h) * (|x h|)| := by
    calc
      _ ≤ ∑ h, |M j h * x h| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ h, (L * hardyKernel θ (r j) (c h)) * |x h| := by
        refine sum_le_sum fun h _ => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hM j h) (abs_nonneg _)
      _ = _ := by
        simp_rw [mul_assoc]
        rw [← mul_sum, abs_of_nonneg]
        refine sum_nonneg fun h _ => mul_nonneg ?_ (abs_nonneg _)
        unfold hardyKernel
        positivity
  calc
    _ ≤ ∑ j, (L * |∑ h, hardyKernel θ (r j) (c h) * (|x h|)|) ^ p :=
      sum_le_sum fun j _ => Real.rpow_le_rpow (abs_nonneg _) (hrow j) hpq.pos.le
    _ = L ^ p * ∑ j, |∑ h, hardyKernel θ (r j) (c h) * (|x h|)| ^ p := by
      rw [mul_sum]
      exact sum_congr rfl fun j _ => Real.mul_rpow hL (abs_nonneg _)
    _ ≤ _ := by
      calc
        _ ≤ L ^ p * (C * ∑ h, |x h| ^ p) :=
          mul_le_mul_of_nonneg_left he (Real.rpow_nonneg hL _)
        _ = _ := by ring

end ShowcaseProofs.D
