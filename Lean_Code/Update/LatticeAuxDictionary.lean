module

public import Lean_Code.Update.LatticeAuxSites

@[expose] public section

/-! A common measurement for each of the six possible coordinate
operators. Coarse readings are estimated by the unaveraged remainder. -/

noncomputable section
namespace SCSUpdate.Lattice
open Finset Sites Density
namespace Extra
variable {F : Scale} {s ε p H C B : ℝ} (P : Setup F s ε)

def major : Letter → Letter
  | .coarse => .rest
  | l => l

def costRate (ε : ℝ) : Letter → ℝ
  | .rest | .diff => 1
  | _ => ε

def envRate (ε : ℝ) : Letter → ℝ
  | .marked => ε
  | _ => 1

structure LetterBound (l : Letter) (V : Readings P.Col) (B : ℝ) : Prop where
  cost : V.cost s ≤ B * costRate ε l
  peak : V.peak (B * costRate ε l)
  obs : ∀ p : ℝ, Setup.Valid F s p → Tracks V p B (P.letter p (major l)) (P.letter p l)
  raw : ∀ p : ℝ, Setup.Valid F s p → ∀ x,
    countNorm p (V.env P.signs p x) ≤ B * envRate ε l * countNorm p x
  fill : ∀ p : ℝ, Setup.Valid F s p → ∀ x,
    countNorm p (V.env P.signs p (P.fill x)) ≤ B * envRate ε l * countNorm p x

def Dictionary (P : Setup F s ε) (B : ℝ) : Prop :=
  ∃ V : Letter → Readings P.Col, ∀ l, LetterBound P l (V l) B

theorem cost_pos (hε : 0 < ε) (l : Letter) : 0 < costRate ε l := by
  cases l <;> first | exact hε | exact one_pos

theorem env_pos (hε : 0 < ε) (l : Letter) : 0 < envRate ε l := by
  cases l <;> first | exact hε | exact one_pos

theorem letter_of_capture {J : Type} [Fintype J] {l : Letter} {V : Readings P.Col}
    {X : ℝ → Op P.Col J} (hC : 1 ≤ C) (hB : 4*C ≤ B)
    (h : P.Captures V X C (C*costRate ε l) (C*envRate ε l))
    (hX : ∀ p : ℝ, Setup.Valid F s p → Tracks V p (4*C)
      (P.letter p (major l)) (P.letter p l)) : LetterBound P l V B := by
  have hc : C ≤ B := by linarith
  have hc' := mul_le_mul_of_nonneg_right hc (cost_pos P.ε_pos l).le
  have he := mul_le_mul_of_nonneg_right hc (env_pos P.ε_pos l).le
  exact ⟨h.cost.trans hc', fun k g => (h.peak k g).trans hc',
    fun p hp => (hX p hp).mono hB,
    fun p hp x => (h.env p hp x).trans (mul_le_mul_of_nonneg_right he (countNorm_nonneg _ _)),
    fun p hp x => (h.fill p hp x).trans (mul_le_mul_of_nonneg_right he (countNorm_nonneg _ _))⟩

theorem letter_of_site {l : Letter} {V : Readings P.X}
    {co : Bool} (hl : l = if co then .coarse else .rest)
    (hC : 1 ≤ C) (hB : 104*C ≤ B) (h : Reads V co C)
    (hc : V.cost s ≤ C*costRate ε l) (he : V.peak (C*costRate ε l)) :
    LetterBound P l (siteBank P V) B := by
  have hcb : C ≤ B := by linarith
  have hh := mul_le_mul_of_nonneg_right hcb (cost_pos P.ε_pos l).le
  have hcb' : C ≤ B * envRate ε l := by rw [hl]; cases co <;> simpa [envRate]
  refine ⟨((site_cost P _).trans hc).trans hh,fun k g => ((site_peak P he) k g).trans hh,
    fun p hp => ?_,fun p hp x => ?_,fun p hp c => ?_⟩
  · rw [hl]
    have h' := (site_obs P h hC hp).mono hB
    cases co <;> exact h'
  · exact (site_env P h hC hp x).trans (mul_le_mul_of_nonneg_right hcb' (countNorm_nonneg _ _))
  · rw [site_fill P h hp]
    exact mul_nonneg (by linarith) (countNorm_nonneg _ _)

theorem dictionaries {F : Scale} {s : ℝ} (hs : 1 < s) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {ε : ℝ} (P : Setup F s ε), Dictionary P B := by
  obtain ⟨C,hC,hlocal⟩ := localReadings F s hs
  obtain ⟨L,hL,hsite⟩ := siteReadings
  let B := max (4*C) (104*L)
  have hc : 4*C ≤ B := le_max_left _ _
  have hl : 104*L ≤ B := le_max_right _ _
  refine ⟨B,by linarith,?_⟩
  intro ε P
  obtain ⟨W,V,hw,hv,hw',hv',hcost⟩ := hsite P.n P.a
  obtain ⟨U,T,M,Y,hu,ht,hm,hy⟩ := hlocal ε P
  have hcl := zero_le_one.trans hC
  have hll := zero_le_one.trans hL
  let book : Letter → Readings P.Col
    | .rest => siteBank P W
    | .diff => Y
    | .scaled => U
    | .trace => T
    | .marked => M
    | .coarse => siteBank P V
  have hco : (width P.a:ℝ) ^ (s⁻¹ - 1) ≤ ε := P.bounds.width
  have hpeak : L / (width P.a : ℝ) ≤ L*ε := by
    have hh : (1:ℝ) ≤ width P.a := by
      exact_mod_cast (show 1 ≤ width P.a by have := P.bounds.a_pos; unfold width; omega)
    rw [div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ hll
    rw [← Real.rpow_neg_one]
    exact (Real.rpow_le_rpow_of_exponent_le hh (by linarith [inv_pos.mpr (zero_lt_one.trans hs)])).trans hco
  refine ⟨book,fun l => ?_⟩
  cases l with
  | rest =>
    refine letter_of_site (co := false) P rfl hL hl hw ?_ ?_
    · simpa only [costRate,mul_one] using (hcost _ hs).1
    · simpa only [costRate,mul_one] using hw'
  | coarse =>
    refine letter_of_site (co := true) P rfl hL hl hv ?_ ?_
    · exact (hcost _ hs).2.trans (mul_le_mul_of_nonneg_left hco hll)
    · exact fun k g => (hv' k g).trans hpeak
  | diff =>
    refine letter_of_capture (X := fun _ => P.D) P hC hc ?_ ?_
    · simp only [costRate,envRate,mul_one]
      exact hy
    · intro p hp
      exact (Tracks.of_observe (F.W.one_lt hp.covers).le hcl (hy.obs p hp)).mono (by linarith)
  | scaled =>
    refine letter_of_capture (X := P.scaled) P hC hc ?_ ?_
    · simp only [costRate,envRate,mul_one]
      exact hu
    · intro p hp
      have hh := (Tracks.of_observe (F.W.one_lt hp.covers).le hcl (hu.obs p hp)).post
        (F.W.one_lt hp.covers).le (by positivity) P.pad (P.pad_norm (F.W.pos hp.covers))
      exact hh.mono (by linarith)
  | trace =>
    refine letter_of_capture (X := P.traceMean) P hC hc ?_ ?_
    · simp only [costRate,envRate,mul_one]
      exact ht
    · intro p hp
      have hh := (Tracks.of_observe (F.W.one_lt hp.covers).le hcl (ht.obs p hp)).post
        (F.W.one_lt hp.covers).le (by positivity) P.pad (P.pad_norm (F.W.pos hp.covers))
      exact hh.mono (by linarith)
  | marked =>
    refine letter_of_capture (X := P.marked) P hC hc ?_ ?_
    · exact hm
    · intro p hp
      have hh := (Tracks.of_observe (F.W.one_lt hp.covers).le hcl (hm.obs p hp)).post
        (F.W.one_lt hp.covers).le (by positivity) P.pad (P.pad_norm (F.W.pos hp.covers))
      exact hh.mono (by linarith)

end Extra
end SCSUpdate.Lattice
