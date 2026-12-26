module

public import Lean_Code.Update.SharpWrapDefs

@[expose] public section

/-! Lexicographic enumeration. A strict prefix is half the difference of the
identity and a product of the three admissible reflections. Isolating two
adjacent prefixes bounds a single coordinate without a compactness argument. -/
noncomputable section
namespace SCSUpdate.SharpModel.Wrap
open SCSUpdate.Lattice Finset
variable {k n r Q m : ℕ} [NeZero Q]

abbrev Key (k n r : ℕ) := Fin k ×ₗ Fin k ×ₗ Fin (2*n) ×ₗ Fin (2*n) ×ₗ Fin r
abbrev size (k n r : ℕ) := Fintype.card (Key k n r)

def key : Col k n r ≃ Key k n r where
  toFun u := toLex (u.1.1.1, toLex (u.1.2.1, toLex (u.1.1.2, toLex (u.1.2.2,u.2))))
  invFun v :=
    let w := ofLex v
    let x := ofLex w.2
    let y := ofLex x.2
    let z := ofLex y.2
    (((w.1,y.1),(x.1,z.1)),z.2)
  left_inv _ := rfl
  right_inv _ := rfl

def enum : Fin (size k n r) ≃ Col k n r :=
  (Fintype.orderIsoFinOfCardEq (Key k n r) rfl).toEquiv.trans key.symm

lemma ordered (i j : Col k n r) : enum.symm i < enum.symm j ↔ key i < key j := by
  change (Fintype.orderIsoFinOfCardEq (Key k n r) rfl).symm (key i) <
    (Fintype.orderIsoFinOfCardEq (Key k n r) rfl).symm (key j) ↔ _
  exact OrderIso.lt_iff_lt _

lemma key_apply (u : Col k n r) : key u =
    toLex (u.1.1.1, toLex (u.1.2.1, toLex (u.1.1.2, toLex (u.1.2.2,u.2)))) := rfl

lemma order_iff (i j : Col k n r) :
    (enum.symm i).val < (enum.symm j).val ↔
      labelMask j.1.1.1 j.1.2.1 i ∨ siteMask j.1.1.1 j.1.2.1 j.1.1.2 i ∨
      rowMask j.1.1.1 j.1.2.1 j.1.1.2 j.1.2.2 j.2 i := by
  rw [← Fin.lt_def,ordered]
  simp only [key_apply,Prod.Lex.toLex_lt_toLex,labelMask,siteMask,rowMask]
  tauto

lemma size_pos (hk : 0 < k) (hn : 0 < n) (hr : 0 < r) : 0 < size k n r := by
  let i : Fin k := ⟨0,hk⟩
  let t : Fin (2*n) := ⟨0,by omega⟩
  exact Fintype.card_pos_iff.mpr ⟨key (((i,t),(i,t)),⟨0,hr⟩)⟩

def take (t : ℕ) (x : Col k n r → ℝ) (i : Col k n r) :=
  if (enum.symm i).val < t then x i else 0

lemma take_eq (j : Col k n r) (x : Col k n r → ℝ) :
    take (enum.symm j).val x =
      (1/2:ℝ) • (x + (-1:ℝ) •
        reflect (labelMask j.1.1.1 j.1.2.1)
          (reflect (siteMask j.1.1.1 j.1.2.1 j.1.1.2)
            (reflect (rowMask j.1.1.1 j.1.2.1 j.1.1.2 j.1.2.2 j.2) x))) := by
  funext i
  simp only [take, Pi.smul_apply,Pi.add_apply,smul_eq_mul,reflect]
  have hh := order_iff i j
  split_ifs <;> first | ring1 | (unfold labelMask siteMask rowMask at *; omega)


variable {ω η ε : ℝ} {sign : Fin r → ℝ} {b : Scalar.Arr Q} {R : Readings (Col k n r)}
  {V : (Col k n r → ℝ) → ℝ} {u : (Col k n r → ℝ) →ₗ[ℝ] ℝ}
  (h : Abstract b R V u sign ω η ε m)
include h

lemma prefix_bound (hw : 0 < ω) (hw' : ω ≤ 1/8) (t : ℕ) (x : Col k n r → ℝ) :
    V (take t x) ≤ (1+ω) * V x := by
  by_cases ht : t < size k n r
  · let i : Fin (size k n r) := ⟨t,ht⟩
    let j := enum i
    let y := reflect (rowMask j.1.1.1 j.1.2.1 j.1.1.2 j.1.2.2 j.2) x
    let z := reflect (siteMask j.1.1.1 j.1.2.1 j.1.1.2) y
    let w := reflect (labelMask j.1.1.1 j.1.2.1) z
    have hh : take t x = (1/2:ℝ) • (x + (-1:ℝ) • w) := by
      simpa only [j,Equiv.symm_apply_apply,i] using take_eq j x
    have hy : V y ≤ (1+ω/8) * V x := h.rows _ _ _ _ _ _
    have hz : V z ≤ (1+ω/8) * V y := h.sites _ _ _ _
    have hv : V w ≤ (1+ω/8) * V z := h.labels _ _ _
    have hu := hv.trans (mul_le_mul_of_nonneg_left (hz.trans
      (mul_le_mul_of_nonneg_left hy (by positivity))) (by positivity))
    have hc : (1 + ω/8) * ((1+ω/8) * (1+ω/8)) ≤ 1 + 2*ω := by
      have hh₁ : ω^2 ≤ ω := by nlinarith
      have hh₂ : ω^3 ≤ ω^2 := by nlinarith [mul_le_mul_of_nonneg_left hh₁ hw.le]
      linarith
    have hs := h.add x ((-1:ℝ) • w)
    rw [h.smul,abs_neg,abs_one,one_mul] at hs
    rw [hh,h.smul,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    linarith [mul_le_mul_of_nonneg_right hc (h.nonneg x)]
  · have hh : take t x = x := funext fun i => ite_eq_left ((enum.symm i).isLt.trans_le (le_of_not_gt ht))
    rw [hh]
    nlinarith [h.nonneg x]


lemma coordinate_bound (hw : 0 < ω) (hw' : ω ≤ 1/8) :
    ∃ B : ℝ, 0 < B ∧ ∀ x, ∑ i, |x i| ≤ B * V x := by
  let e (i : Col k n r) := (Pi.single i (1:ℝ) : Col k n r → ℝ)
  let c (i) := 2*(1+ω) / V (e i)
  have he (i) : 0 < V (e i) := (h.nonneg _).lt_of_ne fun h0 => by
    have hh := congrFun (h.definite _ h0.symm) i
    simp [e] at hh
  have hc : 0 ≤ ∑ i, c i := sum_nonneg fun i _ => div_nonneg (by positivity) (he i).le
  refine ⟨1 + ∑ i, c i,by linarith,fun x => ?_⟩
  rw [add_mul,one_mul,sum_mul]
  refine le_add_of_nonneg_of_le (h.nonneg x) (sum_le_sum fun i _ => ?_)
  let t := (enum.symm i).val
  have hh : x i • e i = take (t+1) x + (-1:ℝ) • take t x := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [take,e,t]
    · have hne : (enum.symm j).val ≠ t := fun he => hj (enum.symm.injective (Fin.ext he))
      simp [take,e,Pi.single_eq_of_ne hj]
      split_ifs with h₁ h₂ h₂
      · ring
      · exact (hne (le_antisymm h₁ (le_of_not_gt h₂))).elim
      · exact (h₁ h₂.le).elim
      · ring
  have hs := h.add (take (t+1) x) ((-1:ℝ) • (take t x))
  rw [← hh,h.smul,h.smul,abs_neg,abs_one,one_mul] at hs
  unfold c
  rw [div_mul_eq_mul_div, le_div_iff₀ (he i)]
  linarith [prefix_bound h hw hw' (t+1) x,prefix_bound h hw hw' t x]

end SCSUpdate.SharpModel.Wrap
