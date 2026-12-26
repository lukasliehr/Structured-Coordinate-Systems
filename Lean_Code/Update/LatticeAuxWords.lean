module

public import Lean_Code.Update.LatticeAuxDictionary

@[expose] public section

/-! A nonempty face, a guard, a penalty, or a coarse observation always
uses at least one inexpensive letter. Every letter of the penalty has
the additional small envelope estimate. -/

noncomputable section
namespace SCSUpdate.Lattice
open Finset Sites Density
namespace Extra
variable {F : Scale} {s ε p H C B : ℝ} (P : Setup F s ε)
variable {r : ℕ}

def word : Aux F.d → P.Dims → Letter
  | .inl T => P.faceWord T.val
  | .inr (.inl (j,T)) => P.guardWord j T
  | .inr (.inr (.inl _)) => P.faceWord univ
  | .inr (.inr (.inr j)) => P.coarseWord j

def mult {d : ℕ} (H : ℝ) : Aux d → ℝ
  | .inr (.inr (.inl _)) => H
  | _ => 1

def factor {d : ℕ} (σ : Fin r → ℝ) (H : ℝ) : Aux d → Op (Fin r) (Fin r)
  | .inr (.inr (.inl _)) => Penalty.penalty σ H
  | _ => LinearMap.id

theorem mult_one (hH : 1 ≤ H) (u : Aux F.d) : 1 ≤ mult H u := by
  rcases u with _|_|_|_ <;> first | exact hH | exact le_rfl

theorem mult_le (hH : 1 ≤ H) (u : Aux F.d) : mult H u ≤ H := by
  rcases u with _|_|_|_ <;> first | exact hH | exact le_rfl

theorem op_eq (u : Aux F.d) (p H : ℝ) (σ : Fin r → ℝ) :
    pair (P.observe p (word P u)) (factor σ H u) = P.auxRow σ p H u := by
  rcases u with _|⟨j,T⟩|_|_ <;> rfl

theorem major_bound (u : Aux F.d) (p H : ℝ) (σ : Fin r → ℝ) (x : P.Input r → ℝ) :
    countNorm p (pair (P.observe p (major ∘ word P u)) (factor σ H u) x) ≤ P.W σ p H x := by
  rcases u with T|⟨j,T⟩|_|j
  · have h : major ∘ word P (.inl T) = P.faceWord T.val := by
      funext i; by_cases h : i ∈ T.val <;> simp [word,Setup.faceWord,h,major]
    rw [h]; exact P.face_le _ _ _ _ _
  · have h : major ∘ word P (.inr (.inl (j,T))) = P.guardWord j T := by
      funext i; simp only [Function.comp_apply,word,Setup.guardWord]
      split_ifs <;> rfl
    rw [h]; exact P.guard_le _ _ _ _ _ _
  · have h : ∀ z : Unit, major ∘ word P (.inr (.inr (.inl z))) = P.faceWord univ := by
      intro z; funext i; simp [word,Setup.faceWord,major]
    rw [h]; exact P.penalty_le _ _ _ _
  · have h : major ∘ word P (.inr (.inr (.inr j))) = P.faceWord ∅ := by
      funext i; by_cases h : i = j <;> simp [word,Setup.coarseWord,Setup.faceWord,h,major]
    rw [h]; exact P.face_le _ _ _ _ _

theorem cheap (u : Aux F.d) : ∃ i, costRate ε (word P u i) = ε := by
  rcases u with T|⟨j,T⟩|z|j
  · obtain ⟨i,hi⟩ := T.property
    exact ⟨i,by simp [word, Setup.faceWord,hi,costRate]⟩
  · exact ⟨j,by simp [word,Setup.guardWord,costRate]⟩
  · exact ⟨⟨0,F.hd⟩,by simp [word,Setup.faceWord,costRate]⟩
  · exact ⟨j,by simp [word,Setup.coarseWord,costRate]⟩

theorem product_small (f : P.Dims → ℝ) (h0 : ∀ i, 0 ≤ f i) (h1 : ∀ i, f i ≤ 1)
    (h : ∃ i, f i = ε) : (∏ i, f i) ≤ ε := by
  obtain ⟨i,hi⟩ := h
  rw [← mul_prod_erase _ f (mem_univ i)]
  apply le_trans _ hi.le
  exact mul_le_of_le_one_right (h0 _) (prod_le_one₀ (fun j _ => h0 j) (fun j _ => h1 j))

theorem cost_product (u : Aux F.d) (hB : 0 ≤ B) :
    (∏ i, B * costRate ε (word P u i)) ≤ B^F.d * ε := by
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  refine mul_le_mul_of_nonneg_left (product_small P _ (fun i => (cost_pos P.ε_pos _).le) ?_
    (cheap P u)) (by positivity)
  intro i
  cases word P u i <;> first | exact le_rfl | exact P.small.trans (by norm_num)

theorem env_product (u : Aux F.d) (hH : 1 ≤ H) (he : H*ε ≤ 1) :
    mult H u * (∏ i, envRate ε (word P u i)) ≤ 1 := by
  have hu (i : P.Dims) : envRate ε (word P u i) ≤ 1 := by
    cases word P u i <;> first | exact le_rfl | exact P.small.trans (by norm_num)
  have hn (i : P.Dims) := (env_pos P.ε_pos (word P u i)).le
  by_cases hm : mult H u = 1
  · rw [hm,one_mul]; exact prod_le_one₀ (fun j _ => hn j) (fun j _ => hu j)
  have hc : mult H u = H ∧ ∃ i, envRate ε (word P u i) = ε := by
    rcases u with T|⟨j,T⟩|z|j
    · exact (hm rfl).elim
    · exact (hm rfl).elim
    · exact ⟨rfl,⟨0,F.hd⟩,by simp [word,Setup.faceWord,envRate]⟩
    · exact (hm rfl).elim
  rw [hc.1]
  exact (mul_le_mul_of_nonneg_left (product_small P _ hn hu hc.2)
    (zero_le_one.trans hH)).trans he

variable {V : Letter → Readings P.Col} (hv : ∀ l, LetterBound P l (V l) B)

abbrev rowBank (V : Letter → Readings P.Col) (u : Aux F.d) :=
  Readings.tensor (fun i => V (word P u i))

include hv in
theorem row_obs (u : Aux F.d) (hB : 0 ≤ B) (hp : Setup.Valid F s p) :
    Tracks (rowBank P V u) p (B^F.d)
      (P.observe p (major ∘ word P u)) (P.observe p (word P u)) :=
  Tracks.tensor (F.W.pos hp.covers) hB (fun i => (hv (word P u i)).obs _ hp)

include hv in
theorem row_cost (u : Aux F.d) (hB : 0 ≤ B) : (rowBank P V u).cost s ≤ B^F.d * ε := by
  rw [rowBank,Readings.tensor_cost]
  exact (prod_le_prod₀ (fun _ _ => Readings.cost_nonneg _ _) (fun _ _ => (hv _).cost)).trans
    (cost_product P u hB)

include hv in
theorem row_peak (u : Aux F.d) (hB : 0 ≤ B) : (rowBank P V u).peak (B^F.d * ε) := by
  have h := Readings.tensor_peak (fun i => V (word P u i)) (fun _ => (hv _).peak)
  exact fun k g => (h k g).trans (cost_product P u hB)


def sign (x : P.Array) := ∏ i, P.signs (x i)

include hv in
theorem letter_env (hB : 0 ≤ B) (hp : Setup.Valid F s p)
    (l : Letter) (T : Finset P.Dims) (i : P.Dims) (x : P.Grid → ℝ) :
    countNorm p ((V l).env P.signs p (P.synth T i x)) ≤
      2 * B * envRate ε l * countNorm p (P.mag p T i x) := by
  have he := env_pos P.ε_pos l
  by_cases hi : i ∈ T
  · rw [Setup.synth,ite_eq_left hi,LinearMap.comp_apply]
    refine ((hv l).fill p hp _).trans ?_
    exact (mul_le_mul_of_nonneg_left (P.unpad_mag hp hi x)
      (by positivity : 0 ≤ B * envRate ε l)).trans_eq (by ring)
  · rw [Setup.synth,ite_eq_right hi,Setup.mag,ite_eq_right hi,LinearMap.id_apply]
    refine ((hv l).raw p hp _).trans ?_
    exact mul_le_mul (by nlinarith) (P.restrict_norm (F.W.pos hp.covers) x)
      (countNorm_nonneg _ _) (by positivity)

def envBound (F : Scale) (B : ℝ) := Setup.numFaces F * (2*B)^F.d

theorem envBound_nonneg (F : Scale) (hB : 0 ≤ B) : 0 ≤ envBound F B := by
  unfold envBound Setup.numFaces
  positivity

include hv in
theorem row_env (u : Aux F.d) (hB : 0 ≤ B) (hp : Setup.Valid F s p)
    (σ : Fin r → ℝ) (hH : 1 ≤ H) (he : H*ε ≤ 1) (x : P.Input r → ℝ) :
    mult H u * countNorm p (left ((rowBank P V u).env (sign P) p) (Fin r) x) ≤
      envBound F B * P.W σ p H x := by
  let R (i : P.Dims) := V (word P u i)
  let A (i : P.Dims) := (R i).env P.signs p
  let a (i : P.Dims) := 2 * B * envRate ε (word P u i)
  have hn (i) : 0 ≤ a i :=
    mul_nonneg (by positivity) (env_pos P.ε_pos _).le
  have hh := P.entire hp σ H A a hn
    (fun T i v _ => letter_env P hv hB hp _ T i v) x
  let e := (Readings.tensorEquiv R).prodCongr (Equiv.refl (Fin r))
  have eq : (fun z => left ((rowBank P V u).env (sign P) p) (Fin r) x (e z)) =
      left (tensor A) (Fin r) x := by
    funext z
    exact congrFun (Readings.tensor_env R (fun _ => P.signs) p (fun y => x (y,z.2))) z.1
  rw [← countNorm_reindex p e, eq]
  refine (mul_le_mul_of_nonneg_left hh (zero_le_one.trans (mult_one hH u))).trans ?_
  have hprod : ∏ i, a i = (2*B)^F.d * ∏ i, envRate ε (word P u i) := by
    unfold a
    rw [prod_mul_distrib, prod_const,card_univ,Fintype.card_fin]
  rw [hprod]
  have hnn := mul_nonneg (envBound_nonneg F hB) (P.W_nonneg σ p H x)
  refine le_trans ?_ (mul_le_of_le_one_left hnn (env_product P u hH he))
  unfold envBound
  exact le_of_eq (by ring)

end Extra
end SCSUpdate.Lattice
