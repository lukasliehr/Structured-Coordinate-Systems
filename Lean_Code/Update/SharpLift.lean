module

public import Lean_Code.Update.SharpAxes

@[expose] public section

/-! Lift the marked points and the kernel to a free abelian group. The
integer representatives are additive on every sum needed by the synthesis. -/
noncomputable section
open Finset
namespace SCSUpdate.SharpModel.Bank
open Axis

lemma small_add {Q : ℕ} [NeZero Q] {x y : ZMod Q}
    (hx : x.valMinAbs.natAbs ≤ Q / 8) (hy : y.valMinAbs.natAbs ≤ Q / 8) :
    (x+y).valMinAbs = x.valMinAbs + y.valMinAbs := by
  rw [ZMod.valMinAbs_spec,Int.cast_add,ZMod.coe_valMinAbs,ZMod.coe_valMinAbs,Set.mem_Ioc]
  have hQ := NeZero.ne Q
  exact ⟨rfl,by omega⟩

variable {r : ℕ} (A : Bank r)

abbrev Group := Fin r → A.G
abbrev Idx := Fin r × Bool × Fin A.k
abbrev dim := Fintype.card A.Idx

def liftRaw (x : A.Group) (j : A.Idx) : ℤ :=
  if j.2.1 then ((x j.1).1 j.2.2).valMinAbs else ((x j.1).2 j.2.2).valMinAbs

def lift : A.Group ↪ Grid A.dim where
  toFun x i := A.liftRaw x ((Fintype.equivFin A.Idx).symm i)
  inj' x y he := by
    have hh (i : A.Idx) : A.liftRaw x i = A.liftRaw y i := by
      simpa only [Equiv.symm_apply_apply] using congrFun he (Fintype.equivFin _ i)
    funext j
    apply Prod.ext <;> funext k <;> apply ZMod.injective_valMinAbs
    · exact hh (j,true,k)
    · exact hh (j,false,k)

@[simp] lemma lift_zero : A.lift 0 = 0 := by
  funext i
  simp [lift,liftRaw]

lemma lift_add (x y : A.Group) (hx : ∀ i, Fits (x i)) (hy : ∀ i, Fits (y i)) :
    A.lift (x+y) = A.lift x + A.lift y := by
  have hh (i : A.Idx) : A.liftRaw (x+y) i = A.liftRaw x i + A.liftRaw y i := by
    rcases i with ⟨j,b,k⟩
    cases b
    · exact small_add ((hx j).2 k) ((hy j).2 k)
    · exact small_add ((hx j).1 k) ((hy j).1 k)
  exact funext fun _ => hh _

def mark (i : Fin A.n) : A.Group := Pi.single (A.slot i) (A.site i)

def kernel : Grid A.dim →₀ ℝ :=
  Finsupp.embDomain A.lift (Finsupp.equivFunOnFinite.symm (tensor A.F))

@[simp] lemma kernel_lift (z) : A.kernel (A.lift z) = tensor A.F z := by
  rw [kernel,Finsupp.embDomain_apply_self]
  rfl

lemma kernel_range {z} (h : A.kernel z ≠ 0) : z ∈ Set.range A.lift :=
  by_contra fun hn => h (Finsupp.embDomain_of_notMem_range _ _ _ hn)

abbrev model : Discrete r where
  d := A.dim
  n := A.n
  hn := A.hn
  K := A.kernel
  site i := A.lift (A.mark i)
  slot := A.slot
  u := A.u
  V := A.V
  κ := A.κ
  C := A.C
  B := A.B

variable {A} {σ : Fin r → ℝ} {S ω η ε : ℝ} {m : ℕ}
    (h : A.Bounds σ S ω η ε m)
namespace Bounds
include h

lemma pos_kernel (z : Grid A.dim) : 0 ≤ A.kernel z := by
  by_cases hz : A.kernel z = 0
  · exact hz.ge
  obtain ⟨u,rfl⟩ := A.kernel_range hz
  rw [kernel_lift]
  exact prod_nonneg fun _ _ => h.Fpos _

lemma fits_kernel (z : A.Group) (hz : tensor A.F z ≠ 0) (i) : Fits (z i) :=
  h.support _ fun he => hz (prod_eq_zero (mem_univ i) he)

lemma fits_mark (i j) : Fits (A.mark i j) := by
  by_cases he : j = A.slot i
  · rw [mark,he,Pi.single_eq_same]
    exact h.marked i
  · simp [mark,Pi.single_eq_of_ne he,Fits]


lemma even_kernel (z : Grid A.dim) : A.kernel (-z) = A.kernel z := by
  have aux (t) (ht : A.kernel t ≠ 0) : A.kernel (-t) = A.kernel t := by
    obtain ⟨u,rfl⟩ := A.kernel_range ht
    rw [kernel_lift] at ht
    have hu : tensor A.F (-u) = tensor A.F u := by simp [tensor,h.Feven]
    have he := A.lift_add (-u) u (h.fits_kernel _ (hu.trans_ne ht)) (h.fits_kernel _ ht)
    rw [neg_add_cancel,lift_zero] at he
    rw [← eq_neg_of_add_eq_zero_left he.symm,kernel_lift,kernel_lift,hu]
  by_cases hn : A.kernel z = 0
  · by_cases hg : A.kernel (-z) = 0
    · exact hg.trans hn.symm
    · simpa using (aux (-z) hg).symm
  · exact aux z hn

lemma mark_ne (i) : A.mark i ≠ 0 := by
  intro he
  apply h.nonzero i
  simpa [mark] using congrFun he (A.slot i)

lemma mark_inj : Function.Injective A.mark := by
  intro i j he
  have hh := congrFun he (A.slot i)
  rw [mark,mark,Pi.single_eq_same] at hh
  have hs : A.slot i = A.slot j := by
    by_contra hn
    rw [Pi.single_eq_of_ne hn] at hh
    exact h.nonzero _ hh
  rw [hs,Pi.single_eq_same] at hh
  exact h.injective (Prod.ext hs hh)

lemma subtract (z : A.Group) (i) :
    A.kernel (A.lift z - A.lift (A.mark i)) = tensor A.F (z - A.mark i) := by
  by_cases ht : tensor A.F (z - A.mark i) = 0
  · have hn : A.kernel (A.lift z - A.lift (A.mark i)) = 0 := by
      by_contra hx
      obtain ⟨b,hb⟩ := A.kernel_range hx
      rw [← hb,kernel_lift] at hx
      have hh := A.lift_add b _ (h.fits_kernel _ hx) (h.fits_mark i)
      have hd : b + A.mark i = z := A.lift.injective (by rw [hh,hb,sub_add_cancel])
      rw [← hd,add_sub_cancel_right] at ht
      exact hx ht
    exact hn.trans ht.symm
  · have hh := A.lift_add _ _ (h.fits_kernel _ ht) (h.fits_mark i)
    rw [sub_add_cancel] at hh
    rw [sub_eq_iff_eq_add.mpr hh,kernel_lift]

lemma cover {z} (hz : z ∈ A.model.region) : z ∈ Set.range A.lift := by
  obtain ⟨i,_,ht⟩ := mem_biUnion.mp hz
  obtain ⟨b,hb,rfl⟩ := mem_image.mp ht
  have he := Finsupp.mem_support_iff.mp hb
  obtain ⟨u,rfl⟩ := A.kernel_range he
  change A.kernel (A.lift u) ≠ 0 at he
  rw [kernel_lift] at he
  exact ⟨_,A.lift_add _ _ (h.fits_kernel _ he) (h.fits_mark i)⟩

lemma read (x : Coeff A.n) (z : A.Group) (j : Fin r) :
    A.model.cell x (A.lift z) j = arm A.F (A.obs x) j z := by
  change (∑ i, if A.slot i = j then x i * A.kernel (A.lift z - A.lift (A.mark i)) else 0) = _
  rw [arm,obs,sum_mul]
  apply sum_congr rfl
  intro i _
  by_cases hs : A.slot i = j
  · rw [ite_eq_left hs,ite_eq_left hs,h.subtract,tensor,← mul_prod_erase _ _ (mem_univ j),mul_assoc]
    simp only [mark,hs,Pi.sub_apply,Pi.single_eq_same]
    congr 2
    exact prod_congr rfl fun l hl => by rw [Pi.single_eq_of_ne (ne_of_mem_erase hl),sub_zero]
  · simp [hs]

lemma at_zero (x : Coeff A.n) (j : Fin r) :
    A.model.cell x 0 j = A.obs x j 0 := by
  simpa only [lift_zero,arm_zero _ _ h.zero] using h.read x 0 j

end Bounds

lemma outside (A : Bank r) (x : Coeff A.n) (z : Grid A.dim) (hz : z ∉ A.model.region) :
    A.model.cell x z = 0 := by
  funext j
  refine sum_eq_zero fun i _ => ?_
  have h : A.model.K (z - A.model.site i) = 0 := by
    by_contra ht
    exact hz (mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr
      ⟨_,Finsupp.mem_support_iff.mpr ht,sub_add_cancel _ _⟩⟩)
  simp [h]

lemma pulled {s : Finset (Grid A.dim)} (hs : ∀ z ∈ s, z ∈ Set.range A.lift)
    (f : Grid A.dim → ℝ) (hf : ∀ z ∉ s, f z = 0) :
    ∑ z ∈ s.erase 0, f z = ∑ z ∈ univ.erase 0, f (A.lift z) := by
  have hh : s.erase 0 ⊆ (univ.erase 0).image A.lift := by
    intro z hz
    obtain ⟨u,rfl⟩ := hs _ (mem_of_mem_erase hz)
    exact mem_image.mpr ⟨u,mem_erase.mpr
      ⟨fun he => ne_of_mem_erase hz (by rw [he,lift_zero]),mem_univ _⟩,rfl⟩
  rw [← sum_image A.lift.injective.injOn]
  refine sum_subset hh ?_
  intro z hz hn
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
  exact hf _ fun he => hn (mem_erase.mpr
    ⟨fun h => ne_of_mem_erase hu (A.lift.injective (h.trans A.lift_zero.symm)),he⟩)

end SCSUpdate.SharpModel.Bank
