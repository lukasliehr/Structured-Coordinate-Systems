module

public import Lean_Code.Update.EntireBump

@[expose] public section

/-! The exact integrability ray follows from countably many open dense
tests on the lower semicontinuous extended norms. -/

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace SCSUpdate.Density.Entire
variable {s : ℝ} {D : Set ℝ} {even : Bool} {n m : ℕ}
namespace Ray
variable (A : Ray s D even)

instance : Nonempty A.Path := ⟨A.flat (gaussian even)⟩

theorem large_open (t M : ℝ) :
    IsOpen {x : A.Path | ENNReal.ofReal M < eLpNorm x.real (.ofReal t) volume} := by
  rw [← isClosed_compl_iff]
  apply IsSeqClosed.isClosed
  intro u y h hy
  change ¬ ENNReal.ofReal M < eLpNorm y.real (.ofReal t) volume
  refine not_lt.mpr <| Lp.eLpNorm_le_of_ae_tendsto
    (f := fun i => (u i).real) (u := atTop) (Eventually.of_forall fun i => not_lt.mp (h i))
    (fun i => (u i).cont.aestronglyMeasurable) y.cont.aestronglyMeasurable ?_
  exact Eventually.of_forall fun z => ((Path.real_continuous z).tendsto y).comp hy

theorem large_dense (k : ℕ) (M : ℝ) :
    Dense {x : A.Path | ENNReal.ofReal M < eLpNorm x.real (.ofReal (A.excl k)) volume} := by
  refine dense_iff_inter_open.mpr ?_
  rintro U hU ⟨x,hx⟩
  obtain ⟨n,hn⟩ := x.cylinder_image (hU.mem_nhds hx)
  obtain ⟨F, v, hF, hev, hd, hu, hl, hlarge⟩ := exists_wide
    (A.excl_gt k) (A.excl_lt k n) (cap_pos (n+1)) n M
  let T := x.val n
  let V : Seed even := ⟨T.F + F, T.v + v, T.good.add hF,
    fun z => add_pos_of_pos_of_nonneg (T.pos z) (hF.nonneg z), fun he z => by
      simp only [Pi.add_apply, T.symm he z, hev z]⟩
  have he : Edit (A.exp n) n T V := by
    refine ⟨fun z hz => ?_, fun z => ?_, ?_, fun z => ?_⟩
    · simpa only [V, Pi.add_apply, add_sub_cancel_left] using hd z hz
    · simpa only [V, Pi.add_apply, add_sub_cancel_left] using hu z
    · simpa only [V, add_sub_cancel_left] using hl
    · exact mul_le_mul (add_le_add le_rfl (cap_le (Nat.le_succ n)))
        (le_add_of_nonneg_right (hF.nonneg z)) (T.good.nonneg z)
        (add_nonneg zero_le_one (cap_pos n).le)
  obtain ⟨y,hy,hy'⟩ := hn V he
  refine ⟨y,hy,?_⟩
  change ENNReal.ofReal M < eLpNorm y.real (.ofReal (A.excl k)) volume
  rw [hy']
  refine hlarge.trans_le (eLpNorm_mono hF.integrable.1 fun z => ?_)
  rw [Real.norm_of_nonneg (hF.nonneg z), Real.norm_of_nonneg (V.good.nonneg z)]
  exact le_add_of_nonneg_left (T.good.nonneg z)

theorem residual_good : {x : A.Path | Eligible x.real D even} ∈ residual A.Path := by
  have h : ∀ᶠ x in residual A.Path, ∀ k m : ℕ,
      ENNReal.ofReal m < eLpNorm x.real (.ofReal (A.excl k)) volume :=
    eventually_countable_forall.mpr fun k => eventually_countable_forall.mpr fun m =>
      residual_of_dense_open (A.large_open _ _) (A.large_dense k m)
  apply Filter.mem_of_superset h
  intro x hx
  refine ⟨x.entire, x.decay, fun _ r hr => ?_⟩
  by_contra hn
  obtain ⟨k, hk⟩ := A.outside r hr.1 hn
  have hm : MemLp x.real (.ofReal r) volume :=
    hr.2.congr_enorm x.cont.aestronglyMeasurable
      (Eventually.of_forall fun _ => by simp [← ofReal_norm])
  have ht := higher_mem (zero_lt_one.trans hr.1) hk x.bounded hm
  obtain ⟨m, hm⟩ := exists_nat_gt (eLpNorm x.real (.ofReal (A.excl k)) volume).toReal
  exact ((ENNReal.lt_ofReal_iff_toReal_lt ht.eLpNorm_ne_top).mpr hm).not_ge (hx k m).le

end Ray
end SCSUpdate.Density.Entire
