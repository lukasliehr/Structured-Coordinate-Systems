module

public import Lean_Code.Update.SharpReindex

@[expose] public section

/-! From abstract column estimates to a bank for any given template norm. -/
noncomputable section
namespace SCSUpdate.SharpModel
open SCSUpdate.Lattice Finset Wrap

theorem bank_of_abstract (H : AbstractSupply) : BankSupply := by
  intro r hr sign hs S ω η ε hS hw hw' hη hε m hm
  obtain ⟨k,n,Q,hperiod,hk,hn,hQ,b,R,V,u,h⟩ :=
    H r hr sign hs ω ((η/(2*S))^2) (min (ε/4) 1) hw hw' (by positivity) (by positivity) m hm
  let : Nonempty (Col k n r) := ⟨enum ⟨0,size_pos hk hn hr⟩⟩
  have he : Even Q := ⟨8*(2*n),by omega⟩
  have hnQ : 2*n < Q := by omega
  obtain ⟨T,hpk,hc,hval⟩ := realize R Q hS hη h.cost
  obtain ⟨B,hB,hcoord⟩ := coordinate_bound h hw hw'
  let A : Bank r := {
    k := k
    Q := Q
    n := size k n r
    hn := size_pos hk hn hr
    F := positiveKernel b
    site := locations Q ∘ enum
    slot := Prod.snd ∘ enum
    u := u.comp (signed Q S)
    V := V ∘ signed Q S
    κ := T.K
    C := T.ch
    B := B/S }
  have ho (x : Coeff (size k n r)) (l z) :
      S * A.obs x l z = parity z * obs Q b (signed Q S x) l z := output_eq he b S x l z
  have hh (x : Coeff (size k n r)) (l z) :
      S^2 * A.obs x l z ^ 2 = obs Q b (signed Q S x) l z ^ 2 := by
    rw [← mul_pow,ho,mul_pow,← sq_abs (parity _),parity_unit,one_pow,one_mul]
  refine ⟨A,kernel_pos h.positive,?_,?_,?_,kernel_fits h.support,fun _ => location_fits hn hQ _,
    ?_,?_,hc,hpk,div_pos hB hS,fun _ => h.nonneg _,?_,?_,fun _ => h.upper _,?_,?_,?_,?_⟩
  · intro z
    change positiveKernel b (-z) = positiveKernel b z
    rw [positiveKernel,parity_neg he,positiveKernel]
    simp [factor,Axis.tensor,h.even]
  · change positiveKernel (k := k) b 0 = 1
    simp [positiveKernel,parity_zero,factor,Axis.tensor,h.zero]
  · change Axis.tail (positiveKernel (k := k) b) < ε
    rw [kernel_tail h.zero]
    have h₀ := Axis.tail_pos (Axis.tensor (k := k) b)
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp h.small
    nlinarith
  · intro i j hij
    change ((enum i).2, locations Q (enum i)) = ((enum j).2, locations Q (enum j)) at hij
    exact enum.injective (Prod.ext (Prod.ext (point_inj hnQ (congrArg Prod.fst (congrArg Prod.snd hij)))
      (point_inj hnQ (congrArg Prod.snd (congrArg Prod.snd hij)))) (congrArg Prod.fst hij))
  · intro i hi
    exact point_ne hnQ (enum i).1.1 (congrArg Prod.fst hi)
  · intro t x
    change V (signed Q S (Block.trunc t x)) ≤ (1+ω) * V (signed Q S x)
    rw [signed_take]
    exact prefix_bound h hw hw' _ _
  · intro x
    change Coeff (size k n r) at x
    change ∑ i, |x i| ≤ B/S * V (signed Q S x)
    rw [div_mul_eq_mul_div,le_div_iff₀ hS,mul_comm,← signed_sum Q hS]
    exact hcoord _
  · obtain ⟨y,hy,hy'⟩ := h.test
    obtain ⟨x,hx⟩ := signed_onto Q hS y
    exact ⟨x,by change u (signed Q S x) = 1; rwa [hx],
      by change V (signed Q S x) ≤ 1 + ω; rwa [hx]⟩

  · intro x
    change Coeff (size k n r) at x
    simp_rw [ho x,parity_zero,one_mul]
    exact h.central _
  · intro x
    change Coeff (size k n r) at x
    change |S^2 * A.mass x + channelEnergy T.ch x - V (signed Q S x)^2| ≤ _
    rw [Bank.mass,hval,← add_assoc]
    simp only [mul_sum,hh x]
    exact h.compare _
  · intro x
    change Coeff (size k n r) at x
    simp only [mul_sum,hh x]
    exact h.total _

end SCSUpdate.SharpModel
