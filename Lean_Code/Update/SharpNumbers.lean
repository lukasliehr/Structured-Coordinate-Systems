module

public import Lean_Code.Update.SharpBank

@[expose] public section

/-! Scale constraints for the dyadic Hilbert model. Natural powers specify
actual finite cardinalities. Every ratio in the estimates is real. -/
noncomputable section
namespace SCSUpdate.SharpModel

structure Scales where
  m : ℕ
  d : ℕ
  w : ℕ
  j : ℕ → ℕ
  l : ℕ
  hN : 2 ≤ m
  hk : 1 ≤ d
  hw : 1 ≤ w
  hguard : 1 ≤ l

def ScaleSupply : Prop :=
  ∀ μ : ℝ, 0 < μ → ∃ qD qM : ℝ, ∃ a : ℕ,
    8/9 ≤ qD ∧ qD < 1 ∧ 1 < qM ∧ qM ≤ 9/8 ∧
    1-qD < μ ∧ qM-1 < μ ∧ 0 < a ∧
    ∀ s g : ℕ, 0<s → 0<g → ∀ ε : ℝ, 0 < ε → ∃ p : Scales,
      let m := p.m
      let d := p.d
      let w := p.w
      let k : ℕ := 2^d
      let N := 2^m
      let A : ℕ := 2^p.l
      let H := fun i => 2^(p.j i)
      p.l+g < m ∧
      16 * a * w < N ∧
      (∀ i < s, 1 ≤ p.j i ∧ p.j i < m-1 ∧ p.l+g < p.j i ∧ 8*a*H i < N) ∧
      (a:ℝ)*w / N < μ ∧
      (k:ℝ)/N < ε ∧
      (1:ℝ)/A < ε ∧
      qD^m * ((N:ℝ)/k)^2 * ((N:ℝ)/w)^2 < ε ∧
      ((k:ℝ)/N) / (qM^d * qD^m) < ε ∧
      1 / (qD^m * w) < ε ∧
      (∀ i < s, (k:ℝ) / H i < ε ∧
        ((2:ℝ)^g*A) / (H i * qD^m) < ε ∧
        k * ((H i:ℝ) / w)^(2*a) / qD^m < ε ∧
        (∀ j < s, i < j → (H i:ℝ) / H j < ε))

end SCSUpdate.SharpModel
