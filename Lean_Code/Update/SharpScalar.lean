module

public import Lean_Code.Update.SharpScalarMean

@[expose] public section

/-!
The scalar estimates used by the sharp finite model. The same profile serves
all the scales. Each kernel has central value one and its comparison with an
ordinary high-pass filter is controlled by one alternating block mean.
-/
noncomputable section
namespace SCSUpdate.SharpModel.Scalar
open SCSUpdate.Lattice
open SCSUpdate.Lattice.Kernel
variable {Q H a A : ℕ} [NeZero Q]

theorem comparison (hE : Even Q) (hH : 0 < H) (hQ : 4*H < Q)
    (hA : 0 < A) (hd : A ∣ Q) (x : Arr Q) :
    countNorm 2 (convolve (κ Q H a) x - (ordinary Q H ^ a) x) ≤
      D a * (‖Dyadic.C A (modulated x)‖ + (((A:ℝ)+1)/H) * countNorm 2 x) := by
  apply (κ_compare hE hH hQ a x).trans
  apply mul_le_mul_of_nonneg_left _ (by unfold D; positivity)
  apply (add_le_add_left (alternating_bound hE hH hA hd x) _).trans_eq
  ring

end SCSUpdate.SharpModel.Scalar
