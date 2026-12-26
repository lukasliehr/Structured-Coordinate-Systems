module

public import Lean_Code.Update.Projection
public import Lean_Code.Update.RatePower
public import Lean_Code.Update.RateLog

@[expose] public section

/-! # The finite coefficient estimate for Theorem 1.8 -/

namespace SCSUpdate

/-- Either rate condition implies the lower Riesz inequality for an
equal-norm basis. No translation hypothesis is used here. -/
theorem cutEstimate : CutEstimate := by
  intro 𝕜 _ b heq h
  rcases h with ⟨M, N, ht⟩ | ⟨t, ht, hs⟩
  · exact Rate.lower_of_log heq ht
  · exact Rate.lower_of_summable heq ht hs

end SCSUpdate
