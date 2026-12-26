module

public import Lean_Code.Update.Rate
public import Lean_Code.Update.LocalProof

@[expose] public section

/-! The two universal restrictions on translate bases, Theorems 1.8 and 1.9. -/
namespace SCSUpdate.Solutions

theorem projection_rate : Goal.projection_rate := projection_rate_of cutEstimate
theorem translate_coefficients : Goal.translate_coefficients := translate_coefficients_of localDivergence

end SCSUpdate.Solutions
