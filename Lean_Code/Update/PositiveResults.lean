module

public import Lean_Code.Update.Paired
public import Lean_Code.Update.Endpoint

@[expose] public section

/-! Theorems 1.1 and 1.2 with no outstanding hypotheses. -/
namespace SCSUpdate.Solutions

theorem nonneg_basis : Goal.nonneg_basis :=
  nonneg_basis_of pairedConstruction oneConstruction

theorem positive_biorthogonal_basis : Goal.positive_biorthogonal_basis :=
  positive_biorthogonal_basis_of pairedConstruction

end SCSUpdate.Solutions
