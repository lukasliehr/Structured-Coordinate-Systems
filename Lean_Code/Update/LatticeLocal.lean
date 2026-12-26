module

public import Lean_Code.Update.LatticeLocalLabels
public import Lean_Code.Update.LatticeLocalDifference

@[expose] public section

/-! The four single-axis channel families with a common constant. -/

namespace SCSUpdate.Lattice

theorem localReadings : LocalReadings := by
  intro F s _
  refine ⟨12, by norm_num, fun ε P => ?_⟩
  obtain ⟨U,hU⟩ := Local.scaled_mean P
  obtain ⟨V,hV⟩ := Local.trace_mean P
  obtain ⟨W,hW⟩ := Local.marked_mean P
  exact ⟨U,V,W,(Local.difference P).bank,hU,hV,hW,Local.diff_sensor P⟩

end SCSUpdate.Lattice
